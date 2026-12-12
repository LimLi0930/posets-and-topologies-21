"""Emit the requested Lean certificate (six, seven or eight labels) on standard output.

Only the Lean verifier is trusted. Every subproblem, edge, and permutation
printed here is checked during compilation. Python 3.10+ suffices.
"""

from itertools import permutations, product
import sys


def children(graph):
    """Generate the deletion branches in Lean's skip/down/up order."""
    n = len(graph) - 1
    incoming = sum((graph[i+1] & 1) << i for i in range(n))
    outgoing = graph[0] >> 1
    rest = [row >> 1 for row in graph[1:]]
    choices = []
    for i in range(n):
        tags = [0]
        if incoming >> i & 1:
            tags.append(1 << i)
        if outgoing >> i & 1:
            tags.append(1 << (i + n))
        choices.append(tags)
    for assignment in product(*choices):
        bits = sum(assignment)
        down, up = bits & ((1 << n) - 1), bits >> n
        rows = []
        for i, row in enumerate(rest):
            if down >> i & 1:
                row &= ~up
            if (incoming & ~down) >> i & 1:
                row &= ~down
            if up >> i & 1:
                row &= ~(outgoing & ~up)
            rows.append(row)
        yield tuple(rows)


def permute(graph, labels):
    return tuple(sum((graph[i] >> j & 1) << k for k, j in enumerate(labels))
                 for i in labels)


def order(graph):
    """Prefer a pivot of small total degree."""
    def degree(j):
        return sum(((row >> j) & 1) + ((graph[j] >> k) & 1)
                   for k, row in enumerate(graph))
    return sorted(range(len(graph)), key=degree)


def collect(size):
    graphs = [((1 << size) - 1,) * size]
    refs, known = [], {}
    # Breadth first traversal puts every referenced child after its parents.
    for i, graph in enumerate(graphs):
        edges = []
        if graph:
            for child in children(graph):
                if child not in known:
                    canonical = permute(child, order(child))
                    for p in permutations(range(len(child))):
                        known.setdefault(permute(canonical, p), (len(graphs), p))
                    graphs.append(canonical)
                target, p = known[child]
                edges.append((target - i - 1, p))
        refs.append(edges)
    return graphs, refs


def pack(p):
    return sum(x << (3*i) for i, x in enumerate(p))


def edge(j, p):
    inverse = tuple(p.index(i) for i in range(len(p)))
    return f'⟨{j},{pack(inverse)},{pack(p)}⟩'


def listing(xs):
    return '[' + ',\n   '.join(','.join(xs[j:j+5]) for j in range(0, len(xs), 5)) + ']'


def emit_small(size):
    graphs, refs = collect(size)
    name = 'Six' if size == 6 else 'Seven'
    print(f"""import SymReplay

/-!
# A certificate for the number of labeled orders on {size} points

The root and {len(graphs)-1} shared subproblems are connected by {sum(map(len,refs))} references.
Each triple gives a relative index and both directions of a permutation,
encoded with three bits per label. The kernel checks the entire certificate.
-/
namespace T21.{name}
open T21.SymReplay

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
""")
    totals = {}
    for i in reversed(range(len(graphs))):
        g, edges = graphs[i], refs[i]
        totals[i] = 1 if not g else sum(totals[i+1+j] for j, _ in edges)
        if i:
            bits = sum(row << (len(g)*k) for k, row in enumerate(g))
            encoded = listing([edge(j, p) for j, p in edges])
            print(f'private def row{i} := node {len(g)} {bits} {totals[i]} {encoded}')
    print('\nprivate def rows : List Node :=\n  ' +
          listing([f'row{i}' for i in range(1, len(graphs))]))
    print('\nprivate def refs : List Ref :=\n  ' +
          listing([edge(j, p) for j, p in refs[0]]))
    print(f"""
theorem accepted : check (root {size} {totals[0]} refs :: rows) = true := by
  decide +kernel

end T21.{name}

theorem T21.General.posets_{name.lower()} : T21.General.posets {size} = {totals[0]} :=
  T21.SymReplay.posets_checked _ _ _ _ T21.{name}.accepted""")



def emit_eight():
    graphs, refs = collect(8)
    totals = {}
    for i in reversed(range(len(graphs))):
        totals[i] = (1 if not graphs[i] else
                     sum(totals[i+1+j] for j, _ in refs[i]))
    print(f"""import SplitReplay

/-!
# A certificate for the number of labeled orders on eight points

The root and {len(graphs)-1} shared subproblems are connected by {sum(map(len, refs)):,} references.
Each reference gives a relative index and the two maps of a permutation,
encoded with three bits per label. Every row and reference is checked.
The batches run sequentially to limit the memory needed by the kernel.
-/
namespace T21.Eight
open T21.SymReplay T21.SplitReplay

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
""")
    previous = "[]"
    checked = "rfl"
    batch = []
    work = 0
    for i in reversed(range(1, len(graphs))):
        g = graphs[i]
        bits = sum(row << (len(g)*k) for k, row in enumerate(g))
        encoded = listing([edge(j, p) for j, p in refs[i]])
        print(f'private def row{i} := node {len(g)} {bits} {totals[i]} {encoded}')
        work += len(refs[i]) * (len(g)-1)**2
        batch.insert(0, f'row{i}')
        if work >= 11500 or i == 1:
            print(f"""
private def group{i} : List Node :=
  {listing(batch)}
private def tail{i} : List Node := group{i} ++ {previous}
private theorem group{i}_ok : prependCheck {previous} group{i} = true := by
  decide +kernel
private theorem tail{i}_ok : check tail{i} = true :=
  prepend_ok group{i} {previous} group{i}_ok {checked}
""")
            previous = f"tail{i}"
            checked = f"tail{i}_ok"
            batch = []
            work = 0

    # The last batch is the entire remaining list. It cannot silently drop
    # unchecked branches if a bound or reference count was supplied wrongly.
    size = 243
    batches = [refs[0][i:i+size] for i in range(0, len(refs[0]), size)]
    amounts = [sum(totals[1+j] for j, _ in batch) for batch in batches]
    print("private def children0 := initial 7")
    for i, batch in enumerate(batches):
        if i:
            print(f"private def children{i} := children{i-1}.drop {size}")
        part = f"(children{i}.take {size})" if i+1 < len(batches) else f"children{i}"
        print(f"""private def block{i} : List Ref :=
  {listing([edge(j, p) for j, p in batch])}
private theorem block{i}_ok : total tail1 {part} block{i} = some {amounts[i]} := by
  decide +kernel
""")
    last = len(batches) - 1
    rest, proof = f"block{last}", f"block{last}_ok"
    for i in reversed(range(last)):
        print(f"""private def refs{i} := block{i} ++ {rest}
private theorem refs{i}_ok : total tail1 children{i} refs{i} = some {sum(amounts[i:])} :=
  T21.SplitReplay.join tail1 children{i} {size} block{i} {rest} {amounts[i]} {sum(amounts[i+1:])}
    block{i}_ok {proof}
""")
        rest, proof = f"refs{i}", f"refs{i}_ok"

    print(f"""theorem accepted : check (root 8 {totals[0]} refs0 :: tail1) = true :=
  root_ok 7 {totals[0]} refs0 tail1 tail1_ok refs0_ok

end T21.Eight

theorem T21.General.posets_eight : T21.General.posets 8 = {totals[0]} :=
  T21.SymReplay.posets_checked _ _ _ _ T21.Eight.accepted""")


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', newline='\n')
    if len(sys.argv) != 2 or sys.argv[1] not in ('6', '7', '8'):
        raise SystemExit('Usage: python generate_counts.py 6|7|8')
    size = int(sys.argv[1])
    if size == 8:
        emit_eight()
    else:
        emit_small(size)
