import Std
import Lean.Data.Json
import StirlingInputs

/-!
# Runtime audit of the two wheel tables

    lake env lean --run CheckTables.lean PATH_TO_W20.tsv PATH_TO_W21.tsv
    lake env lean --run CheckTables.lean report inputs.json PATH_TO_W21.tsv

This is an executable file check. It connects the supplied data to the six
antichain inputs of Arithmetic.lean, but the kernel does not certify this
execution. In particular the check does not recompute the individual W values.
The second command lists the 12 + 10 + 3 numerical targets of StirlingInputs.totals.
-/

namespace T21.CheckTables

structure Targets where
  n : Nat
  rows : Nat
  bound : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat

/-- Use the very same bounds and six antichain inputs as the proof. -/
def small : Targets where
  n := 20
  rows := 8925
  bound := Arithmetic.prior 17
  a2 := Arithmetic.b2
  a3 := Arithmetic.b3
  a4 := Arithmetic.b4

def large : Targets where
  n := 21
  rows := 11845
  bound := Arithmetic.prior 18
  a2 := Arithmetic.a2
  a3 := Arithmetic.a3
  a4 := Arithmetic.a4

/-- Compare the two arrays used at 21 points with Lean's constants. The
    companion command `python3 verify.py --sources` rebuilds the JSON from
    the cited data. The middle array is used only in the 20-point check. -/
def auditLower (file : String) : IO Unit := do
  let raw ← IO.FS.readFile file
  let parsed : Except String (List (Array Nat)) := Lean.Json.parse raw >>= Lean.fromJson?
  let .ok [p, _, g] := parsed
    | throw <| IO.userError s!"{file}: expected three arrays of natural numbers"
  if p.size != 21 || g.size != 16 then
    throw <| IO.userError s!"{file}: expected 21 poset counts and 16 moments for N=21"
  for n in [0:21] do
    if p[n]! != Arithmetic.prior n then
      throw <| IO.userError s!"{file}: P({n}) differs from Arithmetic.prior"
  for n in [9:21] do
    let mut t := 0
    for k in [0:n+1] do
      t := t + Arithmetic.stirling n k * p[k]!
    if t != StirlingInputs.table n then
      throw <| IO.userError s!"{file}: T({n}) differs from StirlingInputs.table"
    IO.println s!"T({n})={t}"
  for m in [0:16] do
    if g[m]! != Arithmetic.g21 m then
      throw <| IO.userError s!"{file}: G({m},{21-m}) differs from Arithmetic.g21"
    if 6 ≤ m then
      IO.println s!"G({m},{21-m})={g[m]!}"

abbrev fact := Arithmetic.factorial

/-- Encode the seven sizes in base 19. All of them are at most 18.
    The six rim coordinates start at offset i and run in step 1 or 5 mod 6. -/
def key (row : Array Nat) (i step : Nat) : Nat := Id.run do
  let mut result := row[0]!
  for t in [0:6] do
    result := 19 * result + row[1 + (i + step*t) % 6]!
  return result

private def failAt {α : Type} (file : String) (line : Nat) (msg : String) : IO α :=
  throw <| IO.userError s!"{file}:{line}: {msg}"

def audit (file : String) (target : Targets) : IO Unit := do
  let lines ← IO.FS.lines file
  let n := target.n - 1
  let d := n - 2
  let tuples := fact (d+6) / (fact d * fact 6)
  let mut seen : Std.HashSet Nat := Std.HashSet.emptyWithCapacity tuples
  let mut mass := 0
  let mut pairs := 0
  let mut triples := 0
  let mut positive := 0
  let mut negative := 0
  if lines.size != target.rows then
    throw <| IO.userError s!"{file}: expected {target.rows} rows, found {lines.size}"
  for idx in [0:lines.size] do
    let line := idx + 1
    let fields := (lines[idx]!.dropRightWhile (· == '\r')).splitOn "\t"
    if fields.length != 8 then
      failAt file line "expected eight tab-separated columns"
    let mut row : Array Nat := #[]
    for field in fields do
      let some v := field.toNat? | failAt file line "expected a natural number"
      row := row.push v
    let c := row[0]!
    let value := row[7]!
    if value == 0 || value > target.bound then
      failAt file line "graph count outside the interval [1, P(d)]"
    let mut total := 0
    let mut den := 1
    for j in [0:7] do
      let s := row[j]!
      if s > d then failAt file line "class size exceeds the vertex count"
      total := total + s
      den := den * fact s
    if total != d then failAt file line s!"expected class sizes summing to {d}"
    if fact d % den != 0 then failAt file line "nonintegral multinomial"
    let ways := fact d / den
    let w := value * ways
    let mut orbit : Array Nat := #[]
    for step in [1,5] do
      for i in [0:6] do
        let id := key row i step
        if orbit.contains id then continue
        if seen.contains id then failAt file line "duplicate dihedral orbit"
        orbit := orbit.push id
        seen := seen.insert id
        -- The opposite of i is the same in either traversal direction.
        let a := row[i+1]!
        let g := row[1+(i+3)%6]!
        mass := mass + ways
        pairs := pairs + w
        triples := triples + c*w
        -- Twice H. Track both signs separately to avoid truncated subtraction.
        positive := positive + (a*(a-1) + g*(g-1) + c*(c-1))*w
        negative := negative + ((a+g)*c + 4*a*g)*w
  -- All distinct keys are valid ordered compositions, so equality with the
  -- stars-and-bars count proves coverage without enumerating them again.
  if seen.size != tuples || mass != 7^d then
    throw <| IO.userError s!"{file}: failed coverage or multinomial mass check"
  let scale := n*(n-1)
  if scale*pairs != 2*target.a2 then
    throw <| IO.userError s!"{file}: the pair sum does not equal 2*A2"
  if scale*triples != 6*target.a3 then
    throw <| IO.userError s!"{file}: the triple sum does not equal 6*A3"
  if scale*positive != 24*target.a4 + scale*negative then
    throw <| IO.userError s!"{file}: the doubled four-set sum does not equal 24*A4"
  IO.println s!"N={target.n}: {lines.size} orbits, {seen.size} ordered tuples, mass={mass}"
  IO.println s!"  A2={scale*pairs/2}"
  IO.println s!"  A3={scale*triples/6}"
  IO.println s!"  A4={scale*(positive-negative)/24}"

end T21.CheckTables

def main (args : List String) : IO Unit := do
  match args with
  | ["report", lower, file21] =>
    T21.CheckTables.auditLower lower
    T21.CheckTables.audit file21 T21.CheckTables.large
    IO.println "All 25 numerical targets match the supplied data (runtime check only)."
  | [file20, file21] =>
    T21.CheckTables.audit file20 T21.CheckTables.small
    T21.CheckTables.audit file21 T21.CheckTables.large
    IO.println "Both tables match all six antichain inputs."
  | _ =>
    throw <| IO.userError "Usage: lake env lean --run CheckTables.lean [W20.tsv | report inputs.json] W21.tsv"
