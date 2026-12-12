#!/usr/bin/env python3
"""Sum the labeled posets by their number of minimal elements, then apply the
Stirling transform. No use of the expected P(21), T(21) or modular results
until the final check. Python 3.10+, standard library. Run without -O.
Pass a file of newly evaluated rows for a separate comparison of graph values.
"""
import csv
from hashlib import sha256
import json
from math import comb, factorial, prod
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent

# Rafael Ayala, arXiv:2612.07927, Table 2. See SOURCES.md for attribution.
G17_3 = 18539029019606797121385291203257246065878


def source_lines(name, digest):
    # Normalize line endings for checkouts with automatic CRLF conversion.
    text = (base / name).read_text(encoding="utf-8")
    if sha256(text.encode()).hexdigest() != digest:
        raise ValueError(f"{name} differs from the cited data release")
    return text.splitlines()


def rebuild_inputs():
    """Rebuild all three arrays before reading the project's wheel tables."""
    hist = {0: [(1, 1)]}
    for line in source_lines("ayala_d_histograms.txt",
                             "f27de5b782a2dd9a2c230359f38f52d1e32712768962b8936edeb2f6179503f6"):
        if not line.strip() or line.startswith("#"):
            continue
        if header := re.fullmatch(r"d-histogram for n=(\d+):", line):
            m = int(header[1])
            hist[m] = []
        elif entry := re.fullmatch(r"\s*d=(\d+): (\d+)", line):
            hist[m].append((int(entry[1]), int(entry[2])))
        else:
            raise ValueError(f"Unexpected histogram line {line!r}")

    rows = csv.DictReader(source_lines("ayala_moments.csv",
                          "eb139efdea5427089520dec628947794f3e8516f4ac564aefeb3c43d8aacc759"))
    published = {int(r["m"]): [int(r[f"G_m_{k}"]) for k in range(5)] for r in rows}
    if set(hist) != set(range(16)) or set(published) != set(range(17)):
        raise ValueError("Incomplete lower-order data")

    def moment(m, k):
        if m in hist:
            return sum(count * d**k for d, count in hist[m])
        if m == 16 and 0 <= k <= 4:
            return published[16][k]
        if (m, k) == (17, 3):
            return G17_3
        raise ValueError(f"Missing input G({m},{k})")

    for m in range(16):
        if [moment(m, k) for k in range(5)] != published[m]:
            raise ValueError(f"Source tables disagree at size {m}")

    # Solve the triangular marked-minima equations down to k = 3.
    # L(n,1) + L(n,2) uses only P(n-1). No W20 or W21 data enter here.
    posets = [moment(m, 0) for m in range(16)]
    for n in range(16, 21):
        layers = [0] * (n + 1)
        for k in range(n, 2, -1):
            marked = comb(n, k) * moment(n - k, k)
            layers[k] = marked - sum(comb(j, k) * layers[j] for j in range(k + 1, n + 1))
            if layers[k] <= 0:
                raise ValueError(f"Invalid layer L({n},{k})")
        posets.append((n + comb(n, 2)) * posets[-1] + sum(layers))
    if posets[16] != published[16][0]:
        raise ValueError("P(16) disagrees with the published moment table")

    g20 = [moment(m, 20 - m) for m in range(18)]
    g21 = [moment(m, 21 - m) for m in range(16)]
    return posets, g20, g21


P, G20, G21 = rebuild_inputs()
if [P, G20, G21] != json.loads((base / "inputs.json").read_text(encoding="utf-8")):
    raise ValueError("Published lower-order inputs disagree with inputs.json")

def ratio(a,b):
    q,r=divmod(a,b)
    if r:raise ArithmeticError((a,b))
    return q


def fixed_four(wheels):
    """Recompute A4 by the fixed-label formula of TupleSums.quadruples."""
    # Removing two center labels enumerates each 16-label profile once.
    # Only the center and the two opposite, equal-sign colors contribute.
    doubled = profiles = 0
    for center, *rim in wheels:
        if center < 2:
            continue
        sizes = [center - 2, *rim]
        profiles += 1
        weight = ratio(factorial(16), prod(factorial(x) for x in sizes))
        for i in (0, 1, 4):
            for j in (0, 1, 4):
                score = 2 if i == j else (-1 if 0 in (i, j) else -4)
                sizes[i] += 1
                sizes[j] += 1
                doubled += score * weight * wheels[tuple(sizes)]
                sizes[j] -= 1
                sizes[i] -= 1
    assert profiles == comb(22, 6) and doubled >= 0
    return comb(20, 4) * ratio(doubled, 2)


def count(N,fn,G):
    n=N-1
    d=n-2
    complete={}
    rows=0
    for line in fn.read_text().splitlines():
        c,*z,v=map(int,line.split())
        assert len(z)==6 and min([c]+z)>=0 and c+sum(z)==d and 0<v<=P[d]
        rows+=1
        for zz in (z,z[::-1]):
            for i in range(6):
                key=(c,*zz[i:],*zz[:i])
                if key in complete:
                    assert complete[key]==v
                else:
                    complete[key]=v
    assert len(complete)==comb(d+6,6),(len(complete),comb(d+6,6))
    pair=triple=quad=mass=0
    for key,v in complete.items():
        c,a,_,_,b,_,_=key
        ways=ratio(factorial(d),prod(factorial(i) for i in key))
        mass+=ways
        w=v*ways
        pair+=w
        triple+=c*w
        # Twice the dual-averaged weight. Divide by 2 in the last step.
        quad+=(a*(a-1)+b*(b-1)-(a+b)*c-4*a*b+c*(c-1))*w
    assert mass==7**d
    A=[ratio(n*(n-1)*x,y) for x,y in [(pair,2),(triple,6),(quad,24)]]
    if N == 21:
        assert fixed_four(complete) == A[2]
    L=[0,N*P[n],comb(N,2)*P[n]]
    for j,x in enumerate(A,start=3):L.append(ratio(N*x,j))
    for k in range(6,N+1):
        f=sum((-1)**i*comb(N-k,i)*G[N-k-i]for i in range(N-k+1))
        L.append(comb(N,k)*f)
    assert len(L)==N+1 and all(x>0 for x in L[1:])
    assert all(x%comb(N,k)==0 for k,x in enumerate(L))
    total=sum(L)
    # Build Stirling numbers S(N,i) by inserting one new label.
    row=[1]+[0]*N
    for i in range(1,N+1):row=[0]+[j*row[j]+row[j-1]for j in range(1,N+1)]
    delta=sum(P[j]*row[j]for j in range(N))
    print('N',N,'representatives',rows,'ordered compositions',len(complete))
    print('A',*A)
    for k in range(1,N+1):print('L',N,k,L[k])
    print('P',N,total)
    print('T-P',N,delta)
    print('T',N,total+delta)
    if N==20:
        assert total==P[20] and total+delta==2444993644239788020763559347254270305422234
    if N==21:
        assert (total+delta)%8781255685762560000==7916627188582330459
        assert 10133645115768118514265726926970758906654650459<=total+delta<=14819931773944774783836591139902280561456570459
    return complete

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please keep assertions enabled')
    if sys.argv[1:] == ["--sources"]:
        print("Reproduced all 55 values in inputs.json from the cited lower-order data.")
        print("P(19) =", P[19])
        print("P(20) =", P[20])
        raise SystemExit(0)
    w20=count(20,base/'W20.tsv',G20)
    w21=count(21,base/'W21.tsv',G21)
    require_full=None
    args=sys.argv[1:]
    if args and args[0] in ('--full20','--full21'):
        require_full=int(args.pop(0)[-2:])
        assert len(args)==1
    for path in args:
        seen=set()
        for row in Path(path).read_text().splitlines():
            *k,v=map(int,row.split())
            got=w21 if sum(k)==18 else w20
            assert got[tuple(k)]==v,(k,v,got[tuple(k)])
            seen.add(tuple(k))
        if require_full:
            keys={tuple(map(int,line.split())) for line in (base/f'W{require_full}.in').read_text().splitlines()}
            assert seen==keys,(len(keys-seen),len(seen-keys))
        print('verified',path,len(seen))
