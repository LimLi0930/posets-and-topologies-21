#!/usr/bin/env python3
"""Sum the labeled posets by their number of minimal elements, then apply the
Stirling transform. No use of the expected P(21), T(21) or modular results
until the final check. Python 3.10+, standard library. Run without -O.
Pass a file of newly evaluated rows for a separate comparison of graph values.
"""
from pathlib import Path
from math import comb, factorial, prod
import sys,json
base=Path(__file__).resolve().parent
P,G20,G21=json.loads((base/'inputs.json').read_text())

def ratio(a,b):
    q,r=divmod(a,b)
    if r:raise ArithmeticError((a,b))
    return q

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
