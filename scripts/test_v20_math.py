#!/usr/bin/env python3
"""Independent finite diagnostics for V20; no claim of kernel verification."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import floor
rng = Random(20)
checks = 0
# Frequency reduction in units of pi, exact rational arithmetic.
for _ in range(250):
    y = Q(rng.randint(-10000,10000), rng.randint(1,50))
    k = floor((y+1)/2)
    z = y-2*k
    assert -1 <= z < 1 and y == z+2*k
    checks += 1
# Exact arithmetic in Z[sqrt(2)] for the finite grid m=8.
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(a,b): return a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
cas = [(1,0),(0,1),(1,0),(0,0),(-1,0),(0,-1),(-1,0),(0,0)]
for d in (1,2):
    grid=list(product(range(8), repeat=d))
    L=len(grid)
    for sep in (False,True):
        def kern(n,k):
            if not sep: return cas[sum(x*y for x,y in zip(n,k))%8]
            v=(1,0)
            for x,y in zip(n,k): v=mul(v,cas[x*y%8])
            return v
        A=[[kern(n,k) for k in grid] for n in grid]
        for i in range(L):
            for j in range(L):
                v=(0,0)
                for x,y in zip(A[i],A[j]): v=add(v,mul(x,y))
                assert v==(L if i==j else 0,0)
                checks+=1
# Exact two-point norm ratio from the manuscript, with no floating approximation.
s=Q(1,8)
assert Q(3,2)+2*s+6*s*s+Q(3,2)*s**4==Q(15107,8192)
assert Q(1,8)**4==Q(1,16)**3
assert (1+Q(1,16))**3==Q(4913,4096)
assert Q(15107,8192)/Q(4913,4096)==Q(15107,9826)>Q(3,2)
checks+=4
# Exact sparse attainment with signed maximal entries, and preservation of old samples.
for L in (8,16,32):
    for s in range(1,L+1):
        M=Q(7,3); delta=Q(5,11)
        A=[M if i%2 else -M for i in range(L)]
        E=[(delta if A[i]>=0 else -delta) if i<s else Q(0) for i in range(L)]
        assert abs(sum(x*y for x,y in zip(A,E))/L)==Q(s,L)*M*delta
        assert sum(e!=0 for e in E)==s
        checks+=2
for _ in range(50):
    u=[Q(rng.randint(-200,200),13) for _ in range(12)]
    eps=Q(1,5); delta=2*eps
    old=[u[0]+eps]+[Q(0)]*11
    for j in range(1,12):
        pred=sum(old[:j])/j
        nxt=old.copy(); nxt[j]=pred+delta*floor((u[j]-pred)/delta+Q(1,2))
        assert nxt[:j]==old[:j]
        assert max(abs(u[k]-nxt[k]) for k in range(j+1))<=eps
        checks+=2
        old=nxt
print(f'V20: {checks} exact arithmetic checks passed')
