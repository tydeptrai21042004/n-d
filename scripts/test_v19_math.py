#!/usr/bin/env python3
"""Exact finite algebra diagnostics for V19 and the English manuscript.
No numerical test is a proof of continuous norm convergence or Lean compilation.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
rng = Random(19)
checks = 0

def add(x,y): return (x[0]+y[0], x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def pmul(P,R):
    S={}
    for i,a in P.items():
        for j,b in R.items():
            k=tuple(x+y for x,y in zip(i,j))
            S[k]=add(S.get(k,(0,0)),mul(a,b))
    return S
for d in (1,2,3):
    for trial in range(20):
        P={tuple(rng.randrange(-2,3) for _ in range(d)):(Q(rng.randrange(-3,4),3),Q(rng.randrange(-3,4),5)) for _ in range(5)}
        C={tuple(-x for x in k):(a,-b) for k,(a,b) in P.items()}
        R=pmul(P,C)
        T={(0,)*d:(1,0)}
        for q in (2,4,6,8):
            T=pmul(T,R)
            for N in (20,21,25):
                encoded=(0,0)
                for k,v in T.items():
                    if sum(x*N**i for i,x in enumerate(k))==0:
                        encoded=add(encoded,v)
                assert encoded==T.get((0,)*d,(0,0))
                checks+=1
for m in (8,16,24,32,40):
    active=[k for k in range(m) if k%8 in (1,5)]
    assert len(active)==m//4
    checks+=1
    # Count joint and separable max-modulus rows using residue arithmetic.
    for d in (1,2,3,4):
        assert len(active)*m**(d-1)==m**d//4
        assert len(active)**d==m**d//4**d
        checks+=2
for d in (1,2,3):
    for trial in range(30):
        L=2**d
        A=[[Q(rng.randint(-8,8),4) for _ in range(L)] for _ in range(L)]
        w=[Q(rng.randint(0,8),7) for _ in range(L)]
        B=[sum(wk*abs(a) for wk,a in zip(w,row))/L for row in A]
        n=max(range(L),key=lambda i:B[i]); E=[wk*(1 if a>=0 else -1) for wk,a in zip(w,A[n])]
        assert abs(sum(a*e for a,e in zip(A[n],E))/L)==B[n]
        assert max(abs(sum(a*e for a,e in zip(row,E))/L) for row in A)==B[n]
        checks+=2
print(f'V19: {checks} exact arithmetic checks passed')
