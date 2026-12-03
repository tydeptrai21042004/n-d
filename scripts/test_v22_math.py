#!/usr/bin/env python3
"""Independent checks for residue classes, exact sparse signs and tensor slices.
Not a Lean compilation test."""
from itertools import product
from fractions import Fraction as F
from random import Random
from math import prod
checks=0
# sqrt(2)-scaled cas(pi*k/4) values represented exactly by pairs a+b*sqrt(2).
cas8=[(1,0),(0,1),(1,0),(0,0),(-1,0),(0,-1),(-1,0),(0,0)]
for l in range(1,17):
    m=8*l
    residue=[4*j+1 for j in range(2*l)]
    assert len(set(residue))==m//4; checks+=1
    for k in residue:
        assert 0<=k<m and abs(cas8[k%8][1])==1 and cas8[k%8][0]==0; checks+=1
    for d in range(1,9):
        joint=(2*l)*m**(d-1)
        sep=(2*l)**d
        assert joint==m**d//4; checks+=1
        assert sep==m**d//4**d; checks+=1
        for s in {0,1,joint//2,joint}:
            assert 0<=s<=joint; checks+=1
        for s in {0,1,sep//2,sep}:
            assert 0<=s<=sep; checks+=1
# Verify exact residue subsets and actual kernel phases on manageable grids.
for l,d in [(1,1),(2,1),(1,2),(2,2),(1,3),(2,3)]:
    m=8*l; L=m**d
    J=list(product(range(1,m,4), *[range(m)]*(d-1)))
    S=list(product(*[range(1,m,4)]*d))
    assert len(J)==L//4 and len(S)==L//4**d; checks+=2
    for k in J:
        assert cas8[k[0]%8] in [(0,1),(0,-1)]; checks+=1
    for k in S:
        assert all(cas8[x%8] in [(0,1),(0,-1)] for x in k); checks+=1
    # The signs exactly saturate the relevant row; factors sqrt(2)^d are kept symbolic.
    for A,dd in [(J,1),(S,d)]:
        for s in {0,1,len(A)//2,len(A)}:
            sign=lambda k: prod(cas8[x%8][1] for x in k[:dd])
            assert sum(sign(k)**2 for k in A[:s])==s; checks+=1
# Nonrectangular coordinate slices: arbitrary exact scalar kernels and input data.
rng=Random(22)
for d in range(1,6):
    for _ in range(40):
        f={tuple(rng.randint(-2,2) for _ in range(d+1)):F(rng.randint(-5,5),7) for _ in range(15)}
        f={k:v for k,v in f.items() if v}
        heads={k[0] for k in f}; tails={k[1:] for k in f}
        w=[{i:F(rng.randint(-4,4),3) for i in range(-2,3)} for _ in range(d+1)]
        direct=sum(v*prod(w[j][x] for j,x in enumerate(k)) for k,v in f.items())
        sliced=sum(w[0][a]*sum(f.get((a,)+b,0)*prod(w[j+1][x] for j,x in enumerate(b)) for b in tails) for a in heads)
        assert direct==sliced; checks+=1
        for p in [1,2,3,4]:
            assert sum(abs(v)**p for v in f.values())==sum(abs(f.get((a,)+b,0))**p for a in heads for b in tails); checks+=1
print(f'V22 mathematical regression: {checks} checks passed')
