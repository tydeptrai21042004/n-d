#!/usr/bin/env python3
"""Independent diagnostics for tensor reflection and absolute inversion.
These finite exact-arithmetic checks are not Lean proof certificates."""
from fractions import Fraction as Q
from itertools import product
from random import Random

# Gaussian rational arithmetic, with exact coordinates.
a=(Q(1,2),Q(1,2)); b=(Q(1,2),Q(-1,2)); zero=(Q(0),Q(0)); one=(Q(1),Q(0))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def prodc(xs):
    z=one
    for x in xs: z=mul(z,x)
    return z
def sumc(xs):
    z=zero
    for x in xs: z=add(z,x)
    return z
rng=Random(20261202); checks=0
for d in (1,2,3,4):
    grid=list(product((-1,0,1),repeat=d))
    for _ in range(6):
        fs=[{n:(Q(rng.randrange(-4,5),3),Q(rng.randrange(-4,5),3)) for n in (-1,0,1)} for _ in range(d)]
        f={n:prodc(fs[j][n[j]] for j in range(d)) for n in grid}
        for u,v in ((a,b),(b,a)):
            z=f.copy()
            for j in reversed(range(d)):
                z={n:add(mul(u,z[n]),mul(v,z[n[:j]+(-n[j],)+n[j+1:]])) for n in grid}
            for n in grid:
                assert z[n]==prodc(add(mul(u,fs[j][n[j]]),mul(v,fs[j][-n[j]])) for j in range(d)); checks+=1
        # Exact forward/inverse fold for arbitrary data, not only tensors.
        z={n:(Q(rng.randrange(-4,5),5),Q(rng.randrange(-4,5),5)) for n in grid}; orig=z.copy()
        for u,v,order in ((a,b,range(d)),(b,a,reversed(range(d)))):
            for j in order:
                z={n:add(mul(u,z[n]),mul(v,z[n[:j]+(-n[j],)+n[j+1:]])) for n in grid}
        assert z==orig; checks+=len(grid)
# Fourier, joint and separable synthesis by extracting the zero character.
def neg(n): return tuple(-x for x in n)
def plus(x,y): return tuple(i+j for i,j in zip(x,y))
def pmul(P,R):
    S={}
    for n,c in P.items():
        for m,e in R.items():
            k=plus(n,m); S[k]=add(S.get(k,zero),mul(c,e))
    return S
def kernel(n,kind,inverse=False):
    d=len(n)
    if kind=='F': return {neg(n) if inverse else n:one}
    if kind=='H':
        P={}
        for k,c in ((n,a),(neg(n),b)): P[k]=add(P.get(k,zero),c)
        return P
    P={(0,)*d:one}
    for j in range(d):
        k=tuple(n[j] if i==j else 0 for i in range(d)); R={}
        for w,c in ((k,a),(neg(k),b)): R[w]=add(R.get(w,zero),c)
        P=pmul(P,R)
    return P
for d in (1,2,3):
    grid=list(product((-1,0,1),repeat=d)); z=(0,)*d
    for kind in ('F','H','S'):
        for m,n in product(grid,repeat=2):
            assert pmul(kernel(m,kind),kernel(n,kind,True)).get(z,zero)==(one if m==n else zero); checks+=1
# Positive convolution mass, including physical normalization.
for d in (1,2,3):
    grid=list(product((-1,0,1),repeat=d))
    for h in (Q(1,3),Q(1),Q(3,2)):
        for _ in range(5):
            f={n:Q(rng.randrange(0,10),7) for n in grid}; g={n:Q(rng.randrange(0,10),11) for n in grid}; out={}
            for n,m in product(grid,repeat=2):
                k=plus(n,m);out[k]=out.get(k,Q(0))+h**d*f[n]*g[m]
            assert h**d*sum(out.values())==(h**d*sum(f.values()))*(h**d*sum(g.values()));checks+=1
print(f'V26: {checks} exact tensor-reflection, Gram and positive-mass diagnostics passed')
