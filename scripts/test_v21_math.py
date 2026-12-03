#!/usr/bin/env python3
"""Independent finite diagnostics for tensor moments and the norm reduction.
These are numerical/algebraic regression tests, not Lean proofs."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import sin, asin, sqrt, pi
rng = Random(21)
checks = 0
# Finite-product fourth moments of rational complex data via squared modulus.
def mul(z,w): return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]
def norm2(z): return z[0]**2+z[1]**2
for d in range(1,5):
    for _ in range(16):
        f=[(Q(rng.randint(-5,5),3),Q(rng.randint(-5,5),7)) for _ in range(3)]
        vals=[]
        for row in product(f,repeat=d):
            z=(Q(1),Q(0))
            for w in row: z=mul(z,w)
            vals.append(z)
        for k in (1,2,3):
            assert sum(norm2(z)**k for z in vals)==sum(norm2(z)**k for z in f)**d
            checks+=1
# Exact finite separable transform factorization on m=8 over Q(sqrt(2)).
def add(z,w): return z[0]+w[0],z[1]+w[1]
def qm(z,w): return z[0]*w[0]+2*z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def prodq(xs):
    a=(Q(1),Q(0))
    for b in xs:a=qm(a,b)
    return a
cas=[(1,0),(0,1),(1,0),(0,0),(-1,0),(0,-1),(-1,0),(0,0)]
for d in (1,2,3):
    for _ in range(12):
        support=[0,1,5]
        f={n:Q(rng.randint(-7,7),8) for n in support}
        def H(k):
            v=(Q(0),Q(0))
            for n in support:v=add(v,qm((f[n],0),cas[n*k%8]))
            return v
        for k in product(range(8),repeat=d):
            v=(Q(0),Q(0))
            for n in product(support,repeat=d):
                v=add(v,prodq(qm((f[nj],0),cas[nj*kj%8]) for nj,kj in zip(n,k)))
            assert v==prodq(H(kj) for kj in k)
            checks+=1
# Physical Laplacian symbol range: explicit preimage; floating diagnostic only.
for d in (1,2,3,8):
    for h in (.125,.7,1.,2.5):
        for j in range(101):
            v=j/100; lam=4*d*v/h**2; y=2*asin(sqrt(v))/h
            assert -pi/h-1e-12 <= y <= pi/h+1e-12
            assert abs(4*d/h**2*sin(h*y/2)**2-lam)<=1e-10*max(1,lam)
            checks+=1
print(f'V21 mathematical diagnostics passed: {checks}')
