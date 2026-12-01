#!/usr/bin/env python3
"""Numerical checks of normalized Young rows, finite moments and point witnesses.
Not a Lean verification or proof of the inequalities.
"""
from itertools import product
from random import Random
from collections import defaultdict
from math import isclose, inf
rng = Random(20261201)
cases = 0
max_ratio = 0.0
for d in (1,2,3):
    grid = list(product(range(-2,3), repeat=d))
    for _ in range(25):
        s = rng.sample(grid, min(len(grid),7))
        v = rng.sample(grid, min(len(grid),6))
        f = {x: complex(rng.randint(-3,3),rng.randint(-3,3)) for x in s}
        g = {x: complex(rng.randint(-3,3),rng.randint(-3,3)) for x in v}
        if not any(f.values()): f[s[0]] = 1
        if not any(g.values()): g[v[0]] = 1
        t = {tuple(a+b for a,b in zip(x,y)) for x in s for y in v}
        t.add((100,)*d) # deliberately zero overlap
        for p,q in ((1,1),(1,2),(2,1),(4/3,4/3),(1.2,1.5),(1.5,2),(1.1,3)):
            gamma = 1/p+1/q-1
            r = 1/gamma
            alpha = 1/p-gamma
            beta = 1/q-gamma
            M = sum(abs(a)**p for a in f.values()); N = sum(abs(b)**q for b in g.values())
            A = {x:abs(a)**p/M for x,a in f.items()}; B = {x:abs(b)**q/N for x,b in g.items()}
            D = M**(1/p)*N**(1/q)
            output = []; masses = []
            for z in t:
                ys=[tuple(a-b for a,b in zip(z,x)) for x in s]
                mass=sum(A[x]*B.get(y,0) for x,y in zip(s,ys))
                amp=sum(A[x]**(1/p)*B.get(y,0)**(1/q) for x,y in zip(s,ys))
                assert amp <= mass**gamma + 2e-12
                if mass>0:
                    H=sum(A[x]**alpha*B.get(y,0)**beta*(A[x]*B.get(y,0)/mass)**gamma for x,y in zip(s,ys))
                    assert H <= 1+2e-12
                zc=sum(f[x]*g.get(y,0) for x,y in zip(s,ys))
                output.append((abs(zc)/D)**r); masses.append(mass)
            assert sum(masses) <= 1+2e-12
            assert sum(output) <= 1+2e-12
            max_ratio=max(max_ratio,sum(output)**(1/r)); cases += 1
# Check all finite and infinite endpoint norms of the convolution point witness,
# using the manuscript's h^d normalization.
for d in (1,2,3):
    for h in (.25,1,2,5):
        w=h**d
        for p,q,r in ((1,1,1),(1,inf,inf),(inf,1,inf),(2,2,inf),(4/3,4/3,2),(1,2,2),(2,1,2)):
            rec=lambda p:0 if p==inf else 1/p
            n=lambda p:w**(rec(p)-1)
            assert isclose(n(r)/(n(p)*n(q)),1,rel_tol=1e-12)
            cases += 1
print(f'V8 Young inequality and point witness checks: {cases}/{cases} passed; largest random finite norm ratio = {max_ratio:.9f}')
