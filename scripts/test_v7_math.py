#!/usr/bin/env python3
"""Finite exact-arithmetic checks of the V7 output-local cutoff construction.
Does not verify any Lean declaration or infinite-dimensional theorem.
"""
import random
from itertools import product
from math import inf

rng = random.Random(20261201)
coefficients = ((1, 0, 0, 0), (.5, .5, .5, -.5), (.5, -.5j, .5, .5j), (2+1j, -3j, -1, 2j))

def preimage(j,x,z):
    return tuple((v-u, u-v, v+u, -v-u)[j] for u,v in zip(x,z))

def term(c,f,g,x,z):
    return f.get(x,0)*sum(g.get(preimage(j,x,z),0)*a for j,a in enumerate(c))

def norm(f,p):
    if p == inf:
        return max((abs(v) for v in f.values()),default=0)
    return sum(abs(v)**p for v in f.values())**(1/p)

cases = 0
for d in (1,2,3):
    coords=list(product(range(-2,3),repeat=d))
    for _ in range(40):
        f={x:complex(rng.randint(-3,3),rng.randint(-3,3)) for x in rng.sample(coords,min(8,len(coords)))}
        g={x:complex(rng.randint(-3,3),rng.randint(-3,3)) for x in rng.sample(coords,min(8,len(coords)))}
        s=set(rng.sample(list(f),rng.randrange(len(f)+1)))
        t=set(rng.sample(coords,min(4,len(coords))))
        needed={preimage(j,x,z) for j in range(4) for x in s for z in t}
        F={x:f[x] for x in s}
        G={x:g[x] for x in needed if x in g}
        for p in (1,4/3,2,3,inf):
            assert norm(F,p) <= norm(f,p)+1e-12
            assert norm(G,p) <= norm(g,p)+1e-12
        for c in coefficients:
            for z in t:
                assert sum(term(c,F,G,x,z) for x in F)==sum(term(c,f,g,x,z) for x in s)
            cases+=1
# A genuinely non-finite second input (constant sequence) is evaluated only
# at the finite set of needed indices. The first input is finitely supported.
for d in (1,2,3):
    coords=list(product(range(-2,3),repeat=d))
    for _ in range(20):
        F={x:complex(rng.randint(-4,4),rng.randint(-4,4)) for x in rng.sample(coords,min(5,len(coords)))}
        t=set(rng.sample(coords,min(4,len(coords))))
        G={preimage(j,x,z):1 for j in range(4) for x in F for z in t}
        for c in coefficients:
            for z in t:
                assert sum(term(c,F,G,x,z) for x in F)==sum(F.values())*sum(c)
            assert norm(G,inf)==1
            cases+=1
print(f'V7 output-local cutoff checks: {cases}/{cases} passed')
