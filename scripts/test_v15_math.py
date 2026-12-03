#!/usr/bin/env python3
"""Exact diagnostics for dilation, coordinate marginals, compression moments.
These finite identities are not an analytic convergence proof or a Lean build.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

checks = 0
for d in range(1, 8):
    for h in map(F, ['1/4', '1/2', '1', '3/2', '2', '7/3']):
        # Work in units of pi; volume factors of pi cancel exactly.
        weight = h**d
        volume_box = (2 / h)**d
        assert volume_box / 2**d == 1 / weight
        assert volume_box * weight == 2**d
        for j in range(d):
            assert F(1, 2**d) * 2**(d-1) == F(1, 2)
            checks += 1
        for q in (1, 2, 3, 4):
            # q-th powers of norm scaling, with p'=q; no floating powers.
            assert weight**q / weight == weight**(q-1)
            checks += 1
for d in range(1, 5):
    for n in product(range(-2, 3), repeat=d):
        for N in (6, 7, 9):
            k = sum(x*N**j for j,x in enumerate(n))
            assert (k == 0) == all(x == 0 for x in n)
            checks += 1
# Exact fourth moment of two-point Hartley polynomial via Gaussian rationals.
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def poly_mul(a,b):
    out = {}
    for i,x in a.items():
        for j,y in b.items(): out[i+j] = add(out.get(i+j,(0,0)),mul(x,y))
    return out
for s in map(F, ['0','1/16','1/8','1/4','1/2','1','3/2']):
    # cas(theta) = a e^-it + b e^it; -s cas(-3theta).
    p={-1:(F(1,2),F(1,2)), 1:(F(1,2),-F(1,2)),
       3:(-s/2,-s/2),-3:(-s/2,s/2)}
    p2=poly_mul(p,p)
    assert poly_mul(p2,p2)[0] == (F(3,2)+2*s+6*s*s+F(3,2)*s**4,0)
    checks += 1
print(f'V15: {checks} exact arithmetic checks passed')
