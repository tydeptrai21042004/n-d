#!/usr/bin/env python3
"""Independent diagnostics for the V28 HY assembly; not Lean proofs."""
from fractions import Fraction as F
import math, cmath
checks=0
# Integer multiplication preserves zero frequencies exactly.
for k in range(-32,33):
    if not k: continue
    for a in range(-20,21):
        for b in range(-4,5):
            assert ((k*a,k*b)==(0,0)) == ((a,b)==(0,0))
            checks+=1
# Arbitrary nonzero integer point-mass moments on a periodic grid.
# Prime grid length avoids aliasing for all tested k.
N=1021
angles=[2*math.pi*j/N for j in range(N)]
for q in (2,2.5,3,4,6,8,12):
    base=sum(abs(math.cos(t)+math.sin(t))**q for t in angles)/N
    for k in range(-25,26):
        if not k: continue
        for z in (1+0j,2-3j,-0.5j):
            val=sum(abs(z*(math.cos(k*t)+math.sin(k*t)))**q for t in angles)/N/abs(z)**q
            assert math.isclose(val,base,rel_tol=1e-11,abs_tol=1e-11)
            checks+=1
# Rational fourth-power separation, not floating fourth roots.
for d in range(2,65):
    assert F(3,2)**d>2
    assert F(15107,9826)**d>F(3,2)**d
    checks+=2
# Exact ratio for arbitrary positive finite rational C and d.
for a in range(2,20):
    for b in range(1,a):
        c=F(a,b)
        for d in range(1,13):
            assert c**d/c==c**(d-1)
            assert (c**d>c)==(d>=2)
            checks+=2
print(f'V28 mathematical diagnostics: {checks} passed')
