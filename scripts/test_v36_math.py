#!/usr/bin/env python3
"""Independent mathematical diagnostics, not Lean proof verification."""
from math import sin, pi, isclose
from cmath import exp
from fractions import Fraction

checks = 0
for d in range(1, 9):
    m, j = (1,)*d, (2,)*d
    add = lambda a,b: tuple(x+y for x,y in zip(a,b))
    neg = lambda a: tuple(-x for x in a)
    loc = [add(m,j),add(m,neg(j)),add(j,neg(m)),neg(add(m,j))]
    assert len(set(loc)) == 4
    def sub(a,b): return add(a,neg(b))
    g = lambda k: int(k == j)
    H = lambda n: (g(sub(n,m))+g(sub(m,n))+g(add(n,m))-g(sub(neg(n),m)))/2
    HF = lambda n: (g(sub(n,m))+g(add(n,m))+1j*g(sub(neg(n),m))-1j*g(sub(m,n)))/2
    for formula, coeff in [(H,(0.5,0.5,0.5,-0.5)),(HF,(0.5,-0.5j,0.5,0.5j))]:
        assert tuple(formula(n) for n in loc) == coeff
        assert sum(abs(formula(n)) for n in loc) == 2
        checks += 1
# The translation and Laplacian multipliers, for rational spacings and a range of dimensions.
for h in map(Fraction, ['1/8','1/2','1','3/2','5']):
    for d in range(1, 9):
        for k in range(-16,17):
            y = [float(Fraction(k+j,16)/h)*pi for j in range(d)]
            for x in y:
                t=float(h)*x
                a=exp(-1j*t)+exp(1j*t)-2
                b=-4*sin(t/2)**2
                assert abs(a-b) < 1e-12
                checks += 1
            val = sum(exp(-1j*float(h)*x)+exp(1j*float(h)*x)-2 for x in y)/float(h)**2
            omega=4/float(h)**2*sum(sin(float(h)*x/2)**2 for x in y)
            assert abs(val+omega) <= 1e-10*max(1,omega)
            checks += 1
        assert isclose(4/float(h)**2*sum(sin(pi/2)**2 for _ in range(d)),4*d/float(h)**2)
        checks += 1
print(f'V36 mathematical diagnostics: {checks} checks passed')
