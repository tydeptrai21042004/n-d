#!/usr/bin/env python3
"""Independent finite regression of V11 mathematical formulas, not Lean verification."""
from collections import defaultdict
from itertools import product
from random import Random
from math import pi, sqrt, cos, sin, prod
from cmath import exp
rng=Random(11024)
checks=0
def conv(f,g,w):
    out=defaultdict(complex)
    for x,a in f.items():
        for y,b in g.items(): out[tuple(i+j for i,j in zip(x,y))]+=w*a*b
    return out
def close(a,b):
    assert abs(a-b)<=1e-8*max(1,abs(a),abs(b)),(a,b)
def F(f,y,h,w): return w*sum(a*exp(-1j*h*sum(i*j for i,j in zip(n,y))) for n,a in f.items())
def S(f,y,h,w): return w*sum(a*prod(cos(h*i*j)+sin(h*i*j) for i,j in zip(n,y)) for n,a in f.items())
for d in (1,2,3):
    grid=list(product(range(-2,3),repeat=d))
    for _ in range(24):
        f,g,k=[{n:complex(rng.randint(-3,3),rng.randint(-3,3)) for n in rng.sample(grid,5)} for _ in range(3)]
        for h in (.25,1,2):
            w=h**d
            lhs=conv(conv(f,g,w),k,w); rhs=conv(f,conv(g,k,w),w)
            for n in lhs.keys()|rhs.keys(): close(lhs.get(n,0),rhs.get(n,0))
            checks+=1
            close(w*sum(conv(f,g,w).values()),w*w*sum(f.values())*sum(g.values()));checks+=1
            y=[rng.uniform(-4,4) for j in range(d)]
            for j in range(d):
                yp=y.copy();yp[j]+=2*pi/h
                close(F(f,yp,h,w),F(f,y,h,w));checks+=1
            assert abs(F(f,y,h,w))<=w*sum(map(abs,f.values()))+1e-8;checks+=1
            assert abs(S(f,y,h,w))<=w*sqrt(2)**d*sum(map(abs,f.values()))+1e-8;checks+=1
# Trigonometric polynomials are sampled on an alias-free grid for a finite Parseval check.
for d in (1,2,3):
    grid=list(product(range(-2,3),repeat=d))
    mesh=list(product(range(7),repeat=d))
    for _ in range(12):
        f={n:complex(rng.randint(-3,3),rng.randint(-3,3)) for n in rng.sample(grid,5)}
        moment=sum(abs(F(f,[2*pi*j/7 for j in t],1,1))**2 for t in mesh)/len(mesh)
        close(moment,sum(abs(a)**2 for a in f.values()));checks+=1
print(f'V11 regression checks: {checks} passed (associativity, mass, periodicity, kernel bounds, finite Parseval)')
