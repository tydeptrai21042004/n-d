#!/usr/bin/env python3
"""Independent finite checks of V12 identities; no Lean kernel certification."""
from collections import defaultdict
from itertools import product
from random import Random
from math import cos, sin, prod
from cmath import exp
rng = Random(12024)
a,b = (1+1j)/2,(1-1j)/2
checks=0
def close(x,y):
    global checks
    assert abs(x-y) <= 1e-8*max(1,abs(x),abs(y)), (x,y)
    checks+=1
def flip(n,j): return tuple(-x if k==j else x for k,x in enumerate(n))
def neg(n): return tuple(-x for x in n)
def mix(f,r,inv=False):
    A,B=(b,a) if inv else (a,b)
    return {n:A*f.get(n,0)+B*f.get(r(n),0) for n in f.keys()|{r(n) for n in f}}
def tensor(f,d,inv=False):
    for j in (reversed(range(d)) if inv else range(d)):
        f=mix(f,lambda n:flip(n,j),inv)
    return f
def energy(f): return sum(abs(x)**2 for x in f.values())
def F(f,y,h): return h**len(y)*sum(v*exp(-1j*h*sum(x*t for x,t in zip(n,y))) for n,v in f.items())
def H(f,y,h): return h**len(y)*sum(v*(cos(h*sum(x*t for x,t in zip(n,y)))+sin(h*sum(x*t for x,t in zip(n,y)))) for n,v in f.items())
def S(f,y,h): return h**len(y)*sum(v*prod(cos(h*x*t)+sin(h*x*t) for x,t in zip(n,y)) for n,v in f.items())
def conv(f,g,w):
    out=defaultdict(complex)
    for n,v in f.items():
        for m,u in g.items(): out[tuple(x+y for x,y in zip(n,m))]+=w*v*u
    return out
for d in range(1,5):
    grid=list(product(range(-2,3),repeat=d))
    for trial in range(24):
        f,g=[{n:complex(rng.randint(-4,4),rng.randint(-4,4)) for n in rng.sample(grid,5)} for _ in range(2)]
        if trial==0: f={}
        tf=tensor(f,d); tg=tensor(g,d)
        close(energy(tf),energy(f)); close(energy(mix(f,neg)),energy(f))
        ti=tensor(tf,d,True)
        for n in f.keys()|ti.keys(): assert abs(f.get(n,0)-ti.get(n,0))<1e-9
        checks+=1
        for h in (.25,1.,2.):
            y=[rng.uniform(-4,4) for _ in range(d)]
            close(S(f,y,h),F(tf,y,h)); close(H(f,y,h),F(mix(f,neg),y,h))
            close(S(tensor(conv(tf,tg,h**d),d,True),y,h),S(f,y,h)*S(g,y,h))
            for T in (F,H,S): close(T(f,y,h),h**d*T(f,[h*t for t in y],1.))
print(f'V12 regression checks: {checks} passed (separable representation, reflection energy, inversion, factorization, physical scaling)')
