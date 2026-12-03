#!/usr/bin/env python3
"""Independent checks of V46/47 infinite-series mathematics, not Lean proofs.
Exact integer counts on the unwrapped lattice; sparse wave power series.
"""
from collections import defaultdict
from itertools import product
from math import cos, sin, cosh, sinh, sqrt, factorial, pi, exp
import cmath

checks=0

def ck(ok):
    global checks
    assert ok
    checks+=1

def close(a,b,tol=4e-11):
    ck(abs(a-b)<=tol*max(1,abs(a),abs(b)))

def shift(n,j,s):
    a=list(n);a[j]+=s;return tuple(a)

def jump(v,d):
    w=defaultdict(int)
    for n,a in v.items():
        for j in range(d):
            for s in (-1,1):w[shift(n,j,s)]+=a
    return w

def A(v,d,h):
    w=defaultdict(float)
    for n,a in v.items():w[n]+=2*d*a/h**2
    for n,a in jump(v,d).items():w[n]-=a/h**2
    return w

def fourier(v,h,y):
    return sum(a*cmath.exp(-1j*h*sum(x*z for x,z in zip(n,y))) for n,a in v.items())

def wave(d,h,c,t,N=18):
    # Values here are h^d times the physical kernels.
    v={(0,)*d:1.};C=defaultdict(float);S=defaultdict(float)
    for k in range(N+1):
        a=(-1)**k*(c*t)**(2*k)/factorial(2*k)
        b=(-1)**k*(c*t)**(2*k)*t/factorial(2*k+1)
        for n,z in v.items():C[n]+=a*z;S[n]+=b*z
        ck(sum(abs(x) for x in v.values()) <= (4*d/h**2)**k*(1+1e-11))
        if k<N:v=A(v,d,h)
    return C,S

for d in (1,2,3):
    v={(0,)*d:1}; reach=[v]
    for k in range(1,3*d+1):
        v=jump(v,d);reach.append(v)
        ck(sum(v.values())==(2*d)**k)
    for n in product(range(-3,4),repeat=d):
        k=sum(map(abs,n)); count=reach[k].get(n,0)
        # shortest path multiplicity is exactly multinomial.
        mult=factorial(k)
        for x in n:mult//=factorial(abs(x))
        ck(count==mult and count>0)
        for h,t in ((.75,.03),(1.4,.2)):
            term=exp(-2*d*t/h**2)*(t/h**2)**k/factorial(k)*count
            ck(term>0)
    for h in (.8,1.3):
        for c in (.7,1.1):
            for t in (0.,.13,.34):
                C,S=wave(d,h,c,t,14)
                beta=2*c*sqrt(d)/h
                ck(sum(abs(a) for a in C.values())<=cosh(beta*t)+1e-10)
                ck(sum(abs(a) for a in S.values())<=sinh(beta*t)/beta+1e-10)
                close(sum(C.values()),1);close(sum(S.values()),t)
                for n in product((-1,0,1),repeat=d):
                    close(C.get(n,0),C.get(tuple(-x for x in n),0))
                    close(S.get(n,0),S.get(tuple(-x for x in n),0))
                for y in ((0.,)*d,(pi/h,)*d,tuple(.43*(j+1) for j in range(d))):
                    w=4/h**2*sum(sin(h*x/2)**2 for x in y); z=c*sqrt(w)
                    close(fourier(C,h,y),cos(z*t));close(fourier(S,h,y),sin(z*t)/z if z else t)
                if not t:
                    close(C[(0,)*d],1);close(sum(abs(x) for x in S.values()),0)
print(f'V46/47 exact walk counts, positivity witnesses, wave symbol, norms and symmetry: {checks} checks passed.')
