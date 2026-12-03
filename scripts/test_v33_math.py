#!/usr/bin/env python3
"""Finite exact/sampled diagnostics for sign conversion and Bracewell.
Not Lean elaboration or an infinite-dimensional proof."""
from itertools import product
from math import pi, cos, sin, prod
import cmath
import random
from collections import defaultdict
rng=random.Random(33)
checks=0

def eq(a,b,tol=2e-10):
    global checks
    assert abs(a-b)<=tol*(1+abs(a)+abs(b)), (a,b)
    checks+=1

def cas(t): return cos(t)+sin(t)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def refl(f): return {tuple(-x for x in n):v for n,v in f.items()}
def H(f,y,h): return h**len(y)*sum(v*cas(h*dot(n,y)) for n,v in f.items())
def S(f,y,h): return h**len(y)*sum(v*prod(cas(h*x*t) for x,t in zip(n,y)) for n,v in f.items())
def F(f,y,h): return h**len(y)*sum(v*cmath.exp(-1j*h*dot(n,y)) for n,v in f.items())
def conv(f,g,h):
    out=defaultdict(complex)
    for n,u in f.items():
        for m,v in g.items(): out[tuple(a+b for a,b in zip(n,m))]+=h**len(n)*u*v
    return dict(out)
def odd(f):
    r=refl(f)
    return {n:(f.get(n,0)-r.get(n,0))/2 for n in f.keys()|r.keys()}
for d in range(1,7):
    signs=list(product((-1,1),repeat=d))
    for _ in range(36):
        theta=[rng.uniform(-pi,pi) for j in range(d)]
        y=[rng.uniform(-pi,pi) for j in range(d)]
        h=rng.choice([0.25,0.5,1.,1.5,2.])
        f={tuple(rng.randint(-2,2) for j in range(d)):complex(rng.randint(-4,4),rng.randint(-4,4)) for k in range(5)}
        g={tuple(rng.randint(-2,2) for j in range(d)):complex(rng.randint(-4,4),rng.randint(-4,4)) for k in range(5)}
        realf={n:v.real for n,v in f.items()}
        gamma=lambda e:prod((1-1j*s)/2 for s in e)
        for e in signs: eq(gamma(e),2**(-d/2)*cmath.exp(-1j*pi*sum(e)/4))
        eq(prod(map(cas,theta)),sum(gamma(e)*cmath.exp(1j*dot(e,theta)) for e in signs))
        eq(prod(map(cas,theta)),2**(1-d/2)*sum(cos(dot(e,theta)-pi*sum(e)/4) for e in signs if e[0]==1))
        eq(S(f,y,h),sum(gamma(e)*F(f,[-s*t for s,t in zip(e,y)],h) for e in signs))
        eq(S(realf,y,h),2*sum((gamma(e).conjugate()*F(realf,[s*t for s,t in zip(e,y)],h)).real for e in signs if e[0]==1))
        A,A0,B,B0=H(f,y,h),H(f,[-t for t in y],h),H(g,y,h),H(g,[-t for t in y],h)
        C=H(conv(f,g,h),y,h)
        eq(C,(A*B+A*B0+A0*B-A0*B0)/2)
        eq(C-A*B,-2*H(odd(f),y,h)*H(odd(g),y,h))
        eq(H(odd(f),y,h),(A-A0)/2)
        eq(H(odd(g),y,h),(B-B0)/2)
        # Unique maximal encoded coefficient; exact integer complex arithmetic.
        f={n:v for n,v in f.items() if v};g={n:v for n,v in g.items() if v}
        if f and g:
            base=11; enc=lambda n:sum(k*base**j for j,k in enumerate(n))
            x=max(f,key=enc);z=max(g,key=enc);target=tuple(a+b for a,b in zip(x,z))
            assert [(m,n) for m in f for n in g if tuple(a+b for a,b in zip(m,n))==target]==[(x,z)]
            checks+=1
            assert conv(f,g,1)[target]==f[x]*g[z]!=0
            checks+=1
    for h in (0.25,1,2,3):
        m=(1,)+(0,)*(d-1);y=(pi/(2*h),)+(0,)*(d-1)
        delta={m:h**(-d)}
        eq(H(conv(delta,delta,h),y,h),-1)
        eq(H(delta,y,h)**2,1)
        if d>=2:
            m=(1,1)+(0,)*(d-2);y=(pi/(2*h),pi/(2*h))+(0,)*(d-2)
            eq(H({m:h**(-d)},y,h),-1);eq(S({m:h**(-d)},y,h),1)
print(f'V33: {checks} exact and sampled mathematical diagnostics passed')
