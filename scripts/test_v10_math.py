#!/usr/bin/env python3
"""Independent finite numerical regression; no Lean verification is implied."""
from collections import defaultdict
from itertools import product
from random import Random
from cmath import exp
from math import cos, sin
rng=Random(20261210)
checks=0

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-v for v in x)
def conv(f,g,w):
    out=defaultdict(complex)
    for x,a in f.items():
        for y,b in g.items(): out[add(x,y)]+=w*a*b
    return dict(out)
def F(f,y,h,w): return w*sum(a*exp(-1j*h*sum(xi*yi for xi,yi in zip(x,y))) for x,a in f.items())
def H(f,y,h,w): return w*sum(a*(cos(t)+sin(t)) for x,a in f.items() for t in [h*sum(xi*yi for xi,yi in zip(x,y))])
def close(a,b): assert abs(a-b)<1e-8*max(1,abs(a),abs(b)), (a,b)
for d in (1,2,3):
    grid=list(product(range(-2,3),repeat=d))
    for _ in range(30):
        f={x:complex(rng.randint(-2,2),rng.randint(-2,2)) for x in rng.sample(grid,5)}
        g={x:complex(rng.randint(-2,2),rng.randint(-2,2)) for x in rng.sample(grid,5)}
        for h in (.25,1,2):
            w=h**d; y=tuple(rng.uniform(-2,2) for _ in range(d)); ym=neg(y)
            c=conv(f,g,w); cr=conv(g,f,w)
            close(F(c,y,h,w),F(f,y,h,w)*F(g,y,h,w)); checks+=1
            for z in c.keys()|cr.keys(): close(c.get(z,0),cr.get(z,0))
            checks+=1
            delta={(0,)*d:1/w}; df=conv(delta,f,w)
            for z in df.keys()|f.keys(): close(df.get(z,0),f.get(z,0))
            checks+=1
            a,ar,b,br=H(f,y,h,w),H(f,ym,h,w),H(g,y,h,w),H(g,ym,h,w)
            close(H(c,y,h,w),(a*b+a*br+ar*b-ar*br)/2); checks+=1
            k={x:(f.get(x,0)+f.get(neg(x),0))/2 for x in f.keys()|{neg(x) for x in f}}
            close(H(conv(k,g,w),y,h,w),F(k,y,h,w)*H(g,y,h,w)); checks+=1
    for h in (.125,.25,.5,1,2,4):
        w=h**d; f={(1,)*d:1/w}; z=(2,)*d
        for mixed in (False, True):
            g={(1,)*d:1,(-1,)*d:1j if mixed else 1,(3,)*d:1,(-3,)*d:-1j if mixed else -1}
            m=(1,)*d
            a=g[add(z,neg(m))]; b=g[add(m,neg(z))]; c=g[add(z,m)]; e=g[neg(add(z,m))]
            val=w*f[m]*(a+c+1j*e-1j*b if mixed else a+b+c-e)/2
            close(val,2); close(w*sum(map(abs,f.values()))*max(map(abs,g.values())),1)
            checks+=1
print(f'V10 regression checks: {checks} passed (factorization, commutativity, identity, Bracewell, even kernels, sharp endpoints)')
