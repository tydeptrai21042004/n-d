#!/usr/bin/env python3
"""Independent numerical regression, not a kernel proof."""
from collections import defaultdict
from itertools import product
from math import inf, isclose
from random import Random

rng = Random(20261201)
count = 0
max_ratio = [0., 0., 0.]

def neg(x): return tuple(-v for v in x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def refl(f): return {neg(x):v for x,v in f.items()}
def conv(f,g):
    out = defaultdict(complex)
    for x,a in f.items():
        for y,b in g.items(): out[add(x,y)] += a*b
    return out

def lp(f,p,w):
    if p == inf: return max(map(abs,f.values()), default=0.)
    return (w*sum(abs(v)**p for v in f.values()))**(1/p)

def check(f,g,d,h,p,q):
    global count
    recip = (0 if p==inf else 1/p)+(0 if q==inf else 1/q)-1
    r = inf if abs(recip)<1e-12 else 1/recip
    w = h**d
    A,B,C,D = conv(f,g),conv(f,refl(g)),conv(refl(f),g),conv(refl(f),refl(g))
    keys = A.keys()|B.keys()|C.keys()|D.keys()
    F={z:w*A[z] for z in keys}
    H={z:w*(A[z]+B[z]+C[z]-D[z])/2 for z in keys}
    HF={z:w*(A[z]+C[z]+1j*D[z]-1j*B[z])/2 for z in keys}
    for z in keys:
        a=b=0j
        for x,v in f.items():
            t1=g.get(add(z,neg(x)),0); t2=g.get(add(x,neg(z)),0)
            t3=g.get(add(z,x),0); t4=g.get(neg(add(z,x)),0)
            a+=v*(t1+t2+t3-t4); b+=v*(t1+t3+1j*t4-1j*t2)
        assert abs(H[z]-w*a/2)<1e-9
        assert abs(HF[z]-w*b/2)<1e-9
    denom = lp(f,p,w)*lp(g,q,w)
    for j,(out,bound) in enumerate(zip((F,H,HF),(1,2,2))):
        val=lp(out,r,w)
        assert val <= bound*denom+1e-9*max(1,denom)
        if denom: max_ratio[j]=max(max_ratio[j],val/denom)
    count += 1

for d in (1,2,3):
    grid=list(product(range(-2,3),repeat=d))
    for i in range(24):
        f={x:complex(rng.randrange(-3,4),rng.randrange(-3,4)) for x in rng.sample(grid, min(5,len(grid)))}
        g={x:complex(rng.randrange(-3,4),rng.randrange(-3,4)) for x in rng.sample(grid, min(5,len(grid)))}
        if i==0: f={}
        if i==1: g={}
        for h in (.25,1.,2.):
            for p,q in ((1,1),(1,3),(3,1),(4/3,4/3),(1.5,2),(2,2),(3,1.5),(1,inf),(inf,1)):
                check(f,g,d,h,p,q)
print(f'V9 weighted Fourier/Hartley checks: {count} passed; observed max ratios {max_ratio}')
