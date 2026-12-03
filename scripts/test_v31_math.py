#!/usr/bin/env python3
"""Deterministic checks for finite cuts, inverse kernels and unitary reflection.
These are mathematical diagnostics only; no Lean result is certified here."""
from fractions import Fraction as Q
from itertools import product
from math import isclose
import cmath
checks=0
def check(v):
    global checks
    assert v
    checks+=1
# exact Gaussian arithmetic for the kernel-conjugation and inverse identities
zero=(Q(0),Q(0)); one=(Q(1),Q(0)); a=(Q(1,2),Q(1,2)); b=(Q(1,2),-Q(1,2))
def add(x,y): return x[0]+y[0],x[1]+y[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def cj(x): return x[0],-x[1]
def sm(x,c): return mul(x,(Q(c),Q(0)))
def total(xs):
    s=zero
    for x in xs: s=add(s,x)
    return s
roots=[one,(Q(0),Q(1)),(-Q(1),Q(0)),(Q(0),-Q(1))]
for d in (1,2,3):
    sites=list(product(range(4),repeat=d))
    def neg(n): return tuple(-x%4 for x in n)
    def flip(n,j): return tuple(-x%4 if i==j else x for i,x in enumerate(n))
    for trial in range(5):
        g={n:(Q((sum((j+1)*x for j,x in enumerate(n))+trial)%7-3,5),Q((sum(n)*3+trial)%5-2,7)) for n in sites}
        def fker(n,y): return roots[-sum(i*j for i,j in zip(n,y))%4]
        def hker(n,y):
            z=fker(n,y); return (z[0]-z[1],Q(0))
        def sker(n,y):
            z=one
            for x,t in zip(n,y):
                v=roots[-x*t%4]; z=mul(z,(v[0]-v[1],Q(0)))
            return z
        def inv(K,n): return sm(total(mul(g[y],cj(K(n,y))) for y in sites),Q(1,len(sites)))
        F={n:inv(fker,n) for n in sites}
        H={n:inv(hker,n) for n in sites}
        S={n:inv(sker,n) for n in sites}
        V=F
        for j in reversed(range(d)):
            V={n:add(mul(b,V[n]),mul(a,V[flip(n,j)])) for n in sites}
        for n in sites:
            check(H[n]==add(mul(b,F[n]),mul(a,F[neg(n)])))
            check(S[n]==V[n])
            check(F[n]==add(mul(a,H[n]),mul(b,H[neg(n)])))
        def energy(v): return sum(x*x+y*y for x,y in v.values())
        check(energy(F)==energy(H)==energy(S))
# sampled HY bounds and point-mass normalization at physical h; finite data only.
for d,h,p in product((1,2,3),(0.125,0.5,1.,3.),(1.,1.125,4/3,1.5,1.75,2.)):
    q=float('inf') if p==1 else p/(p-1)
    for c in (0,1,2-3j,-0.25j):
        lp=h**(d/p)*abs(c)
        fq=h**d*abs(c)*(1 if p==1 else h**(-d/q))
        check(isclose(lp,fq,rel_tol=1e-12,abs_tol=1e-12))
for p in (1.,1.25,4/3,1.5,1.75,2.):
    q=float('inf') if p==1 else p/(p-1)
    for trial in range(8):
        f=[complex((k+trial)%5-2,(k*trial)%3-1)/7 for k in range(9)]
        full=sum(abs(x)**p for x in f)**(1/p)
        for s in range(10):
            sub=f[:s]
            B=sum(abs(x)**p for x in sub)**(1/p)
            check(B<=full+1e-12)
            vals=[abs(sum(x*cmath.exp(-2j*cmath.pi*k*t/128) for k,x in enumerate(sub))) for t in range(128)]
            fq=max(vals) if p==1 else (sum(x**q for x in vals)/128)**(1/q)
            check(fq<=B+1e-10)
print(f'V31: {checks} exact and sampled mathematical diagnostics passed')
