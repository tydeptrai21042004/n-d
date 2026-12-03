#!/usr/bin/env python3
"""Independent numerical regression for the positive heat series, not Lean validation."""
from collections import defaultdict
from itertools import product
from math import exp, factorial, sin, cos, pi, isclose
import cmath

checks = 0

def check(a,b,tol=2e-11):
    global checks
    assert abs(a-b) <= tol*max(1,abs(a),abs(b)), (a,b)
    checks += 1

def shift(n,j,s):
    a=list(n); a[j]+=s; return tuple(a)

def poisson_heat(d,h,t,N=25):
    # Store probability masses h^d K(n), rather than physical values K(n).
    z=(0,)*d; cur={z:1.0}; out=defaultdict(float)
    fac=exp(-2*d*t/h**2)
    # Use normalized jumps and Poisson weights for independent stable evaluation.
    lam=2*d*t/h**2
    for k in range(N+1):
        w=fac*lam**k/factorial(k)
        for n,v in cur.items(): out[n]+=w*v
        if k==N or not lam: break
        nxt=defaultdict(float)
        for n,v in cur.items():
            for j in range(d):
                for s in (-1,1): nxt[shift(n,j,s)]+=v/(2*d)
        cur=nxt
    return out

def symbol(d,h,t,y):
    return exp(-t*4/h**2*sum(sin(h*x/2)**2 for x in y))

def fourier(p,h,y):
    return sum(v*cmath.exp(-1j*h*sum(a*b for a,b in zip(n,y))) for n,v in p.items())

def bessel(k,s):
    k=abs(k)
    return sum((s/2)**(2*m+k)/(factorial(m)*factorial(m+k)) for m in range(35))

for d in (1,2,3):
    for h in (0.8,1.3):
        for t in (0.,0.04,0.16):
            p=poisson_heat(d,h,t)
            check(sum(p.values()),1)
            assert min(p.values())>=0
            for n in list(p)[:20]: check(p[n],p.get(tuple(-x for x in n),0))
            for y in (tuple(0. for _ in range(d)),tuple(0.7*(j+1) for j in range(d)),tuple(pi/h for _ in range(d))):
                check(fourier(p,h,y),symbol(d,h,t,y))
            if t:
                s=2*t/h**2
                for n in product((-1,0,1),repeat=d):
                    expected=1.
                    for x in n: expected*=exp(-s)*bessel(x,s)
                    check(p.get(n,0),expected)
        # Semigroup in frequency space (no finite-periodic wrapping).
        p=poisson_heat(d,h,.07); q=poisson_heat(d,h,.09); r=poisson_heat(d,h,.16)
        for y in (tuple(.23 for _ in range(d)),tuple(.63*(j+1) for j in range(d))):
            check(fourier(p,h,y)*fourier(q,h,y),fourier(r,h,y))
# Test actual finite-cut convolution contractions and mass against arbitrary input.
for h in (.8,1.3):
    k=poisson_heat(1,h,.16)
    f={(-2,):2+1j,(0,):-1j,(3,):.7}
    u=defaultdict(complex)
    for (n,),a in k.items():
        for (m,),b in f.items(): u[n+m,]+=a*b
    check(sum(u.values()),sum(f.values()))
    for p in (1,1.5,2,4,float('inf')):
        norm=lambda x: max(map(abs,x.values())) if p==float('inf') else (h*sum(abs(v)**p for v in x.values()))**(1/p)
        assert norm(u)<=norm(f)+2e-11
        checks+=1
print(f'V45 positive heat-series diagnostics: {checks} checks passed; not kernel verification.')
