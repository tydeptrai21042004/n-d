#!/usr/bin/env python3
"""Supplementary numerical diagnostics, not a proof or Lean verification."""
import itertools
import math
import random

rng = random.Random(42)
counts = dict(inverse_ratios=0, endpoint_norms=0, heat_bounds=0, heat_semigroup=0)
def norm(v, p, probability=False):
    if math.isinf(p):
        return max(map(abs,v))
    return (sum(abs(x)**p for x in v)/(len(v) if probability else 1))**(1/p)
def cas(t):
    return math.cos(t)+math.sin(t)
def close(a,b):
    assert math.isclose(a,b,rel_tol=1e-10,abs_tol=1e-10), (a,b)
for m,d in [(2,1),(3,2),(5,1),(8,1),(8,2),(8,3),(16,1),(16,2)]:
    grid=list(itertools.product(range(m),repeat=d)); L=len(grid)
    for sep in [False,True]:
        A=[[math.prod(cas(2*math.pi*x*y/m) for x,y in zip(n,k)) if sep else cas(2*math.pi*sum(x*y for x,y in zip(n,k))/m) for k in grid] for n in grid]
        for _ in range(3):
            f=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in grid]
            F=[sum(f[n]*A[n][k] for n in range(L)) for k in range(L)]
            I=[sum(f[k]*A[n][k] for k in range(L))/L for n in range(L)]
            for p in [1,1.1,1.25,4/3,1.5,1.75,2]:
                q=math.inf if p==1 else p/(p-1)
                close(norm(F,q,True)/norm(f,p),norm(I,q)/norm(f,p,True)); counts['inverse_ratios']+=1
            close(norm(F,2,True),norm(f,2)); close(norm(I,2),norm(f,2,True)); counts['endpoint_norms']+=2
        if m%8==0:
            M=(math.sqrt(2)**d if sep else math.sqrt(2))
            # same point masses used in the proof candidate
            n=tuple([m//8]*d if sep else [m//8]+[0]*(d-1)); k=tuple([1]*d)
            row=A[grid.index(n)]
            close(abs(row[grid.index(k)]),M); close(max(abs(a) for a in row),M)
            assert max(max(map(abs,r)) for r in A)<=M+1e-10
            counts['endpoint_norms']+=3
for d,h in itertools.product([1,2,3,4],[0.2,0.7,1.,2.]):
    for _ in range(20):
        y=[tuple(rng.uniform(-math.pi/h,math.pi/h) for _ in range(d)) for _ in range(25)]
        t,s=rng.uniform(0,2),rng.uniform(0,2)
        g=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in y]
        w=[4/h**2*sum(math.sin(h*z/2)**2 for z in u) for u in y]
        G=[math.exp(-t*a)*b for a,b in zip(w,g)]
        lo=math.exp(-4*d*t/h**2)*norm(g,2)
        assert lo<=norm(G,2)+1e-10<=norm(g,2)+2e-10
        counts['heat_bounds']+=2
        for a,b in zip(w,g):
            close(math.exp(-(s+t)*a)*b.real,math.exp(-s*a)*math.exp(-t*a)*b.real)
            close(math.exp(-(s+t)*a)*b.imag,math.exp(-s*a)*math.exp(-t*a)*b.imag)
            counts['heat_semigroup']+=2
for key,value in counts.items(): print(f'{key}: {value} PASS')
print('Total:',sum(counts.values()),'PASS (floating-point diagnostics only)')
