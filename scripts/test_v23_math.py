#!/usr/bin/env python3
"""Independent finite diagnostics of V23's product-norm proof route.
These are sampled numerical checks, not proofs of continuum statements.
"""
import itertools
import math
import random

rng = random.Random(231)
count = 0

def close(x, y):
    assert abs(x-y) <= 2e-10 * max(1,abs(x),abs(y)), (x,y)

def norm(xs,p):
    if p == math.inf:
        return max(map(abs,xs))
    return (sum(abs(x)**p for x in xs)/len(xs))**(1/p)

def cas(t):
    return math.cos(t)+math.sin(t)

# Product-grid moment splitting and finite mixed norm (Minkowski).
for n,m in [(2,3),(3,7),(5,9),(7,11)]:
    for p in (1.1,1.25,4/3,1.5,1.8,2.0):
        q=p/(p-1)
        for _ in range(24):
            A=[[complex(rng.uniform(-2,2),rng.uniform(-2,2)) for j in range(m)] for i in range(n)]
            close(norm(list(itertools.chain.from_iterable(A)),q),norm([norm(row,q) for row in A],q)); count+=1
            G=[sum(abs(A[i][j])**p for j in range(m)) for i in range(n)]
            lhs=norm(G,q/p)
            rhs=sum(norm([A[i][j] for i in range(n)],q)**p for j in range(m))
            assert lhs <= rhs+2e-10*max(1,rhs), (lhs,rhs); count+=1
# Nonrectangular supports; direct kernel evaluation vs coordinate slicing.
for d in (2,3,4):
    for _ in range(16):
        f={tuple(rng.randint(-2,2) for _ in range(d)): complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(8)}
        slices={}
        for n,v in f.items(): slices.setdefault(n[0],{})[n[1:]]=v
        y=[rng.uniform(-math.pi,math.pi) for _ in range(d)]
        direct=sum(v*math.prod(cas(a*b) for a,b in zip(n,y)) for n,v in f.items())
        sliced=sum(cas(k*y[0])*sum(v*math.prod(cas(a*b) for a,b in zip(n,y[1:])) for n,v in g.items()) for k,g in slices.items())
        close(direct,sliced); count+=1
        for p in (1.0,1.25,4/3,1.5,2.0):
            close(sum(abs(v)**p for v in f.values()),sum(sum(abs(v)**p for v in g.values()) for g in slices.values())); count+=1
# Repeated tensor witness: product factorization and finite/infinity norm ratios.
for d in (1,2,3):
    for _ in range(12):
        f={k:complex(rng.randint(-2,2),rng.randint(-2,2)) for k in (-2,0,1)}
        if not any(f.values()): f[0]=1
        grid=[2*math.pi*j/8 for j in range(8)]
        H=[sum(v*cas(k*t) for k,v in f.items()) for t in grid]
        tensor=[math.prod(f[k] for k in n) for n in itertools.product(f,repeat=d)]
        values=[math.prod(H[j] for j in idx) for idx in itertools.product(range(len(H)),repeat=d)]
        for p in (1.0,1.25,4/3,1.5,2.0):
            q=math.inf if p==1 else p/(p-1)
            dn=sum(abs(x)**p for x in tensor)**(1/p)
            sn=sum(abs(x)**p for x in f.values())**(1/p)
            close(dn,sn**d); count+=1
            close(norm(values,q),norm(H,q)**d); count+=1
            close(norm(values,q)/dn,(norm(H,q)/sn)**d); count+=1
print(f'V23: {count} sampled product-measure, mixed-norm and tensor diagnostics passed')
