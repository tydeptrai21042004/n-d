#!/usr/bin/env python3
"""Independent exact checks for finite lookup, axis embeddings and ratio data.
These do not check Lean code or its elaboration."""
from random import Random
from collections import defaultdict
from itertools import product
rng=Random(42)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def sub(x,y):return add(x,neg(y))
def loc(x,y):return add(x,y),sub(x,y),sub(y,x),sub(neg(x),y)
def pre(x,z):return sub(z,x),sub(x,z),add(z,x),sub(neg(z),x)
def support_out(f,g):return {z for x in f for y in g for z in loc(x,y)}
def signed(f,g,c):
    out=defaultdict(complex)
    for x,a in f.items():
        for y,b in g.items():
            for z,v in zip(loc(x,y),c):out[z]+=a*b*v
    return dict(out)
def magnitudes(f):return sorted(a.real*a.real+a.imag*a.imag for a in f.values() if a)
def encode(x,N):return (sum(v*N**j for j,v in enumerate(x)),)
def push(f,e):return {e(x):v for x,v in f.items()}
def sample(d):return {tuple(rng.randint(-3,3) for _ in range(d)):complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(5)}
count=0
for d in range(1,5):
    for _ in range(30):
        f,g=sample(d),sample(d)
        U=support_out(f,g)
        N=1+2*sum(abs(v) for x in set(f)|set(g)|U for v in x)
        e=lambda x:encode(x,N)
        assert {e(z) for z in U}==support_out(push(f,e),push(g,e))
        for c in [(0.5,0.5,0.5,-0.5),(0.5,-0.5j,0.5,0.5j),(2+1j,-3,1j,1)]:
            out=signed(f,g,c)
            for z in U|{(99,)*d}:
                expected=sum(a*sum(g.get(y,0)*v for y,v in zip(pre(x,z),c)) for x,a in f.items())
                assert out.get(z,0)==expected
            out2=signed(push(f,e),push(g,e),c)
            assert push(out,e)==out2
            assert magnitudes(out)==magnitudes(out2)
            assert magnitudes(f)==magnitudes(push(f,e)) and magnitudes(g)==magnitudes(push(g,e))
            a,b=sample(1),sample(1)
            axis=lambda x:x+(0,)*(d-1)
            assert push(signed(a,b,c),axis)==signed(push(a,axis),push(b,axis),c)
            count+=1
print(f'PASS: {count} finite signed-product cases (lookup, exact compression, magnitude preservation, axis embedding).')
