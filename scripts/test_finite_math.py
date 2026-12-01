#!/usr/bin/env python3
"""Independent exact small-integer tests; not a Lean proof or a compiler test."""
from random import Random
from itertools import product
from collections import defaultdict

rng = Random(20261201)

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def locations(x,y): return (add(x,y),sub(x,y),sub(y,x),sub(neg(x),y))
def signed_pair(f,g,c):
    out=defaultdict(complex)
    for x,a in f.items():
        for y,b in g.items():
            for z,w in zip(locations(x,y),c): out[z]+=a*b*w
    return {z:v for z,v in out.items() if v!=0}
def direct(f,g,n,mixed):
    v=lambda x:g.get(x,0)
    return sum(a*(v(sub(n,x))+v(add(n,x)) + (1j*v(sub(neg(n),x))-1j*v(sub(x,n)) if mixed else v(sub(x,n))-v(sub(neg(n),x))))/2 for x,a in f.items())

def push(f,N):
    out=defaultdict(complex)
    for x,v in f.items(): out[(sum(a*N**j for j,a in enumerate(x)),)]+=v
    return {x:v for x,v in out.items() if v!=0}

def sample(d):
    return {tuple(rng.randint(-3,3) for _ in range(d)):complex(rng.randint(-4,4),rng.randint(-4,4)) for _ in range(8)}

checks=0
for d in range(1,5):
    for trial in range(40):
        f,g=sample(d),sample(d)
        U=set(f)|set(g)|{z for x in f for y in g for z in locations(x,y)}
        N=1+2*sum(abs(a) for x in U for a in x)
        assert len({sum(a*N**j for j,a in enumerate(x)) for x in U})==len(U)
        for mixed,c in [(False,(.5,.5,.5,-.5)),(True,(.5,-.5j,.5,.5j))]:
            out=signed_pair(f,g,c)
            assert all(out.get(n,0)==direct(f,g,n,mixed) for n in U)
            assert push(out,N)==signed_pair(push(f,N),push(g,N),c)
            for x in (f,g,out):
                # |z|² is exactly represented for the small dyadic values here.
                assert sorted(v.real**2+v.imag**2 for v in x.values() if v)!=[] or not any(x.values())
                assert sorted(v.real**2+v.imag**2 for v in x.values() if v)==sorted(v.real**2+v.imag**2 for v in push(x,N).values())
            checks+=1
print(f'PASS: {checks} finite convolution cases, injection, direct/atomic equality, output compression and coefficient magnitude preservation.')
