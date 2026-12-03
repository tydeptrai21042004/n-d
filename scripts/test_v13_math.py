#!/usr/bin/env python3
"""Exact small-instance regression for V13: not a proof or a Lean build."""
from fractions import Fraction as Q
from itertools import product
from random import Random

# Gaussian rationals, avoiding floating-point roundoff.
class Z:
    def __init__(self, r=0, i=0): self.r, self.i = Q(r), Q(i)
    def __add__(self, z):
        z = z if isinstance(z, Z) else Z(z)
        return Z(self.r+z.r, self.i+z.i)
    __radd__ = __add__
    def __neg__(self): return Z(-self.r,-self.i)
    def __sub__(self,z): return self+-z
    def __mul__(self,z):
        z = z if isinstance(z,Z) else Z(z)
        return Z(self.r*z.r-self.i*z.i,self.r*z.i+self.i*z.r)
    __rmul__ = __mul__
    def __eq__(self,z):
        z = z if isinstance(z,Z) else Z(z)
        return (self.r,self.i)==(z.r,z.i)
    def __repr__(self): return f'({self.r},{self.i})'

A,B,I,H=Z(Q(1,2),Q(1,2)), Z(Q(1,2),-Q(1,2)),Z(0,1),Z(Q(1,2))
rng=Random(20261202)
checks=0

def neg(x):return tuple(-v for v in x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return add(x,neg(y))
def at(f,x):return f.get(x,Z())
def mix(f,a,b):return {x:a*at(f,x)+b*at(f,neg(x)) for x in set(f)|{neg(x) for x in f}}
def cf(f,g):
    out={}
    for x,u in f.items():
        for y,v in g.items():
            z=add(x,y);out[z]=at(out,z)+u*v
    return out

def direct(f,g,z,mode):
    if mode=='H':return H*sum((u*(at(g,sub(z,x))+at(g,sub(x,z))+at(g,add(z,x))-at(g,neg(add(z,x)))) for x,u in f.items()),Z())
    return H*sum((u*(at(g,sub(z,x))+at(g,add(z,x))+I*at(g,neg(add(z,x)))-I*at(g,sub(x,z))) for x,u in f.items()),Z())

for d in (1,2,3):
    for _ in range(12):
        f={tuple(rng.randint(-2,2) for j in range(d)):Z(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(5)}
        g={tuple(rng.randint(-2,2) for j in range(d)):Z(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(5)}
        th=mix(cf(mix(f,A,B),mix(g,A,B)),B,A)
        tm=mix(cf(f,mix(g,A,B)),B,A)
        locations=set(th)|set(tm)|{tuple(rng.randint(-4,4) for j in range(d)) for _ in range(4)}
        for z in locations:
            assert direct(f,g,z,'H')==at(th,z)
            assert direct(f,g,z,'HF')==at(tm,z)
            checks+=2
        for N in (5,9,13):
            enc=lambda x:sum(v*N**j for j,v in enumerate(x))
            push={enc(x):v for x,v in f.items()}
            assert len(push)==len(f)
            assert sum((v.r*v.r+v.i*v.i for v in f.values()),Q(0))==sum((v.r*v.r+v.i*v.i for v in push.values()),Q(0))
            checks+=2
print(f'V13 exact Gaussian-rational / encoding checks passed: {checks}')
