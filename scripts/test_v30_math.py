#!/usr/bin/env python3
"""Exact rational checks for quotient/section conventions, normalization and
finite character/Hartley span identities. These are not Lean verification."""
from fractions import Fraction as Q
from itertools import product
from math import floor
checks = 0
def check(cond):
    global checks
    assert cond
    checks += 1

def section(t):
    # unique representative in (-1/2, 1/2]
    return t - (-floor(-t + Q(1,2)))
# ceil(t - 1/2) = -floor(1/2-t)
for den in range(1,18):
    for num in range(-2*den,2*den+1):
        t=Q(num,den)
        z=section(t)
        check(-Q(1,2)<z<=Q(1,2))
        check((t-z).denominator==1)
        if -Q(1,2)<t<=Q(1,2): check(z==t)
        for j in (-3,-1,0,1,3): check(section(t+j)==z)
# π is represented by a positive symbol for purely rational cancellation.
# This tests the algebra h^d/(2π)^d * (2π/h)^d = 1 for rational substitutes.
for d,h,pi in product(range(0,8),[Q(1,7),Q(1,2),Q(1),Q(2),Q(7,3)],[Q(22,7),Q(3),Q(4)]):
    c=h/(2*pi)
    check(h**d/(2*pi)**d/c**d==1)
    check(c*(-pi/h)==-Q(1,2))
    check(c*(pi/h)==Q(1,2))
# Exact Gaussian arithmetic using pairs of rationals; 4th roots are sufficient
# to test the inverse reflection span argument in one and two dimensions.
def add(x,y): return x[0]+y[0],x[1]+y[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
a=(Q(1,2),Q(1,2)); b=(Q(1,2),-Q(1,2)); zero=(0,0); one=(1,0)
roots=[one,(0,1),(-1,0),(0,-1)]
for d in (1,2,3):
    inds=list(product(range(4),repeat=d))
    def fk(n,y): return roots[-sum(i*j for i,j in zip(n,y))%4]
    def hk(n,y):
        z=fk(n,y); return (z[0]-z[1],0)
    def sk(n,y):
        p=one
        for i,j in zip(n,y):
            z=roots[-i*j%4]; p=mul(p,(z[0]-z[1],0))
        return p
    for n in inds:
        neg=tuple(-i%4 for i in n)
        for y in inds:
            check(add(mul(b,hk(n,y)),mul(a,hk(neg,y)))==fk(n,y))
            z=zero
            for flips in product((False,True),repeat=d):
                c=one; m=[]
                for i,fl in zip(n,flips):
                    c=mul(c,a if fl else b); m.append((-i)%4 if fl else i)
                z=add(z,mul(c,sk(tuple(m),y)))
            check(z==fk(n,y))
print(f'V30: {checks} exact rational diagnostic checks passed')
