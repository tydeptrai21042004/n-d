#!/usr/bin/env python3
"""Exact rational diagnostics for physical synthesis and truncation.
Formal series coefficients are Gaussian rationals, so integration extracts
frequency zero exactly. These are independent mathematical diagnostics, not Lean proofs.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

Z = (Q(0), Q(0)); ONE = (Q(1), Q(0))
a = (Q(1,2), Q(1,2)); b = (Q(1,2), Q(-1,2))
def add(x,y): return (x[0]+y[0], x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def conj(x): return (x[0], -x[1])
def scale(q,x): return (q*x[0], q*x[1])
def sq(x): return sum(t*t for t in x)
def put(p,n,x): p[n]=add(p.get(n,Z),x)
def kernel(k,n):
    if k=='fourier': return {n:ONE}
    p={}
    if k=='joint':
        put(p,n,a); put(p,tuple(-j for j in n),b)
    else:
        for signs in product([1,-1],repeat=len(n)):
            coef=ONE
            for sign in signs: coef=mul(coef,a if sign==1 else b)
            put(p,tuple(sign*j for sign,j in zip(signs,n)),coef)
    return p

def gram(p,q):
    out=Z
    for n,x in p.items(): out=add(out,mul(conj(x),q.get(n,Z)))
    return out

def synth(k,f,w):
    p={}
    for n,x in f.items():
        for m,c in kernel(k,n).items(): put(p,m,scale(w,mul(x,c)))
    return p

def physical_inner(p,q,w): return scale(1/w,gram(p,q))

rng=Random(29); checks=0
for d in (1,2,3):
    nodes=list(product(range(-1,2),repeat=d))
    for hroot in (Q(1,2),Q(1),Q(3,2),Q(2)):
        h=hroot*hroot; s=hroot**d; w=h**d
        assert s*s==w; checks+=1
        for k in ('fourier','joint','separable'):
            for i,n in enumerate(nodes):
                pn={j:scale(s,c) for j,c in kernel(k,n).items()}
                for m in nodes:
                    pm={j:scale(s,c) for j,c in kernel(k,m).items()}
                    assert physical_inner(pn,pm,w)==(ONE if m==n else Z); checks+=1
            for _ in range(12):
                f={n:(Q(rng.randint(-3,3),5),Q(rng.randint(-3,3),7)) for n in rng.sample(nodes,min(8,len(nodes)))}
                g={n:(Q(rng.randint(-3,3),7),Q(rng.randint(-3,3),5)) for n in rng.sample(nodes,min(7,len(nodes)))}
                P=synth(k,f,w); G=synth(k,g,w)
                energy=w*sum(sq(c) for c in f.values())
                assert physical_inner(P,P,w)==(energy,Q(0)); checks+=1
                wanted=Z
                for n,c in f.items(): wanted=add(wanted,scale(w,mul(conj(c),g.get(n,Z))))
                assert physical_inner(P,G,w)==wanted; checks+=1
                for n in nodes:
                    assert physical_inner(kernel(k,n),P,w)==f.get(n,Z); checks+=1
                # truncation error is exactly the missing weighted coefficient energy
                keys=list(f)
                for j in range(len(keys)+1):
                    T=synth(k,{n:f[n] for n in keys[:j]},w)
                    err={m:add(P.get(m,Z),scale(-1,T.get(m,Z))) for m in P.keys()|T.keys()}
                    assert physical_inner(err,err,w)==(w*sum(sq(f[n]) for n in keys[j:]),Q(0)); checks+=1
print(f'V29 physical Hilbert synthesis: {checks} exact rational checks passed')
