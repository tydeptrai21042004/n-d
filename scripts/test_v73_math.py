#!/usr/bin/env python3
"""Independent numerical checks for V71–V73; not Lean verification."""
import itertools
from collections import defaultdict, Counter
import numpy as np

checks = Counter()
def ck(name, cond):
    assert bool(cond), name
    checks[name] += 1

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def conv(f,g,mixed=False):
    out=defaultdict(complex)
    for m,a in f.items():
        for n,b in g.items():
            terms=((add(m,n),.5),(sub(m,n),-.5j if mixed else .5),
                   (sub(n,m),.5),(neg(add(m,n)),.5j if mixed else -.5))
            for k,c in terms: out[k]+=a*b*c
    return out

def norm(f,p):
    a=np.abs(list(f.values()))
    return np.max(a) if p==np.inf else np.sum(a**p)**(1/p)

for d in (1,2,3):
    pts=list(itertools.product(range(-2,3),repeat=d)) if d<3 else list(itertools.product(range(-1,2),repeat=d))
    z=(0,)*d
    for m,n in itertools.product(pts,repeat=2):
        joint=1 if m==z or n==z or m==neg(n) else 2
        mixed=1 if m==z else np.sqrt(2) if n==z else 1+np.sqrt(2)/2 if m in (n,neg(n)) else 2
        ck('joint collision',np.isclose(norm(conv({m:1},{n:1}),1),joint))
        ck('mixed collision',np.isclose(norm(conv({m:1},{n:1},True),1),mixed))

rng=np.random.default_rng(73)
for d in (1,2,3):
    pts=list(itertools.product(range(-2,3),repeat=d))
    for _ in range(80):
        f={pts[i]:rng.normal()+1j*rng.normal() for i in rng.choice(len(pts),size=min(4,len(pts)),replace=False)}
        g={pts[i]:rng.normal()+1j*rng.normal() for i in rng.choice(len(pts),size=min(5,len(pts)),replace=False)}
        for h in (.25,1,2.5):
            for mixed,p,q,r in ((False,1,2,2),(False,2,1,2),(False,2,2,np.inf),(True,2,1,2),(True,2,2,np.inf)):
                out=conv(f,g,mixed)
                ratio=norm(out,r)/(norm(f,p)*norm(g,q))
                scale=h**(d*(1+(0 if r==np.inf else 1/r)-1/p-1/q))
                ck('strict endpoint',ratio<np.sqrt(2)-1e-12)
                ck('physical scaling',np.isclose(ratio,ratio*scale))
# Fourier coefficient norm of the Neumann inverse example, evaluated by
# trapezoid quadrature on a dense grid, independently of the Lean code.
x=2*np.pi*np.arange(16384)/16384
for t in (-.65,-.4,-.1,0,.1,.4,.65):
    v=1/(1+np.sqrt(2)*t*np.cos(x-np.pi/4))
    coeff=np.fft.fft(v)/len(x)
    ck('inverse norm example',np.isclose(np.abs(coeff).sum(),1/(1-np.sqrt(2)*abs(t)),rtol=1e-10))
    ck('nonvanishing symbol',np.min(np.abs(1+np.sqrt(2)*t*np.cos(x-np.pi/4)))>0)
for name,n in checks.items(): print(f'{name}: {n}/{n}')
print(f'TOTAL: {sum(checks.values())}/{sum(checks.values())}')
