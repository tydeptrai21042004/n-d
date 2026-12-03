#!/usr/bin/env python3
"""Sample finite Fourier multiplier/Bracewell tests and exact weighted algebra tests.
These are regression diagnostics, not verification of infinite-domain theorems."""
from fractions import Fraction as Q
from itertools import product
import cmath, math, random
rng=random.Random(34)
checks=0

def check(x,y):
    global checks
    assert abs(x-y)<1e-9*(1+abs(x)+abs(y)), (x,y)
    checks+=1

def conv(f,g,h):
    out={}
    for a,x in f.items():
        for b,y in g.items():
            k=tuple(i+j for i,j in zip(a,b))
            out[k]=out.get(k,0)+h*x*y
    return out

def F(f,y,w,spacing):
    return w*sum(x*cmath.exp(-1j*spacing*sum(a*b for a,b in zip(n,y))) for n,x in f.items())
def H(f,y,w,spacing):
    return w*sum(x*(math.cos(spacing*sum(a*b for a,b in zip(n,y)))+math.sin(spacing*sum(a*b for a,b in zip(n,y)))) for n,x in f.items())
for d in (1,2,3):
    for h in (Q(1,2),Q(1),Q(3,2),Q(2)):
        w=h**d
        for rep in range(24):
            f={tuple(rng.randrange(-2,3) for _ in range(d)): Q(rng.randrange(-5,6),3) for _ in range(6)}
            g={tuple(rng.randrange(-2,3) for _ in range(d)): Q(rng.randrange(-5,6),4) for _ in range(5)}
            c=conv(f,g,w)
            assert c==conv(g,f,w); checks+=1
            J=lambda z:{k:w*v for k,v in z.items()}
            assert J(c)==conv(J(f),J(g),Q(1));checks+=1
            assert sum(abs(v) for v in J(c).values())<=sum(abs(v) for v in J(f).values())*sum(abs(v) for v in J(g).values());checks+=1
            assert conv(f,{(0,)*d:1/w},w)==f;checks+=1
            # Add imaginary parts for mixed-domain multiplier/Bracewell samples.
            f={k:complex(v,rng.randrange(-4,5)/7) for k,v in f.items()}
            g={k:complex(v,rng.randrange(-4,5)/9) for k,v in g.items()}
            c=conv(f,g,float(w))
            for _ in range(12):
                y=[rng.uniform(-math.pi,math.pi)/float(h) for _ in range(d)]; yn=[-v for v in y]
                a,b=H(f,y,float(w),float(h)),H(f,yn,float(w),float(h))
                c1,d1=H(g,y,float(w),float(h)),H(g,yn,float(w),float(h))
                check(F(c,y,float(w),float(h)),F(f,y,float(w),float(h))*F(g,y,float(w),float(h)))
                check(H(c,y,float(w),float(h)),(a*c1+a*d1+b*c1-b*d1)/2)
                check(a,(1+1j)/2*F(f,y,float(w),float(h))+(1-1j)/2*F(f,yn,float(w),float(h)))
print(f'V34 diagnostics: {checks} passed (exact rational algebra and sampled complex Fourier/Bracewell identities)')
