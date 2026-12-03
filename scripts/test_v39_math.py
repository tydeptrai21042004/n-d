"""Independent finite-support diagnostics, not Lean kernel checks.
Gaussian integers and dyadic complex coefficients are represented exactly
for the small magnitudes tested; norm comparisons use floating arithmetic.
"""
from collections import defaultdict
from itertools import product
from random import Random
from math import isclose
rng = Random(39)

def clean(a): return {k:v for k,v in a.items() if v}
def lin(*terms):
    out=defaultdict(complex)
    for c,a in terms:
        for k,v in a.items(): out[k]+=c*v
    return clean(out)
def ref(a,j): return {k[:j]+(-k[j],)+k[j+1:]:v for k,v in a.items()}
def conv(a,b):
    out=defaultdict(complex)
    for x,u in a.items():
        for y,v in b.items(): out[tuple(i+j for i,j in zip(x,y))]+=u*v
    return clean(out)
def mix(a,j): return lin((.5+.5j,a),(.5-.5j,ref(a,j)))
def unmix(a,j): return lin((.5-.5j,a),(.5+.5j,ref(a,j)))
def transport(a,b,js):
    for j in js: a,b=mix(a,j),mix(b,j)
    out=conv(a,b)
    for j in reversed(js): out=unmix(out,j)
    return out
def norm(a): return sum(map(abs,a.values()))
def sample(d):
    return clean({tuple(rng.randint(-2,2) for _ in range(d)):
                  complex(rng.randint(-3,3),rng.randint(-3,3)) for _ in range(5)})
counts=defaultdict(int)
for d in range(1,5):
    js=list(range(d))
    for _ in range(20):
        a,b=sample(d),sample(d)
        for j in js:
            tail=[k for k in js if k!=j]
            out=transport(a,b,[j]+tail)
            A,B,C,D=(transport(a,b,tail),transport(a,ref(b,j),tail),
                     transport(ref(a,j),b,tail),transport(ref(a,j),ref(b,j),tail))
            assert out==lin((.5,A),(.5,B),(.5,C),(-.5,D))
            counts['exact coordinate transport identities']+=1
        assert norm(transport(a,b,js))<=2**d*norm(a)*norm(b)+1e-9
        counts['sampled separable norm bounds']+=1
    a={(1,)*d:1}; b={(2,)*d:1}
    out=transport(a,b,js)
    assert len(out)==4**d and all(abs(v)==.5**d for v in out.values())
    assert norm(out)==2**d
    counts['exact sharp tensor witnesses']+=1
    for _ in range(25):
        a=sample(d)
        # spacing one; the h^{-2} factor is handled by homogeneity in Lean.
        K={(0,)*d:-2*d}
        for j in js:
            for sign in (-1,1): K[tuple(sign if k==j else 0 for k in js)]=1
        out=conv(K,a)
        for p in [1,1.5,2,3,float('inf')]:
            def pn(x):
                return max(map(abs,x.values()),default=0) if p==float('inf') else sum(abs(v)**p for v in x.values())**(1/p)
            assert pn(out)<=4*d*pn(a)+1e-9
            counts['sampled Laplacian lp bounds']+=1
for k,v in counts.items(): print(f'{k}: {v} PASS')
print(f'V39 diagnostics: {sum(counts.values())} PASS (not kernel verification)')
