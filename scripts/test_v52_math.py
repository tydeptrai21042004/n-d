#!/usr/bin/env python3
"""Independent numerical regression for the V51-V52 mathematical identities.
This tests finite inputs and periodic multiplier analogues, not the Lean kernel.
"""
import math
import numpy as np
from collections import defaultdict

rng = np.random.default_rng(5243)
checks = 0

def check(a,b=None, *, tol=2e-10):
    global checks
    if b is None:
        assert bool(a), a
    else:
        np.testing.assert_allclose(a,b,rtol=tol,atol=tol)
    checks += 1

def Hconv(f,g):
    u = defaultdict(complex)
    for x,fx in f.items():
        for y,gy in g.items():
            for n,c in [(x+y,.5),(x-y,.5),(y-x,.5),(-x-y,-.5)]:
                u[n] += c*fx*gy
    return u

def pn(f,p):
    v = np.abs(list(f.values()))
    return float(np.max(v)) if p == np.inf else float(np.sum(v**p)**(1/p))

def profile(f,P,A,B,z):
    return {n: x/abs(x)*np.exp(P*(A*(1-z)+B*z)*np.log(abs(x))) if x else 0j for n,x in f.items()}

# Sample all points in the reciprocal-exponent triangle, including its edges.
for j in range(1,31):
    r=1+j/31
    theta=2*(1-1/r)
    for k in range(7):
        A=.5+.5*k/6; B=1.5-A
        P=1/(1-theta+theta*A); Q=1/(1-theta+theta*B); S=r/(r-1)
        check(1/P+1/Q,1+1/r)
        check(2**(1-theta)*np.sqrt(2)**theta,2**(1/r))
        check(1 <= P <= r+1e-12 and 1 <= Q <= r+1e-12)
        f={int(n):x for n,x in zip(range(-3,4),rng.normal(size=7)+1j*rng.normal(size=7))}
        g={int(n):x for n,x in zip(range(-2,5),rng.normal(size=7)+1j*rng.normal(size=7))}
        f={n:x/pn(f,P) for n,x in f.items()}; g={n:x/pn(g,Q) for n,x in g.items()}
        u=Hconv(f,g); W=pn(u,r)
        v={n:(np.conj(x)/abs(x))*(abs(x)/W)**(r-1) if x else 0j for n,x in u.items()}
        check(pn(v,S),1); check(sum(u[n]*v[n] for n in u),W)
        check(W<=2**(1/r)+1e-10)
        for z in (0+2j, 1-3j, theta):
            F=profile(f,P,1,A,z); G=profile(g,Q,1,B,z); V=profile(v,S,0,.5,z)
            T=Hconv(F,G); value=abs(sum(T[n]*V[n] for n in V))
            if z.real==0:
                check(pn(F,1),1); check(pn(G,1),1); check(pn(V,np.inf),1); check(value<=2+1e-10)
            elif z.real==1:
                check(pn(F,1/A),1); check(pn(G,1/B),1); check(pn(V,2),1); check(value<=np.sqrt(2)+1e-10)
            else:
                check(list(F.values()),list(f.values())); check(list(G.values()),list(g.values())); check(value,W)

# Finite periodic analogue for the full-domain joint/mixed multiplier and point-mass equality.
a=(1+1j)/2; b=(1-1j)/2
for dim in (1,2,3):
    for N in (8,16,24):
        shape=(N,)*dim
        inds=np.ix_(*([(-np.arange(N))%N]*dim))
        def R(f): return f[inds]
        def phi(f): return a*f+b*R(f)
        def pinv(f): return b*f+a*R(f)
        def H(f): return np.fft.fftn(phi(f))
        def conv(f,g): return np.fft.ifftn(np.fft.fftn(f)*np.fft.fftn(g))
        f=rng.normal(size=shape)+1j*rng.normal(size=shape)
        K=rng.normal(size=shape)+1j*rng.normal(size=shape)
        u=pinv(conv(phi(K),phi(f))); v=pinv(conv(f,phi(K)))
        check(H(u),H(K)*H(f)); check(H(v),H(K)*np.fft.fftn(f)); check(np.linalg.norm(u.ravel()),np.linalg.norm((H(K)*H(f)).ravel())/np.sqrt(N**dim))
        check(np.linalg.norm(u.ravel())<=np.max(np.abs(H(K)))*np.linalg.norm(f.ravel())+1e-8)
        for m in (0,1,N//2,N-1):
            k=np.zeros(shape,complex); k[(m,)*dim]=1
            check(np.linalg.norm(pinv(conv(k,phi(f))).ravel()),np.linalg.norm(f.ravel()))

# A separate elementary approximate extremizer: modulated finite intervals on Z.
# Its (2,1,2) ratio can be computed without any torus integration.
for N in (2,3,4,8,16,32,64,128,256,512,1024):
    u=np.exp(1j*np.pi/4*np.arange(N)); x=np.zeros(N+2,complex); x[1:N+1]=u
    out=np.convolve(x,[b,0,a],mode='full')
    ratio=np.linalg.norm(out)/np.linalg.norm(u)
    # N-2 interior terms have modulus sqrt(2); four boundary terms have modulus 1/sqrt(2).
    check(ratio,math.sqrt(2-2/N)); check(ratio<math.sqrt(2))
print(f'V51–V52: {checks} mathematical regression checks passed (not Lean verification).')
