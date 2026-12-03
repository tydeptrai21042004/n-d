#!/usr/bin/env python3
"""Finite periodic and exact finite-support regression, NOT Lean verification."""
import itertools
import math
from collections import defaultdict
import numpy as np
from scipy.linalg import expm
from scipy.special import iv, jv

checks = 0

def check(a, b, *, tol=2e-10):
    global checks
    np.testing.assert_allclose(a,b,rtol=tol,atol=tol)
    checks += 1

# Actual four-atom coefficients, including every collision regime.
for d in (1,2,3):
    points=list(itertools.product(range(-1,2),repeat=d))
    for m,j in itertools.product(points,repeat=2):
        m,j=np.array(m),np.array(j)
        loc=[m+j,m-j,j-m,-m-j]
        H=defaultdict(complex); HF=defaultdict(complex)
        for n,a,b in zip(loc,[.5,.5,.5,-.5],[.5,-.5j,.5,.5j]):
            H[tuple(n)]+=a; HF[tuple(n)]+=b
        nz_m=np.any(m); nz_j=np.any(j); opp=not np.any(m+j); same=np.array_equal(m,j)
        check(sum(map(abs,H.values())),2 if nz_m and nz_j and not opp else 1)
        expected=1 if not nz_m else math.sqrt(2) if not nz_j else 1+math.sqrt(2)/2 if opp or same else 2
        check(sum(map(abs,HF.values())),expected)
# Fourier coefficient of a double exponential. Orthogonality extracts a-b=k.
N=8192; y=np.arange(N)*2*np.pi/N
for x in (.02,.3,1.,2.5,5.):
    for k in range(-10,11):
        I=np.exp(x*np.exp(-1j*y)+x*np.exp(1j*y))
        J=np.exp(x*np.exp(-1j*y)-x*np.exp(1j*y))
        check(np.mean(I*np.exp(1j*k*y)),iv(k,2*x),tol=2e-9)
        check(np.mean(J*np.exp(1j*2*k*y)),jv(2*k,2*x))
# Bounded-generator evolution, integrating factor, scalar Fourier bridge,
# and wave block solution on finite periodic approximations of the lattice.
rng=np.random.default_rng(61)
for n,h,t,c in itertools.product((7,12,21),(.6,1.,1.7),(0.,.12,.6),(0.4,1.2)):
    eye=np.eye(n); A=(np.roll(eye,1,axis=0)+np.roll(eye,-1,axis=0)-2*eye)/h**2
    f=rng.normal(size=n)+1j*rng.normal(size=n); g=rng.normal(size=n)+1j*rng.normal(size=n)
    w=4/h**2*np.sin(np.pi*np.arange(n)/n)**2
    E=expm(t*A)
    check(expm(-t*A)@E,eye)
    check(np.fft.fft(E@f),np.exp(-t*w)*np.fft.fft(f))
    B=np.block([[np.zeros_like(A),eye],[c*c*A,np.zeros_like(A)]])
    u,v=np.split(expm(t*B)@np.concatenate([f,g]),2)
    lam=c*np.sqrt(w); S=np.full(n,t); np.divide(np.sin(t*lam),lam,out=S,where=lam!=0)
    check(np.fft.fft(u),np.cos(t*lam)*np.fft.fft(f)+S*np.fft.fft(g))
    check(np.fft.fft(v),-lam*np.sin(t*lam)*np.fft.fft(f)+np.cos(t*lam)*np.fft.fft(g))
    check(np.vdot(f,-A@f).real,np.linalg.norm(np.roll(f,-1)-f)**2/h**2)
print(f'V63: {checks}/{checks} numerical checks passed (not kernel verification).')
