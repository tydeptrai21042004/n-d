#!/usr/bin/env python3
"""Independent numerical checks of V64–V66 identities; not a Lean proof."""
import itertools
import math
import numpy as np
from scipy.linalg import expm
from scipy.special import ive, iv, jv

rng = np.random.default_rng(66)
checks = 0

def check(a,b,atol=3e-9):
    global checks
    np.testing.assert_allclose(a,b,atol=atol,rtol=3e-9)
    checks += 1

def require(condition):
    global checks
    assert condition
    checks += 1

for N,h,t,c in itertools.product((8,13,20),(.5,1.,1.7),(0.,.04,.4,1.2),(.7,1.3)):
    I=np.eye(N); O=np.zeros_like(I)
    A=(np.roll(I,1,axis=0)+np.roll(I,-1,axis=0)-2*I)/h**2
    e=I[:,0]/h
    E=expm(t*A); k=E@e
    B=np.block([[O,I],[c*c*A,O]])
    W=expm(t*B); C=W[:N,:N]@e; S=W[:N,N:]@e
    f=rng.normal(size=N)+1j*rng.normal(size=N)
    g=rng.normal(size=N)+1j*rng.normal(size=N)
    conv=lambda a,b: h*np.fft.ifft(np.fft.fft(a)*np.fft.fft(b))
    check(conv(k,f),E@f)
    check(conv(A@k,f),A@conv(k,f))
    check(conv(e,f),f)
    check(h*k.sum(),1)
    require(k.min()>=-1e-12)
    if t>0: require(k.min()>0)
    check(conv(C,f)+conv(S,g),(W@np.r_[f,g])[:N])
    check(conv(A@C,f),A@conv(C,f))
    check(conv(A@S,g),A@conv(S,g))
    check(conv(C,f),W[:N,:N]@f)
    check(conv(S,g),W[:N,N:]@g)
    check((B@W@np.r_[f,g])[:N],(W@np.r_[f,g])[N:])
    check((B@B@W@np.r_[f,g])[:N],c*c*A@(W@np.r_[f,g])[:N])
    for p in (1,1.5,2,3,5,np.inf):
        norm=lambda v: np.linalg.norm(v,ord=p)*(1 if p==np.inf else h**(1/p))
        require(norm(conv(k,f)) <= norm(f)+1e-9)
        beta=2*c/h
        require(norm(conv(C,f)+conv(S,g))<=np.cosh(beta*t)*norm(f)+np.sinh(beta*t)/beta*norm(g)+1e-9)
    freq=2*np.pi*np.fft.fftfreq(N)
    omega=4/h**2*np.sin(freq/2)**2
    check(h*np.fft.fft(k),np.exp(-t*omega))
    check(h*np.fft.fft(C),np.cos(c*t*np.sqrt(omega)))
    check(h*np.fft.fft(S),t*np.sinc(c*t*np.sqrt(omega)/np.pi))
    check(E@expm(-t*A),I,atol=3e-7)

# Direct quadrature on the physical frequency domain and signed orders.
for h,t,n in itertools.product((.5,1.,1.8),(.01,.2,.8,2.),range(-8,9)):
    s=2*t/h**2
    theta=-np.pi+2*np.pi*np.arange(4096)/4096
    y=theta/h
    val=np.mean(np.exp(-t*4/h**2*np.sin(h*y/2)**2)*np.exp(1j*n*h*y))/h
    check(val,ive(n,s)/h)
    x=s/2
    diag=sum(x**(2*m+abs(n))/(math.factorial(m)*math.factorial(m+abs(n))) for m in range(65))
    check(diag,iv(n,s),atol=1e-7)

# Genuine multidimensional tensor quadrature, including mixed signed indices.
for d,h,t in itertools.product((1,2,3),(.6,1.,1.7),(.1,.7,1.5)):
    theta=-np.pi+2*np.pi*np.arange(64)/64
    a=np.meshgrid(*([theta]*d),indexing='ij',sparse=True)
    s=2*t/h**2
    om=sum(4/h**2*np.sin(z/2)**2 for z in a)
    for n in ((0,)*d, tuple((-1)**j*(j+1) for j in range(d))):
        phase=sum(j*z for j,z in zip(n,a))
        val=np.mean(np.exp(-t*om)*np.exp(1j*phase))/h**d
        check(val,np.prod([ive(k,s) for k in n])/h**d)
print(f'V66 independent numerical regressions: {checks}/{checks} passed')
