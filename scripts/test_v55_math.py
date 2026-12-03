#!/usr/bin/env python3
"""Independent numerical tests of spectral transport and localized witnesses.
Finite periodic tests and geometric calculations, not Lean kernel verification.
"""
import numpy as np
rng=np.random.default_rng(5503)
checks=0
def check(x,y=None,tol=2e-10):
    global checks
    if y is None: assert bool(x),x
    else: np.testing.assert_allclose(x,y,atol=tol,rtol=tol)
    checks+=1
# Radial inward movement and a positive-volume box inside a ball at each boundary point.
for d in (1,2,3,4):
    for h in (.25,1,3):
        L=np.pi/h
        for y in (np.zeros(d),np.full(d,L),np.full(d,-L),rng.uniform(-L,L,d)):
            for eps in (.001,.1,1.):
                t=1-min(.5,eps/(4*(np.linalg.norm(y)+1)))
                x=t*y
                r=min(np.min(L-np.abs(x))/2,eps/(4*np.sqrt(d)))
                check(r>0); check(np.all(np.abs(x)+r<L)); check(np.linalg.norm(x-y)+np.sqrt(d)*r<eps); check((2*r)**d>0)
a=(1+1j)/2;b=a.conjugate()
for d in (1,2,3):
    for m in (8,16,24):
        shape=(m,)*d;n=m**d;rev=np.ix_(*([(-np.arange(m))%m]*d))
        def H(x):
            return np.fft.fftn(a*x+b*x[rev])/np.sqrt(n)
        def Hi(x):
            v=np.fft.ifftn(x)*np.sqrt(n);return b*v+a*v[rev]
        for _ in range(5):
            K=rng.normal(size=shape)+1j*rng.normal(size=shape)
            A=np.sqrt(n)*H(K)
            f=rng.normal(size=shape)+1j*rng.normal(size=shape);g=rng.normal(size=shape)+1j*rng.normal(size=shape)
            T=lambda x:Hi(A*H(x)); Td=lambda x:Hi(A.conj()*H(x))
            check(Hi(H(f)),f);check(H(T(f)),A*H(f));check(np.vdot(T(f),g),np.vdot(f,Td(g)));check(T(Td(f)),Td(T(f)))
            M=np.max(np.abs(A));check(np.linalg.norm(T(f))<=M*np.linalg.norm(f)+1e-7)
            idx=np.unravel_index(np.argmax(np.abs(A)),shape);e=np.zeros(shape,complex);e[idx]=1;v=Hi(e)
            check(np.linalg.norm(T(v))/np.linalg.norm(v),M);check(T(v),A[idx]*v)
            z=2*M+1+1j;R=lambda x:Hi(H(x)/(A-z))
            check(T(R(f))-z*R(f),f);check(R(T(f)-z*f),f)
        K=np.zeros(shape,complex);K[(1,)+(0,)*(d-1)]=1
        A=np.sqrt(n)*H(K);e=np.zeros(shape,complex);e[(m//8,)+(0,)*(d-1)]=1
        f=Hi(e);g=np.fft.ifftn(e)*np.sqrt(n)
        check(np.linalg.norm(Hi(A*H(f)))/np.linalg.norm(f),np.sqrt(2));check(np.linalg.norm(Hi(A*np.fft.fftn(g)/np.sqrt(n)))/np.linalg.norm(g),np.sqrt(2))
# Continuous-symbol localization sampled on a fine one-dimensional grid.
x=np.linspace(-np.pi,np.pi,65537);A=np.cos(x)+np.sin(x)
for y in (-np.pi,-1.,0.,np.pi/4,np.pi):
    z=np.cos(y)+np.sin(y)
    for eps in (.1,.01,.001):
        G=(np.abs(A-z)<eps).astype(float);check(np.linalg.norm(G)>0)
        check(np.linalg.norm((A-z)*G)<=eps*np.linalg.norm(G)+1e-10)
        check(np.linalg.norm(A*G)/np.linalg.norm(G)>=abs(z)-eps-1e-10)
print(f'V53–V55: {checks} numerical regression checks passed (not Lean verification).')
