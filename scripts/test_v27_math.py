#!/usr/bin/env python3
"""Independent sampled diagnostics for the strip proof and Fourier quadrature.
These floating-point checks are not Lean verification."""
import numpy as np
import itertools
rng=np.random.default_rng(27)
checks=0
for p in [1.05,1.2,4/3,1.5,1.75,1.95,2.0]:
    q=p/(p-1)
    theta=2*(1-1/p)
    for d,m in [(1,9),(2,9),(3,7)]:
        n=np.array(list(itertools.product(range(-2,3),repeat=d)))
        k=np.array(list(itertools.product(range(m),repeat=d)))
        K=np.exp(-2j*np.pi*n@k.T/m)
        assert np.allclose(K@K.conj().T/len(k),np.eye(len(n)),atol=1e-12)
        checks+=1
        for _ in range(10):
            x=rng.normal(size=len(n))+1j*rng.normal(size=len(n))
            x[::3]=0
            x/=np.sum(np.abs(x)**p)**(1/p)
            F=x@K
            R=np.mean(np.abs(F)**q)**(1/q)
            assert R<=1+1e-10
            checks+=1
            y=np.conj(F)/np.where(F==0,1,np.abs(F))*(np.abs(F)/R)**(q-1)
            assert abs(np.mean(np.abs(y)**p)-1)<1e-10
            assert abs(np.mean(F*y)-R)<1e-10
            checks+=2
            def profile(a,z):
                b=np.zeros_like(a)
                nz=a!=0
                b[nz]=a[nz]/np.abs(a[nz])*np.exp(p*(1-z/2)*np.log(np.abs(a[nz])))
                return b
            assert np.max(np.abs(profile(x,theta)-x))<1e-12
            checks+=1
            for t in [-9,-1,0,1,9]:
                for r in [0,1]:
                    z=r+1j*t
                    X,Y=profile(x,z),profile(y,z)
                    e=1+r
                    assert abs(np.sum(np.abs(X)**e)-1)<1e-10
                    assert abs(np.mean(np.abs(Y)**e)-1)<1e-10
                    assert abs(np.mean((X@K)*Y))<=1+1e-10
                    checks+=3
for m in range(2,65):
    for n in range(-m+1,m):
        expected=1 if n==0 else 0
        assert abs(np.exp(-2j*np.pi*n*np.arange(m)/m).mean()-expected)<1e-11
        checks+=1
print(f'V27 mathematical diagnostics: {checks} passed')
