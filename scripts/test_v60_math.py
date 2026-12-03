#!/usr/bin/env python3
"""Independent finite numerical tests of V56–V59 identities, not Lean proofs."""
import math
import numpy as np
from scipy.special import iv, jv
from scipy.linalg import expm
rng=np.random.default_rng(6059)
checks=0

def check(x,y=None,tol=1e-9):
    global checks
    if y is None: assert bool(x), x
    else: np.testing.assert_allclose(x,y,atol=tol,rtol=tol)
    checks+=1

for N in (17,32,64):
    idx=np.arange(N); rev=(-idx)%N
    a=(1+1j)/2; b=a.conjugate()
    def phi(f): return a*f+b*f[rev]
    def phii(f): return b*f+a*f[rev]
    def F(f,g): return np.fft.ifft(np.fft.fft(f)*np.fft.fft(g))
    def H(f,g): return phii(F(phi(f),phi(g)))
    def HF(f,g): return phii(F(f,phi(g)))
    for _ in range(12):
        f=rng.normal(size=N)+1j*rng.normal(size=N);g=rng.normal(size=N)+1j*rng.normal(size=N)
        check(phi(H(f,g)),F(phi(f),phi(g)))
        check(phi(HF(f,g)),F(f,phi(g)))
        e=(f+f[rev])/2; k=(g+g[rev])/2
        check(F(e,k)[rev],F(e,k));check(H(e,g),F(e,g));check(HF(e,g),F(e,g))
        for m in (0,1,N//2,N-1):
            delta=np.zeros(N);delta[m]=1
            u=H(delta,g)
            check(H(f,g)[m],np.sum(f*u));check(H(u.conj(),g)[m],np.linalg.norm(u)**2)
            check(HF(phi(u.conj()),g)[m],np.linalg.norm(u)**2)
            check(np.linalg.norm(phi(u.conj())),np.linalg.norm(u))
    # Negative Laplacian on a cyclic grid and self-adjointness, spectrum, energy.
    for h in (.4,1.,2.):
        A=(np.roll(np.eye(N),1,axis=0)+np.roll(np.eye(N),-1,axis=0)-2*np.eye(N))/h**2
        omega=4*np.sin(np.pi*idx/N)**2/h**2
        check(A,A.T);check(np.sort(np.linalg.eigvalsh(-A)),np.sort(omega))
        f=rng.normal(size=N);g=rng.normal(size=N)
        check(np.vdot(f,-A@f),np.sum((np.roll(f,1)-f)**2)/h**2)
        # Heat and wave bounded-generator orbits and derivative identities.
        c=.7; kap=.4
        B=np.block([[np.zeros_like(A),np.eye(N)],[c*c*A,np.zeros_like(A)]])
        z=np.r_[f,g]
        check((expm(0*B)@z)[:N],f);check((B@z)[:N],g)
        for t in (0.,.2,1.):
            dt=1e-5;w=expm(t*B)@z
            check((expm((t+dt)*B)@z-expm((t-dt)*B)@z)/(2*dt),B@w,tol=2e-6)
            check((B@w)[:N],w[N:]);check((B@w)[N:],c*c*A@w[:N])
            heat=expm(kap*t*A)@f
            check(np.fft.fft(heat),np.exp(-kap*t*omega)*np.fft.fft(f))
            check((expm(kap*(t+dt)*A)@f-expm(kap*(t-dt)*A)@f)/(2*dt),kap*A@heat,tol=2e-6)

for k in range(9):
    for x in (0.,.1,.5,1.,2.,4.,-1.):
        I=sum(x**(2*m+k)/(math.factorial(m)*math.factorial(m+k)) for m in range(50))
        J=sum((-1)**m*x**(2*m+2*k)/(math.factorial(m)*math.factorial(m+2*k)) for m in range(50))
        check(I,iv(k,2*x));check(J,jv(2*k,2*x));check(jv(-2*k,2*x),J)
for x in np.linspace(-5,5,101):
    check(abs(math.sin(x)**2-x*x+x**4/3)<=2*abs(x)**6/45+1e-12)
print(f'V56–V60: {checks} numerical regression checks passed (not Lean verification).')
