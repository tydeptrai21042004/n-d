"""Supplementary floating-point diagnostics; not Lean proofs."""
import numpy as np
from itertools import product
rng = np.random.default_rng(41)
counts = dict(forward_HY=0, inverse_HY=0, extremizing_witness=0, resolvent=0)
for m,d in [(3,1),(4,2),(5,2),(8,1),(8,2),(16,1),(24,1)]:
    grid = np.array(list(product(range(m), repeat=d)))
    L = len(grid)
    phase=2*np.pi/m*grid[:,None,:]*grid[None,:,:]
    joint=np.cos(phase.sum(axis=2))+np.sin(phase.sum(axis=2))
    sep=np.prod(np.cos(phase)+np.sin(phase),axis=2)
    for A,j in [(joint,1),(sep,d)]:
        for p in [1,1.125,1.25,4/3,1.5,1.75,2]:
            q=np.inf if p==1 else p/(p-1)
            C=2**(j*(1/p-.5))
            def pn(x,r,normalized=False):
                return np.max(np.abs(x)) if np.isinf(r) else (np.sum(np.abs(x)**r)/(L if normalized else 1))**(1/r)
            for _ in range(12):
                f=rng.normal(size=L)+1j*rng.normal(size=L)
                assert pn(A.T@f,q,True)<=C*pn(f,p)+1e-9
                counts['forward_HY']+=1
                assert pn(A@f/L,q)<=C*pn(f,p,True)+1e-9
                counts['inverse_HY']+=1
            if m%8==0:
                u=np.zeros(m); u[m//8]=1; u[5*m//8]=-1
                f=np.prod(u[grid],axis=1) if j==d and d>1 else u[grid[:,0]]*np.all(grid[:,1:]==0,axis=1)
                assert abs(pn(A.T@f,q,True)/pn(f,p)-C)<1e-9
                counts['extremizing_witness']+=1
for d in [1,2,3]:
    y=rng.uniform(-np.pi,np.pi,size=(1024,d))
    n=rng.integers(-4,5,size=(7,d)); K=rng.normal(size=7)+1j*rng.normal(size=7)
    phase=y@n.T; S=(np.cos(phase)+np.sin(phase))@K
    for _ in range(12):
        # global gap via the elementary bound |H K| <= sqrt(2) sum |K|
        z=np.sqrt(2)*np.abs(K).sum()+rng.uniform(.1,3)+1j*rng.normal()
        delta=abs(z)-np.sqrt(2)*np.abs(K).sum(); assert delta>0
        G=rng.normal(size=len(y))+1j*rng.normal(size=len(y)); R=G/(S-z)
        assert np.linalg.norm(R)<=np.linalg.norm(G)/delta+1e-10
        assert np.max(np.abs((S-z)*R-G))<1e-10
        counts['resolvent']+=1
for k,v in counts.items(): print(f'{k}: {v} passed')
print(f'Total: {sum(counts.values())} passed (floating-point diagnostics only)')
