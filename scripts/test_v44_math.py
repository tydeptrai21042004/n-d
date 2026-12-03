#!/usr/bin/env python3
"""Test the actual finite-grid forward/inverse witness ratios (not Lean proofs)."""
import numpy as np
from itertools import product
from collections import Counter
c=Counter()
for m,d in [(8,1),(8,2),(8,3),(16,1),(16,2),(24,1)]:
    n=np.array(list(product(range(m),repeat=d)))
    L=len(n); l=m//8
    theta=2*np.pi/m*n@n.T
    A=np.cos(theta)+np.sin(theta)
    B=np.prod(np.cos(2*np.pi/m*n[:,None,:]*n[None,:,:])+np.sin(2*np.pi/m*n[:,None,:]*n[None,:,:]),axis=2)
    for sep,T in [(False,A),(True,B)]:
        w=np.ones(L)
        for j in range(d if sep else 1):
            w*=np.where(n[:,j]==l,1,np.where(n[:,j]==5*l,-1,0))
        if not sep:
            w*=np.all(n[:,1:]==0,axis=1)
        y=T@w
        assert np.max(np.abs(T@y/L-w))<1e-9; c['inversion']+=1
        for p in [1,1.01,1.125,1.25,4/3,1.5,1.75,1.99,2]:
            q=np.inf if p==1 else p/(p-1)
            # Scale before exponentiation for numerical stability near p=1.
            def norm(v,r,prob=False):
                a=np.abs(v); M=a.max()
                if M==0 or np.isinf(r): return M
                s=np.mean((a/M)**r) if prob else np.sum((a/M)**r)
                return M*s**(1/r)
            expected=2**((1/p-.5)*(d if sep else 1))
            f=norm(y,q,True)/norm(w,p)
            inv=norm(y/L,q)/norm(w,p,True)
            assert np.isclose(f,expected,rtol=1e-9,atol=1e-9); c['forward_sharp']+=1
            assert np.isclose(inv,expected,rtol=1e-9,atol=1e-9); c['inverse_sharp']+=1
            assert np.isclose(f,inv,rtol=1e-9,atol=1e-9); c['ratio_bridge']+=1
for k,v in c.items(): print(k,v,'PASS')
print('Total',sum(c.values()),'PASS (floating-point diagnostics only)')
