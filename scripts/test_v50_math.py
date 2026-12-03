#!/usr/bin/env python3
"""Numerical regressions for V48–V50 algebra and multiplier identities.
Periodic arrays are independent algebraic/numerical tests, not Lean certificates
or evidence of a full infinite-lattice theorem.
"""
import numpy as np
from itertools import product
rng = np.random.default_rng(20261203)
checks = 0

def check(a,b):
    global checks
    np.testing.assert_allclose(a,b,rtol=2e-10,atol=2e-10)
    checks += 1

def le(a,b):
    global checks
    assert a <= b + 2e-10*max(1,abs(b)), (a,b)
    checks += 1

for d, h, m in product((1,2,3),(.5,1.,2.),(8,12)):
    shape=(m,)*d
    f,g,k=[rng.normal(size=shape)+1j*rng.normal(size=shape) for _ in range(3)]
    w=h**d
    F=lambda f: w*np.fft.fftn(f)
    inv=lambda z: np.fft.ifftn(z)/w
    conv=lambda f,g: inv(F(f)*F(g))
    rev=lambda f: f[np.ix_(*[(-np.arange(m))%m for _ in range(d)])]
    H=lambda f: (1+1j)/2*F(f)+(1-1j)/2*rev(F(f))
    l1=lambda f: w*np.sum(abs(f))
    l2=lambda f: np.sqrt(w*np.sum(abs(f)**2))
    delta=np.zeros(shape); delta[(0,)*d]=1/w
    a=1.3-.9j
    check(conv(f+g,k),conv(f,k)+conv(g,k))
    check(conv(a*f,g),a*conv(f,g))
    check(conv(conv(f,g),k),conv(f,conv(g,k)))
    check(conv(f,delta),f); check(l1(delta),1)
    check(inv(F(f)),f); le(np.max(abs(F(f))),l1(f))
    check(l1(conv(abs(f),abs(g))),l1(f)*l1(g))
    lap=lambda f: sum(np.roll(f,1,j)+np.roll(f,-1,j)-2*f for j in range(d))/h**2
    symbol=sum(4/h**2*np.sin(q/2)**2 for q in np.meshgrid(*[2*np.pi*np.fft.fftfreq(m)]*d,indexing='ij'))
    check(conv(lap(delta),f),lap(f))
    check(F(lap(f)),-symbol*F(f)); check(H(lap(f)),-symbol*H(f))
    for t,c in product((0.,.01,.2,1.),(.5,1.3)):
        heat=np.exp(-t*symbol); K=inv(heat)
        check(H(conv(K,f)),heat*H(f))
        le(np.exp(-4*d*t/h**2)*l2(f),l2(conv(K,f)))
        le(l2(conv(K,f)),l2(f))
        C=np.cos(c*t*np.sqrt(symbol)); S=t*np.sinc(c*t*np.sqrt(symbol)/np.pi)
        ck,sk=inv(C),inv(S)
        check(ck.imag,0); check(sk.imag,0); check(rev(ck),ck); check(rev(sk),sk)
        u=conv(ck,f)+conv(sk,g)
        le(l2(u),l2(f)+t*l2(g))
        if t==0:
            check(ck,delta); check(sk,0); check(u,f)
print(f'V50 mathematical regression PASS: {checks} checks (periodic numerical tests only)')
