#!/usr/bin/env python3
"""Independent numerical checks of V67–V68 formulas, not a Lean build."""
import numpy as np
from scipy.special import jv
from scipy.integrate import quad
from math import factorial

counts = {}
def check(group, a, b, atol=3e-11):
    np.testing.assert_allclose(a, b, atol=atol, rtol=atol)
    counts[group] = counts.get(group, 0) + 1

# Direct series used in Applications.lean; independent from scipy.special.jv.
def even_j(n, s):
    k = 2*abs(n)
    return sum((-1.)**m*(s/2.)**(2*m+k)/(factorial(m)*factorial(m+k)) for m in range(50))

def cint(f, a, b):
    return quad(lambda t: float(np.real(f(t))), a, b, epsabs=2e-12)[0] + 1j*quad(lambda t: float(np.imag(f(t))), a, b, epsabs=2e-12)[0]

for x in [-3., -1.2, -.15, 0., .15, 1.2, 3.]:
    for n in range(-7, 8):
        expected = jv(2*n, 2*x)
        check('signed Bessel coefficient series', even_j(n, 2*x), expected)
        check('even argument and order', even_j(n, -2*x), even_j(-n, 2*x))
        g = lambda t: np.cos(2*x*np.sin(t))*np.exp(2j*n*t)
        for t in [-2.3, -.4, 0., 1.1]:
            check('pi periodicity', g(t+np.pi), g(t))
        check('full period coefficient', cint(g,-np.pi,np.pi)/(2*np.pi), expected)
        check('half angle normalization', cint(lambda t:g(t/2),-np.pi,np.pi)/(2*np.pi), expected)
        for sign in [-1,1]:
            check('alternating exponential coefficient', cint(lambda t: np.exp(sign*2j*x*np.sin(t)+2j*n*t), -np.pi,np.pi)/(2*np.pi), expected)

# Physical frequency integral with the exact h^{-1} factor. Negative time
# is deliberately included because Targets.WaveBesselIdentity quantifies all t.
for h in [.25,.7,1.,2.5]:
    for c in [.35,1.,1.8]:
        for t in [-.7,0.,.2,.7]:
            for n in [-4,-1,0,1,4]:
                sym = lambda y: np.cos(c*t*np.sqrt(4/h**2*np.sin(h*y/2)**2))*np.exp(1j*n*h*y)
                check('physical wave coefficient', cint(sym,-np.pi/h,np.pi/h)/(2*np.pi), jv(2*n,2*c*t/h)/h)

# Character multiplicativity and contractivity on finite periodic analogues.
rng = np.random.default_rng(6801)
for m in [8,17,32]:
    for _ in range(12):
        f = rng.normal(size=m)+1j*rng.normal(size=m)
        g = rng.normal(size=m)+1j*rng.normal(size=m)
        f /= np.abs(f).sum(); g /= np.abs(g).sum()
        F = np.fft.fft(f); G = np.fft.fft(g)
        conv = np.fft.ifft(F*G)
        check('character multiplicativity', np.fft.fft(conv), F*G)
        assert np.max(np.abs(F)) <= np.abs(f).sum()+1e-12
        counts['character contractivity'] = counts.get('character contractivity',0)+1
        power = np.zeros(m,complex); power[0] = 1
        for k in range(7):
            check('convolution power evaluation', np.fft.fft(power), F**k)
            assert np.abs(power).sum() <= np.abs(f).sum()**k+1e-12
            counts['convolution power bound'] = counts.get('convolution power bound',0)+1
            power = np.fft.ifft(np.fft.fft(power)*F)
for group, count in counts.items(): print(f'{group}: {count} PASS')
print(f'TOTAL: {sum(counts.values())}/{sum(counts.values())} numerical checks PASS')
