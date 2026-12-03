#!/usr/bin/env python3
"""Independent checks for V74–V75. Numerical tests, not Lean proofs."""
import collections
import itertools
import math
import numpy as np

rng = np.random.default_rng(7501)
counts = collections.Counter()

def check(name, a, b, tol=1e-10):
    if not np.allclose(a, b, rtol=tol, atol=tol):
        raise AssertionError((name, a, b))
    counts[name] += 1

def require(name, value):
    assert value, name
    counts[name] += 1

def point_conv(m, k):
    out = collections.defaultdict(float)
    out[m+k] += .5
    out[m-k] += .5
    out[k-m] += .5
    out[-m-k] -= .5
    return {j:v for j,v in out.items() if v != 0}

# Arbitrary coordinate factors, including collisions and cancellation.
for d in range(1, 6):
    for _ in range(180):
        m, k = rng.integers(-3, 4, size=(2,d))
        parts = [point_conv(int(a), int(b)) for a,b in zip(m,k)]
        nu = sum(a!=0 and b!=0 and a+b!=0 for a,b in zip(m,k))
        out = {tuple(j for j,v in combo): math.prod(v for j,v in combo)
               for combo in itertools.product(*(p.items() for p in parts))}
        check('separable collision count', sum(abs(v) for v in out.values()),2**nu)
        y = rng.uniform(-math.pi,math.pi,d)
        cas = lambda a: np.cos(a)+np.sin(a)
        actual = sum(v*np.prod(cas(np.array(j)*y)) for j,v in out.items())
        check('separable tensor factorization',actual,np.prod(cas(m*y)*cas(k*y)))
        for h in (.2,1,3):
            check('physical atom normalization',h**d*sum(abs(v/h**d) for v in out.values()),2**nu)

# Exact support separation in circular tests, with a grid much larger than
# all input and output supports to avoid aliases in the finite computation.
N=256
for _ in range(260):
    loc = rng.choice(np.arange(-20,21),size=4,replace=False)
    f = np.zeros(N,complex)
    f[loc%N] = rng.normal(size=4)+1j*rng.normal(size=4)
    g = np.zeros(N,complex)
    g[np.arange(-8,9)%N] = rng.normal(size=17)+1j*rng.normal(size=17)
    F=np.fft.fft(f); G=np.fft.fft(g)
    Hr=(1+1j)/2*G+(1-1j)/2*G[(-np.arange(N))%N]
    target=np.linalg.norm(Hr)*np.sum(np.abs(f))
    require('mixed nonatom strictness',np.linalg.norm(F*Hr) < target-1e-9)
    for m in loc:
        atom=np.zeros(N,complex); atom[m%N]=f[m%N]
        check('mixed scalar atom equality',np.linalg.norm(np.fft.fft(atom)*Hr),np.sum(abs(atom))*np.linalg.norm(Hr))
    theta=rng.uniform(-np.pi,np.pi)
    a=f[loc[0]%N]*np.exp(-1j*loc[0]*theta)
    b=f[loc[1]%N]*np.exp(-1j*loc[1]*theta)
    require('strict two-term triangle',abs(a+b)<abs(a)+abs(b))
    check('scaled squared distance',abs(abs(b)*a-abs(a)*b)**2,
          2*abs(a)*abs(b)*(abs(a)*abs(b)-(a*np.conj(b)).real))

# Exact extremal points and zeros at/above threshold; inverse coefficient
# l1 norm checked independently using high resolution FFT quadrature.
for t in [0.,.001,-.001,.1,-.1,.3,-.3,.5,-.5,.65,-.65,.69,-.69,.7,-.7]:
    s=np.sqrt(2)*abs(t)
    theta=-3*np.pi/4 if t>=0 else np.pi/4
    check('extremal character',t*(np.cos(theta)+np.sin(theta)),-s)
    grid=np.arange(8192)*2*np.pi/8192
    symbol=1+t*(np.cos(grid)+np.sin(grid))
    require('nonvanishing inside threshold',np.min(symbol)>0)
    inverse_coeff=np.fft.ifft(1/symbol)
    check('inverse norm',np.sum(abs(inverse_coeff)),1/(1-s),tol=1e-9)
    check('inverse product',np.fft.fft(inverse_coeff)*symbol,np.ones_like(symbol))
for t in [1/np.sqrt(2),-1/np.sqrt(2),.8,-.8,1.,-1.,10.,-10.]:
    z=np.clip(-1/(np.sqrt(2)*t),-1,1)
    theta=np.pi/4-np.arccos(z)
    require('threshold zero in box',-np.pi<=theta<=np.pi)
    check('zero at or outside threshold',1+t*(np.cos(theta)+np.sin(theta)),0.)

for name,n in counts.items(): print(f'{name}: {n}/{n}')
print(f'TOTAL: {sum(counts.values())}/{sum(counts.values())} passed')
