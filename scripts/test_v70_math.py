"""Independent high-precision and finite-grid mathematical regressions.
Not a Lean build, nor a proof of any infinite-lattice theorem.
"""
from collections import Counter, defaultdict
import itertools
import mpmath as mp
import numpy as np

mp.mp.dps = 70
rng = np.random.default_rng(70)
checks = Counter()
def check(name, cond):
    assert bool(cond), name
    checks[name] += 1

def close(name, a, b, atol=1e-9):
    check(name, np.allclose(a, b, atol=atol, rtol=1e-10))

# Global Taylor bound, including arguments far outside the frequency box.
for x in map(mp.mpf, ['0', '1e-8','1e-5','0.01','0.1','0.3','1','2','3','5','10','30','100']):
    for sign in [-1,1]:
        z = sign*x
        check('cosine_remainder', abs(mp.cos(z)-(1-z*z/2+z**4/24)) <= z**6/720)
for d in [1,2,3,5,8]:
    for h in map(mp.mpf, ['0.001','0.1','0.5','1','2','10']):
        for _ in range(15):
            y = [mp.mpf(float(z)) for z in rng.uniform(-50,50,d)]
            om = 4/h**2*sum(mp.sin(h*z/2)**2 for z in y)
            r = om-sum(z*z for z in y)+h*h/12*sum(z**4 for z in y)
            b = h**4/360*sum(z**6 for z in y)
            check('physical_taylor', abs(r)<=b)
            check('euclidean_bound', b<=h**4/360*sum(z*z for z in y)**3)

# Periodic-grid analogue of the energy identity and exact spectral norm.
for d in [1,2,3]:
    for m in [4,6,8]:
        shape=(m,)*d
        theta=np.meshgrid(*[2*np.pi*np.fft.fftfreq(m)]*d,indexing='ij')
        for h in [.2,.5,1.,2.]:
            omega=4/h**2*sum(np.sin(t/2)**2 for t in theta)
            close('spectral_maximum', np.max(omega),4*d/h**2)
            for _ in range(5):
                f=rng.normal(size=shape)+1j*rng.normal(size=shape)
                lap=sum(np.roll(f,1,j)+np.roll(f,-1,j)-2*f for j in range(d))/h**2
                energy=h**d*np.sum(-lap*np.conj(f))
                rhs=h**(d-2)*sum(np.sum(abs(np.roll(f,-1,j)-f)**2) for j in range(d))
                close('energy_identity',energy,rhs)
                close('fourier_symbol',np.fft.fftn(lap),-omega*np.fft.fftn(f))
                for t in [0.,.03,.5,2.]:
                    u=np.fft.ifftn(np.exp(-t*omega)*np.fft.fftn(f))
                    v=np.fft.ifftn(np.exp(-2*t*omega)*np.fft.fftn(f))
                    close('semigroup',np.fft.ifftn(np.exp(-t*omega)*np.fft.fftn(u)),v)
                    check('two_sided_bound', np.exp(-4*d*t/h**2)*np.linalg.norm(f)-1e-10<=np.linalg.norm(u)<=np.linalg.norm(f)+1e-10)

# Infinite-lattice finite supports: merge collisions before norms.
for d in [1,2,3]:
    O=(0,)*d
    points=list(itertools.product([-1,0,1],repeat=d))
    for m,j in itertools.product(points,repeat=2):
        add=lambda a,b:tuple(x+y for x,y in zip(a,b))
        neg=lambda a:tuple(-x for x in a)
        loc=[add(m,j),add(m,neg(j)),add(j,neg(m)),neg(add(m,j))]
        H,HF=defaultdict(complex),defaultdict(complex)
        for k,c,e in zip(loc,[.5,.5,.5,-.5],[.5,-.5j,.5,.5j]):
            H[k]+=c; HF[k]+=e
        Hn=sum(map(abs,H.values())); HFn=sum(map(abs,HF.values()))
        expect_H=1 if m==O or j==O or m==neg(j) else 2
        expect_HF=1 if m==O else np.sqrt(2) if j==O else 1+np.sqrt(2)/2 if m in (j,neg(j)) else 2
        close('joint_collision',Hn,expect_H)
        close('mixed_collision',HFn,expect_HF)
        if m!=O and j!=O and m!=j and m!=neg(j): check('distinct_locations',len(set(loc))==4)

# Character reconstruction using principal coordinate arguments.
for d in [1,2,3,6]:
    for h in [.2,.5,1.,3.]:
        for _ in range(20):
            z=np.exp(1j*rng.uniform(-np.pi,np.pi,size=d))
            y=-np.angle(z)/h
            check('frequency_box',np.all(abs(y)<=np.pi/h))
            n=rng.integers(-10,11,d); k=rng.integers(-10,11,d)
            ch=lambda v: np.prod(z**v)
            close('character_reconstruction',ch(n),np.exp(-1j*h*np.dot(n,y)))
            close('character_multiplicativity',ch(n+k),ch(n)*ch(k))
print('\n'.join(f'{k}: {v}/{v} passed' for k,v in checks.items()))
print(f'Total: {sum(checks.values())}/{sum(checks.values())} numerical checks passed')
