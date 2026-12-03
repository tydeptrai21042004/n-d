"""Independent mathematical diagnostics, NOT Lean verification."""
from fractions import Fraction as Q
from itertools import product
import cmath
import math
import random
rng = random.Random(32032)
checks = 0
# Exact finite samples of the uniform moment gap, including zeros.
for n in (2,3,5,11):
    for _ in range(100):
        u = [Q(rng.randrange(0,40),rng.randrange(1,20)) for _ in range(n)]
        if sum(v>0 for v in u)<2:
            continue
        S=sum(u)
        for a,b in [(i,j) for i in range(n) for j in range(i+1,n) if u[i] and u[j]]:
            B=S-min(u[a],u[b])
            assert B<S and all(v<=B for v in u)
            checks += 1
# General p, q, physical scaling and strictness; includes infinity.
for d in (1,2,4):
    for h in (.25,1.,2.5):
        for p in (1.,1.2,2.,3.,7.):
            for q in (p,p+.5,p+3,math.inf):
                for f in ([0.,3.,0.],[1.,2.,3.],[1.,1.,1.],[0.,0.,0.]):
                    def norm(r):
                        return max(f) if math.isinf(r) else (h**d*sum(v**r for v in f))**(1/r)
                    c=h**(-d*(1/p-(0 if math.isinf(q) else 1/q)))
                    L,R=norm(q),c*norm(p)
                    assert L<=R+1e-11*max(1,R)
                    if p<q and sum(v>0 for v in f)>1:
                        assert L<R
                    else:
                        assert math.isclose(L,R,abs_tol=1e-11,rel_tol=1e-11)
                    checks+=1
# Finite tensor factors, Gaussian integer weights and exact complex product sums.
for d in (1,2,3,4):
    for _ in range(40):
        F=[{k:complex(rng.randrange(-4,5),rng.randrange(-4,5)) for k in range(-2,3)} for _ in range(d)]
        samples=list(product(range(-2,3),repeat=d))
        values=[math.prod(F[j][n[j]] for j in range(d)) for n in samples]
        assert sum(values)==math.prod(sum(F[j].values()) for j in range(d))
        assert math.isclose(sum(abs(x) for x in values),math.prod(sum(map(abs,f.values())) for f in F),rel_tol=1e-12,abs_tol=1e-12)
        checks+=2
        h=rng.choice((.25,1.,2.5));y=[rng.uniform(-4,4) for j in range(d)]
        lhs=h**d*sum(v*cmath.exp(-1j*h*sum(n[j]*y[j] for j in range(d))) for n,v in zip(samples,values))
        rhs=math.prod(h*sum(v*cmath.exp(-1j*h*k*y[j]) for k,v in F[j].items()) for j in range(d))
        assert abs(lhs-rhs)<=1e-10*max(1,abs(lhs),abs(rhs),h**d*sum(abs(v) for v in values))
        checks+=1
        shift=[rng.randrange(-5,6) for _ in range(d)]
        z=[yj+2*math.pi*k/h for yj,k in zip(y,shift)]
        shifted=h**d*sum(v*cmath.exp(-1j*h*sum(n[j]*z[j] for j in range(d))) for n,v in zip(samples,values))
        assert abs(lhs-shifted)<=1e-10*max(1,abs(lhs),h**d*sum(abs(v) for v in values))
        checks+=1
print(f'V32: {checks} exact and sampled mathematical diagnostics passed')
