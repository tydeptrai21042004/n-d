#!/usr/bin/env python3
"""Independent sampled reflection / convolution arithmetic diagnostics.
Not a test of Lean elaboration or of infinite-dimensional proofs.
"""
import itertools, math, random
rng = random.Random(25)
a,b=(1+1j)/2,(1-1j)/2
count=0
ps=[1,1.1,4/3,1.5,2,2.5,3,4,8,32,math.inf]
def norm(z,p):
    return max(map(abs,z),default=0) if math.isinf(p) else sum(abs(x)**p for x in z)**(1/p)
def bound(p): return 2**abs((0 if math.isinf(p) else 1/p)-0.5)
for _ in range(160):
    x,y=(complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in range(2))
    for c,e in [(a,b),(b,a)]:
        u,v=c*x+e*y,c*y+e*x
        assert math.isclose(abs(u)**2+abs(v)**2,abs(x)**2+abs(y)**2,rel_tol=1e-12,abs_tol=1e-12)
        count+=1
        for p in ps:
            assert norm([u,v],p)<=bound(p)*norm([x,y],p)+1e-12
            count+=1
for p in ps:
    for c,e in [(a,b),(b,a)]:
        x,y=(1,0) if p<=2 else (e,c)
        z=(c*x+e*y,c*y+e*x)
        assert math.isclose(norm(z,p)/norm([x,y],p),bound(p),rel_tol=1e-12)
        count+=1
for d in range(1,5):
    indices=list(itertools.product([-1,1],repeat=d))
    for p in ps:
        for c,e in [(a,b),(b,a)]:
            # Tensor point / inverse-spread witnesses, used as diagnostics only.
            f={n: math.prod((1 if j==1 else 0) if p<=2 else (e if j==1 else c) for j in n) for n in indices}
            g=f.copy()
            for j in range(d):
                g={n:c*g[n]+e*g[n[:j]+(-n[j],)+n[j+1:]] for n in indices}
            assert math.isclose(norm(list(g.values()),p)/norm(list(f.values()),p),bound(p)**d,rel_tol=1e-11)
            count+=1
from fractions import Fraction as F
for i,j in itertools.product(range(6,13),repeat=2):
    u,v=F(i,12),F(j,12); w=u+v-1
    if 0<=w<=F(1,2):
        theta=sum(abs(x-F(1,2)) for x in (u,v,w))
        theta2=abs(v-F(1,2))+abs(w-F(1,2))
        assert theta==F(1,2) and theta2==1-u
        count+=1
print(f'V25: {count} reflection-power / witness / Young-exponent diagnostics passed')
