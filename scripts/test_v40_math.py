"""Independent numerical finite-grid and polynomial identities (not Lean checks)."""
import itertools
import math
import cmath

counts = dict(character=0, gram=0, inverse=0, parseval=0, profiles=0)

def check(a,b,key,tol=2e-9):
    assert abs(a-b) <= tol*max(1,abs(a),abs(b)), (key,a,b)
    counts[key]+=1

def cas(x):
    return math.cos(x)+math.sin(x)

for m in range(1,18):
    for u in range(-3*m,3*m+1):
        s=sum(cmath.exp(-2j*math.pi*u*k/m) for k in range(m))
        check(s,m if u % m == 0 else 0,'character')

for m,d in [(m,1) for m in range(1,17)]+[(2,2),(3,2),(4,2),(5,2),(8,2),(2,3),(3,3),(4,3)]:
    grid=list(itertools.product(range(m),repeat=d)); L=len(grid)
    for sep in (False,True):
        A=[[math.prod(cas(2*math.pi*i*j/m) for i,j in zip(n,k)) if sep else
            cas(2*math.pi*sum(i*j for i,j in zip(n,k))/m) for k in grid] for n in grid]
        for i in range(L):
            for j in range(L):
                check(sum(a*b for a,b in zip(A[i],A[j])),L if i==j else 0,'gram')
        f=[complex(math.sin(i+.25),math.cos(2*i+.1)) for i in range(L)]
        F=[sum(f[i]*A[i][k] for i in range(L)) for k in range(L)]
        for i in range(L):
            check(sum(F[k]*A[i][k] for k in range(L))/L,f[i],'inverse')
        check(sum(abs(x)**2 for x in F)/L,sum(abs(x)**2 for x in f),'parseval')

# Explicit Fourier coefficients of (1+cos(y-pi/4))^N.
for N in range(0,13):
    c={k:math.comb(2*N,N-k)/2**N*cmath.exp(1j*k*math.pi/4) for k in range(-N,N+1)}
    a=(1+1j)/2; b=(1-1j)/2
    g={k:b*c[k]+a*c[-k] for k in c}
    for q in range(33):
        y=2*math.pi*q/33
        goal=(1+math.cos(y-math.pi/4))**N
        check(sum(v*cmath.exp(-1j*k*y) for k,v in c.items()),goal,'profiles')
        check(sum(v*cas(k*y) for k,v in g.items()),goal,'profiles')
print('V40 numerical diagnostics:', counts, 'total=',sum(counts.values()))
