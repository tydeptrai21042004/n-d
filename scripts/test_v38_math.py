"""Exact arithmetic checks of separable witnesses, collision formulas and ratios.
Not a Lean proof or substitute for kernel verification."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from collections import defaultdict
checks=0
def check(b):
    global checks
    assert b
    checks+=1
def conv_point(m,j):
    v=defaultdict(Q)
    for k,a in [(m+j,Q(1,2)),(m-j,Q(1,2)),(j-m,Q(1,2)),(-m-j,Q(-1,2))]: v[k]+=a
    return {k:a for k,a in v.items() if a}
for m,j in product(range(-12,13),repeat=2):
    check(sum(map(abs,conv_point(m,j).values()))==(2 if m*j*(m+j)!=0 else 1))
u=conv_point(1,2)
check(u=={3:Q(1,2),-1:Q(1,2),1:Q(1,2),-3:Q(-1,2)})
for d in range(1,8):
    vals=[Q(1)]
    for _ in range(d): vals=[v*a for v in vals for a in u.values()]
    check(sum(map(abs,vals))==2**d)
for n in range(1,1001):
    rho=1+Q(2*n*(2*n-1),(2*n+1)*(2*n+2))
    check(2-rho==Q(8*n+2,(2*n+1)*(2*n+2)))
    check(0<2-rho<=Q(2,n))
    check(1-Q(2*n,2*n+1)==Q(1,2*n+1))
for k,s,m in product(range(-7,8),[Q(1,5),Q(1),Q(5),Q(20)],range(25)):
    x=s/2
    term=x**(2*m+abs(k))/(factorial(m)*factorial(m+abs(k)))
    check(0<term<=x**abs(k)*(x*x)**m/factorial(m))
print(f'V38 exact arithmetic diagnostics: {checks} passed')
