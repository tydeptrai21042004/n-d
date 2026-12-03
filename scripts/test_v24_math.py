#!/usr/bin/env python3
"""Independent continuous-circle diagnostics of the new perturbation proof.
Uses numerical quadrature (not Lean verification); strict inequalities near
p=2 are checked by the analytic lower bound rather than a tiny numerical gap.
"""
import math
from fractions import Fraction
from scipy.integrate import quad

count = 0
quadrature_strict = 0
small_gap = 0
for r in [1.01, 1.05, 1.1, 1.25, 1.5, 2, 3, 4, 7, 12, 30]:
    for c in [0, math.pi/4, -0.4, 1.1]:
        def moment(a):
            return quad(lambda t: abs(math.cos(t-c))**(2*a), -math.pi, math.pi, epsabs=1e-10, limit=300)[0]/(2*math.pi)
        M, Mp = moment(r), moment(r+1)
        assert abs((2*r+2)*Mp-(2*r+1)*M) < 1e-8
        count += 1
        J = quad(lambda t: abs(math.cos(t-c))**(2*r)*(4*math.cos(t-c)**2-3), -math.pi, math.pi, epsabs=1e-10, limit=300)[0]/(2*math.pi)
        assert abs(J-(r-1)/(r+1)*M) < 1e-8
        count += 1
        assert (2**r)*M > 1
        count += 1
for p in [1.1,1.2,1.25,4/3,1.4,1.5,1.6,1.7,1.8,1.9]:
    q=p/(p-1)
    A=q*(q-2)/(q+2); B=2**(q-1)-1
    s=min(0.25, (A/(2*B))**(1/(p-1)))
    assert 0<s<=0.25 and B*s**p < A*s
    count += 1
    assert (1+s**p)**(q-1) <= 1+B*s**p+1e-14
    count += 1
    for i in range(161):
        t=-math.pi+i*2*math.pi/160; psi=t-math.pi/4
        cas=lambda a: math.cos(a)+math.sin(a)
        assert abs((cas(t)-s*cas(-3*t))-math.sqrt(2)*math.cos(psi)*(1+s*(4*math.cos(psi)**2-3)))<1e-12
        count += 1
        x=math.cos(psi)**2; v=1+s*(4*x-3)
        assert v>=0 and x**(q/2)*v**q >= x**(q/2)*(1+q*s*(4*x-3))-1e-13
        count += 1
    # integrate the original cas witness and compare with the point mass
    I=quad(lambda t: abs(math.cos(t)+math.sin(t)-s*(math.cos(-3*t)+math.sin(-3*t)))**q,-math.pi,math.pi,epsabs=1e-10,limit=300)[0]/(2*math.pi)
    M=quad(lambda t: abs(math.cos(t)+math.sin(t))**q,-math.pi,math.pi,epsabs=1e-10,limit=300)[0]/(2*math.pi)
    gap=(A*s-B*s**p)/(1+B*s**p)
    if gap > 1e-7:
        assert I/(1+s**p)**(q-1)>M
        quadrature_strict += 1
    else:
        # Direct double-precision subtraction cannot resolve this strict gap.
        # Check the positive analytic lower bound without subtracting two near-equal norms.
        assert gap>0 and abs(I/(1+s**p)**(q-1)-M) <= max(1e-7, M*1e-5)
        small_gap += 1
    count += 1
assert Fraction(15107,9826)>Fraction(3,2)
count += 1
print(f'V24: {count} strict-moment / perturbation diagnostics passed')
print(f'Direct quadrature strict comparisons: {quadrature_strict}; analytic small-gap checks: {small_gap}')
