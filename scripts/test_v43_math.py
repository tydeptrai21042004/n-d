#!/usr/bin/env python3
"""Supplementary floating-point tests of the flat-witness proof architecture."""
import itertools, math
from collections import Counter
c = Counter()
def close(a,b):
    assert math.isclose(a,b,rel_tol=1e-9,abs_tol=1e-8),(a,b)
def cas(t): return math.cos(t)+math.sin(t)
for m in [8,16,24,32,40,64]:
    l=m//8
    u=[cas(2*math.pi*l*k/m)-cas(2*math.pi*5*l*k/m) for k in range(m)]
    for k,x in enumerate(u):
        close(abs(x),2*math.sqrt(2) if k%4==1 else 0); c['row_values']+=1
    for d in [1,2,3]:
        if m**d>100000: continue
        for sep in [False,True]:
            M=math.sqrt(2)**(d if sep else 1); s=2**(d if sep else 1)
            if sep:
                v=[math.prod(xs) for xs in itertools.product(u,repeat=d)]
            else:
                v=[x for x in u for _ in range(m**(d-1))]
            energy=sum(x*x for x in v)/len(v)
            close(energy,s); c['parseval']+=1
            for p in [1.05,1.125,1.25,4/3,1.5,1.75,1.99,2]:
                q=p/(p-1)
                # Normalize before the power, avoiding overflow near p=1.
                moment=sum((abs(x)/(M*s))**q for x in v)/len(v)
                close(moment,s/(M*s)**2); c['flat_moments']+=1
                ratio=M*s*moment**(1/q)/s**(1/p)
                close(ratio,M**(2/p-1)); c['sharp_ratios']+=1
for k,v in c.items(): print(k,v,'PASS')
print('Total',sum(c.values()),'PASS (floating-point diagnostics only)')
