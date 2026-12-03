"""Independent small replay, ascending search from one on every step."""
from math import isqrt

def prime(x):
    return x>=2 and all(x%d for d in range(2,isqrt(x)+1))

a=[1,2]
choices=[None,None]
while len(a)<400:
    x,y=a[-2:]
    distinguishing=[p for p in range(2,max(x,y)+1) if prime(p) and ((x%p==0)!=(y%p==0))]
    if distinguishing:
        s=max(distinguishing)
    else:
        s=2
        while not prime(s) or x%s==0 or y%s==0:
            s+=1
    m=s
    while m in a:
        m+=s
    choices.append(s)
    a.append(m)
assert a[83:92]==[69,23,72,46,92,81,115,138,90]
assert a[165:168]==[961,992,32] and choices[167]==2
for q,r in [(17,19),(31,37)]:
    b=next(i for i,v in enumerate(a) if v%q==0)
    e=next(i for i,v in enumerate(a) if v%r==0)
    hits=[(x,y) for x,y in zip(a[b:e-1],a[b+1:e])
          if {x,y}=={q*q,q*(q-1 if q==17 else q+1)}]
    print(q,b+1,e+1,hits)
