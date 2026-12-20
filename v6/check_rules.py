"""Independent checks of the two mass rules against ordered interval paths."""
from itertools import product
from collections import Counter
from random import Random
from math import inf
from reference import intervals, interval_table

def verify(a,k,total):
    n=len(a)
    w=max(a)
    W=sum(a)
    R=W//w if w else 1
    h=k-1
    p=a.index(w)
    d,s=intervals(a,k)
    # Pad with impossible rows so every split can be queried without clipping.
    F=interval_table(d,s,0,n,k,n)
    A=interval_table(d,s,0,p,k,n)
    B=interval_table(d,s,p+1,n-p-1,k,n)
    total['instances']+=1
    for l,r in product(range(k),repeat=2):
        start=(n-l-r)%h
        for m in range(start,n-l-r+1,h):
            if not m+l+r:
                continue
            z=F[l*k+r][m]
            assert z!=inf
            if k*m+2*h<R:
                assert z==W+F[0][k*m+l+r],(a,k,l,m,r,R,z)
                total['forced']+=1
            if m<=R:
                continue
            # Compute (b)-(e) by direct enumeration, omitting (a).
            b=min(A[l*k][i]+B[r][m-1-i] for i in range(m))
            c=w+min(A[l*k+t][i]+B[(h-t)*k+r][m-1-i]
                    for t in range(k) for i in range(m))
            e=w+min((A[l*k+t][m]+B[r-1-t][0] for t in range(r)),default=inf)
            f=w+min((A[t*k][0]+B[(l-1-t)*k+r][m] for t in range(l)),default=inf)
            assert min(b,c,e,f)==z,(a,k,l,m,r,R,z,b,c,e,f)
            total['pure']+=1
            total['at_R_plus_one']+=int(m==R+1)
            total['old_would_allow_expansion']+=int(m<k*(R+2))

def run():
    total=Counter()
    rng=Random(896)
    for k in range(3,9):
        for n in range(1,8 if k<=4 else 6):
            for a in product((0,1,4),repeat=n):
                verify(a,k,total)
        for _ in range(120):
            n=rng.randrange(8,42)
            a=[rng.randrange(8) for _ in range(n)]
            a[rng.randrange(n)]=rng.choice([7,15,30,1000])
            verify(a,k,total)
        for n in (12,23,42,68):
            for a in ([1]*n,[0]*n,[0]*(n//2)+[10000]+[1]*(n-1-n//2)):
                verify(a,k,total)
        print(k,dict(total),flush=True)
    print('PASS',dict(total))

if __name__=='__main__':
    run()
