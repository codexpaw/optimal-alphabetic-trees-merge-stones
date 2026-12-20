"""Independent interval reference. No use of Cartesian splits or the V6 kernel."""
from itertools import accumulate
from math import inf

def intervals(a,k,windows=False):
    n=len(a)
    h=k-1
    p=list(accumulate(a,initial=0))
    d=[[0]*(n+1) for _ in range(n+1)]
    if windows:
        K=[[0]*(n+1) for _ in range(n+1)]
    for span in range(2,n+1):
        charge=(span-1)%h==0
        for i in range(n-span+1):
            j=i+span
            # The right part is a forest of r trees. Its cost is Monge by
            # uncrossing two r-edge paths at their first crossing (report §7.6).
            # Strict improvement below selects the leftmost minimizing split.
            if windows and span>k:
                start,stop=K[i][j-h],K[i+h][j]+1
            else:
                start,stop=i+1,j
            row=d[i]
            z=row[start]+d[start][j]
            best=start
            for t in range(start+h,stop,h):
                e=row[t]+d[t][j]
                if e<z:
                    z,best=e,t
            row[j]=z+(p[j]-p[i] if charge else 0)
            if windows:
                K[i][j]=best
    return d,p

def exact(a,k,windows=False):
    if (len(a)-1)%(k-1):
        return -1
    return intervals(a,k,windows)[0][0][len(a)]

def interval_table(d,p,start,size,k,limit):
    """Place left/right deep slots and m ordinary roots using explicit paths."""
    n=size
    h=k-1
    def add(row,reverse,extra):
        result=[inf]*(n+1)
        for x,c in enumerate(row):
            if c==inf:
                continue
            for y in (range(x-1,-1,-h) if reverse else range(x+1,n+1,h)):
                i,j=(start+y,start+x) if reverse else (start+x,start+y)
                z=c+d[i][j]+extra*(p[j]-p[i])
                if z<result[y]:
                    result[y]=z
        return result
    L=[[0]+[inf]*n]
    R=[[inf]*n+[0]]
    for _ in range(h):
        L.append(add(L[-1],False,1))
        R.append(add(R[-1],True,1))
    result=[[inf]*(limit+1) for _ in range(k*k)]
    for l in range(k):
        row=L[l]
        for m in range(min(limit,n-l)+1):
            for r in range((n-l-m)%h,min(h,n-l-m)+1,h):
                result[k*l+r][m]=min((x+y for x,y in zip(row,R[r]) if x!=inf and y!=inf),default=inf)
            row=add(row,False,0)
    return result
