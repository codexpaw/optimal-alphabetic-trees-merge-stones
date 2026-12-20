"""Wall-clock observations for V6 against exact cubic DP and large-n scaling."""
import platform
from random import Random
from statistics import median
from time import perf_counter
from kary_v6 import solve
from reference import exact

def core(a,k):
    return solve(a,k,use_valley=False)

def bench(fn,a,reps):
    elapsed=[]
    for _ in range(reps):
        t=perf_counter()
        ans=fn(a,3)
        elapsed.append(perf_counter()-t)
    return ans,median(elapsed)

def main():
    print(platform.python_version(),platform.system(),platform.machine())
    print('case n answer v6_seconds_median3 cubic_seconds_single')
    for n in [51,81,101]:
        rng=Random(n)
        for tag,a in [('ascending',list(range(1,n+1))),('uniform',[1]*n),('random',[rng.randrange(100000) for _ in range(n)])]:
            ref,tref=bench(exact,a,1)
            ans,t6=bench(core,a,3)
            assert ans==ref
            print(tag,n,ans,f'{t6:.6f}',f'{tref:.6f}',flush=True)
    print('case n answer v6_seconds_single outer_batches batch_rows prefix_budget')
    for n in [501,1001,2001,4001,8001]:
        rng=Random(n)
        for tag,a in [('ascending',list(range(1,n+1))),('uniform',[1]*n),('random',[rng.randrange(100000) for _ in range(n)]),('comb',[10**6-i if i%2==0 else rng.randrange(2000) for i in range(n)])]:
            st={}
            t=perf_counter()
            ans=solve(a,3,stats=st,use_valley=False)
            elapsed=perf_counter()-t
            if n<=1001:
                assert ans==exact(a,3,True)
            if tag=='uniform':
                d,p=0,1
                while p*3<=n:
                    p*=3
                    d+=1
                assert ans==d*n+3*((n-p)//2)
            if tag=='ascending':
                import heapq
                b=a[:]
                expected=0
                while len(b)>1:
                    s=sum(heapq.heappop(b) for _ in range(3))
                    expected+=s
                    heapq.heappush(b,s)
                assert ans==expected
            print(tag,n,ans,f'{elapsed:.6f}',st['outer_batches'],st['batch_rows'],st['prefix_budget'],flush=True)
if __name__=='__main__':
    main()
