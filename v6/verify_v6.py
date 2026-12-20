"""Exhaustive / random / branch-oriented comparisons. Use without python -O."""
import sys
from itertools import product
from random import Random
from collections import Counter
from reference import intervals,interval_table,exact
from kary_v6 import solve

def main():
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    rng=Random(20612)
    totals=Counter()
    counters=Counter()
    def test(a,k,label,internal=False,wide=False):
        if wide:
            ref=exact(a,k,True)
        else:
            d,p=intervals(a,k)
            ref=d[0][len(a)] if (len(a)-1)%(k-1)==0 else -1
        if internal:
            assert not wide
            assert exact(a,k,True)==ref
        def check(v,n,T,left):
            A=interval_table(d,p,v-left,n,k,len(T[0])-1)
            for s,row in enumerate(T):
                if row!=A[s]:
                    m=next(i for i in range(len(row)) if row[i]!=A[s][i])
                    raise AssertionError((k,a,v,n,s,m,row[m],A[s][m]))
                totals['cells']+=len(row)
            totals['prefixes']+=1
        st={}
        ans=solve(a,k,stats=st,audit=check if internal else None,use_valley=False)
        if ans!=ref:
            raise AssertionError((k,a,ans,ref))
        st_fast={}
        if (len(a)-1)%(k-1)==0 and len(a)>1:
            from kary_v6 import valley_cost
            if valley_cost(a,k) is not None:
                assert solve(a,k,stats=st_fast)==ref and st_fast['valley']==1
                totals['valley_crosscheck']+=1
        totals[label]+=1
        totals['all']+=1
        totals['max_n']=max(totals['max_n'],len(a))
        assert st['max_Q']<=k*k
        if k==3:
            totals['max_Q_ternary']=max(totals['max_Q_ternary'],st['max_Q'])
        totals['max_Q']=max(totals['max_Q'],st.pop('max_Q'))
        counters.update(st)
    for k,last,alphabet in [(3,9,[0,1,4]),(4,7,[0,1,4]),(5,9,[0,4]),(6,6,[0,1,4])]:
        for n in range(1,last+1,k-1):
            for a in product(alphabet,repeat=n):
                test(a,k,'exhaustive')
        print('exhaustive through',k,dict(totals),flush=True)
    for k in range(3,10):
        for trial in range(85):
            n=1+rng.randint(1,84//(k-1))*(k-1)
            a=[rng.getrandbits(rng.choice([0,1,4,12,40,80,1536])) if trial%2==0 else rng.randrange(10) for _ in range(n)]
            if trial%5==0:
                a.sort()
            if trial%7==0:
                a[::2]=list(range(99999,99999-len(a[::2]),-1))
            test(a,k,'random',trial<8)
        test([1,2],k,'infeasible')
        print('random through',k,dict(totals),flush=True)
    for k in [3,4,5,6]:
        h=k-1
        for n0 in [98,165,283]:
            n=1+(n0//h)*h
            cases=[[1]*n,[0]*n,list(range(n)),[1<<i for i in range(n)],
                   [max(1,(n-i)**13) for i in range(n)],
                   [3**(n-i//2) if i%2==0 else 1 for i in range(n)],
                   [(100000-i if i%3==0 else rng.randrange(1,50)) for i in range(n)],
                   [10**(n-i) for i in range(n//5)]+[2]*(n-n//5)]
            # Mixture of alternating left/right heavy edges with ties
            for rate in (1,3,8,27):
                arr=[]
                for i in range(n):
                    z=i//rate+1
                    if rng.randrange(2):
                        arr.append(z)
                    else:
                        arr.insert(0,z)
                cases.append(arr)
            for j,a in enumerate(cases):
                test(a,k,'adversarial',n0==98 and j in (0,1,3,8))
        print('adversarial through',k,dict(totals),dict(counters),flush=True)
    for k in (3,4,5):
        h=k-1
        n=1+(620//h)*h
        for a in ([1]*n,[0]*n,[(n-i)**9 for i in range(n)]):
            test(a,k,'window',wide=True)
    print('PASS',dict(totals),dict(counters),flush=True)
    assert totals['max_Q_ternary']==9 and counters['forced'] and counters['interpolated'] and counters['outer_batches']

if __name__=='__main__':
    main()
