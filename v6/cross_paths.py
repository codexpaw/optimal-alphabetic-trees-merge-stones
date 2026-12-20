"""Force both inner and outer batches in the same execution."""
from collections import Counter, deque
from random import Random
from reference import exact
from kary_v6 import solve

def run():
    rng=Random(712023)
    totals=Counter()
    for k in [3,4,5,6]:
        for p in range(6):
            a=deque([1]*(k*22+20))
            for i in range(k*k*8+28):
                put=a.append if (i+p//3)%2 else a.appendleft
                if p%3 and rng.randrange(4)==0:
                    put(rng.randrange(10))
                put(2**(i+15))
            while (len(a)-1)%(k-1):
                a.append(1)
            a=list(a)
            stats={}
            result=solve(a,k,use_valley=False,stats=stats)
            assert result==exact(a,k), (k,p,len(a))
            assert stats['outer_batches']>0 and stats['chunks']>0, (k,p,len(a),stats)
            totals['both']+=1
            totals['outer']+=stats['outer_batches']
            totals['inner']+=stats['chunks']
            totals['max_n']=max(totals['max_n'],len(a))
        print('k',k,dict(totals),flush=True)
    print('PASS',dict(totals))
if __name__=='__main__':
    run()
