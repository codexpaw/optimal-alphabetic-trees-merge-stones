"""Validate the optional linear fast path and time it separately."""
from kary_v6 import solve
from reference import exact
import heapq
from time import perf_counter
from statistics import median
from random import Random

def huffman(a,k):
    b=a[:]
    heapq.heapify(b)
    total=0
    while len(b)>1:
        s=sum(heapq.heappop(b) for _ in range(k))
        heapq.heappush(b,s)
        total+=s
    return total

def run():
    rng=Random(8642)
    trials=0
    for k in range(3,11):
        for _ in range(80):
            n=1+(k-1)*rng.randint(1,80//(k-1))
            j=rng.randrange(n)
            a=sorted([rng.randrange(13) for _ in range(j)],reverse=True)+[0]+sorted(rng.randrange(13) for _ in range(n-1-j))
            st={}
            assert solve(a,k,stats=st)==exact(a,k)==huffman(a,k)
            assert st['valley']==1
            trials+=1
    print('PASS valley vs cubic and ordinary Huffman:',trials)
    for n in [101,8001,100001]:
        for name,a in [('ascending',list(range(1,n+1))),('uniform',[1]*n),('V',[abs(i-n//3)//3 for i in range(n)])]:
            ref=huffman(a,3)
            runs=[]
            for _ in range(5):
                t=perf_counter()
                result=solve(a)
                runs.append(perf_counter()-t)
                assert result==ref
            print(name,n,result,f'{median(runs):.7f}',flush=True)
if __name__=='__main__':
    run()
