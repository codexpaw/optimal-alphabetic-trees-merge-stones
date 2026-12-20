"""Pressure the grouped paths, not just the monotone special case."""
from collections import Counter,deque
from random import Random
from kary_v6 import solve
from reference import exact

def stress():
    rng=Random(4041)
    counts=Counter()
    stats=Counter()
    for k in [3,4,5,6,7]:
        h=k-1
        for exponent in [1,2,4,8,16,32,64]:
            for mode in range(3):
                n=1+(rng.randrange(330,734)//h)*h
                arm=deque()
                while len(arm)<n:
                    i=len(arm)+1
                    add=arm.append if rng.getrandbits(1) else arm.appendleft
                    w=i**exponent
                    add(w)
                    if mode>=1:
                        for _ in range(min(rng.choice([0,0,1,2,3]),n-len(arm))):
                            add(rng.choice([0,1,w//8,w//3]))
                    if mode==2 and len(arm)<n and rng.randrange(12)==0:
                        for _ in range(min(rng.randrange(2,33),n-len(arm))):
                            add(0)
                a=list(arm)
                ref=exact(a,k,windows=True)
                st={}
                cost=solve(a,k,stats=st,use_valley=False)
                assert cost==ref,(k,n,exponent,mode,cost,ref)
                counts['total']+=1
                counts['both']+=int(st['chunks']>0 and st['outer_batches']>0)
                counts['left_right_with_light']+=int(mode>0)
                counts['max_q']=max(counts['max_q'],st.pop('max_Q'))
                counts['max_n']=max(counts['max_n'],n)
                stats.update(st)
        print('passed through k',k,dict(counts),dict(stats),flush=True)
    print('PASS',dict(counts),dict(stats))
if __name__=='__main__':
    stress()
