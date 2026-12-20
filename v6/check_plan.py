"""Replay original intervals using a linked list of surviving adjacent piles."""
from itertools import product
from random import Random
from collections import deque

from .reconstruct import reconstruct
from .reference import exact


def check(a, k):
    n = len(a)
    plan = reconstruct(a, k)
    if (n-1) % (k-1):
        assert plan is None
        return
    assert len(plan.depths) == n and len(plan.merges) == (n-1)//(k-1)
    nxt = list(range(1, n+1))
    weight = list(a)
    diff = [0]*(n+1)
    cost = 0
    for i, j in plan.merges:
        assert 0 <= i < j <= n
        z, total = i, 0
        for _ in range(k):
            assert z < j and nxt[z] > z
            total += weight[z]
            old, z = z, nxt[z]
            nxt[old] = -1
        assert z == j
        nxt[i], weight[i] = j, total
        diff[i] += 1
        diff[j] -= 1
        cost += total
    assert nxt[0] == n and weight[0] == sum(a)
    d = 0
    for i, x in enumerate(plan.depths):
        d += diff[i]
        assert d == x
    assert cost == plan.cost == sum(w*d for w, d in zip(a, plan.depths))
    assert cost == exact(a, k, windows=n>245), (k, n, a[:12])


def cases():
    for k in range(3, 7):
        yield [1,2], k
        for n in range(1, 9, k-1):
            for a in product([0,1,4], repeat=n):
                yield a, k
    rng = Random(51023)
    for k in range(3, 9):
        for _ in range(20):
            n = 1 + (k-1)*rng.randrange(1, 140//(k-1)+1)
            yield [rng.getrandbits(rng.choice((0,4,12,1536))) for _ in range(n)], k
    for k in (3,4,5,6):
        for n0 in (119, 335, 621):
            n = 1+n0//(k-1)*(k-1)
            yield [1]*n, k
            yield [0]*n, k
            yield [i**9 for i in range(n)], k
            yield [10**6-i if i%2 == 0 else rng.randrange(2000) for i in range(n)], k
            a = deque([1]*(k*22+20))
            for i in range(n-len(a)):
                (a.append if i%2 else a.appendleft)(2**(i+15))
            while (len(a)-1)%(k-1):
                a.append(1)
            yield list(a), k


if __name__ == '__main__':
    for count, (a, k) in enumerate(cases(), 1):
        check(a, k)
    print('PASS', count, 'plans and infeasible lengths')
