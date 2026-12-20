"""Recover one optimal ordered tree by retracing exact costs on short row bands."""

from collections import Counter
from typing import NamedTuple

from .kary_v6 import INF, Chain, compose, evaluate_all, lower, mink_batch_into, split3


class Plan(NamedTuple):
    cost: int
    depths: list[int]
    merges: list[tuple[int, int]]  # original 0-based half-open intervals, postorder


class Row(NamedTuple):
    state: int
    m: int
    depth: int
    cost: int


class Bands:
    """At most three arithmetic progressions, one per possible multiplier."""

    def __init__(self, h):
        self.h = h
        self.parts = []

    def get(self, m):
        for start, costs in self.parts:
            i, rem = divmod(m-start, self.h)
            if not rem and 0 <= i < len(costs):
                return costs[i]
        return INF


def value(table, state, m):
    row = table[state]
    if isinstance(row, Bands):
        return row.get(m)
    return row[m] if m < len(row) else INF


def intervals(depths, k):
    """Combine adjacent sibling roots as soon as the kth child arrives."""
    stack = []
    for end, level in enumerate(depths, 1):
        start = end - 1
        while len(stack) >= k-1 and stack[1-k][1] == level:
            start = stack[1-k][0]
            assert level > 0 and all(d == level for _, d in stack[1-k:])
            del stack[1-k:]
            yield start, end
            level -= 1
        stack.append((start, level))
    assert stack == [(0, 0)]


class Segment(NamedTuple):
    i: int
    j: int
    summary: list
    left: object = None
    right: object = None


class Trace(Chain):
    def tree(self, i, j, limit):
        if i+1 == j:
            return Segment(i, j, self.summary(i, j, limit))
        parts = iter(split3(self.d, i, j))
        node = self.tree(*next(parts), limit)
        for a, b in parts:
            right = self.tree(a, b, limit)
            node = Segment(i, b, compose(node.summary, right.summary, limit, self.h),
                           node, right)
        return node

    def band(self, seg, lo, hi, limit, bottom, rows):
        """Write only reachable rows. All point coordinates refer to original counts."""
        h = self.h
        D = self.d[seg.j] - self.d[seg.i]
        n = self.N[self.v[seg.i]]
        nz = self.N[self.v[seg.j]]
        samples = {}
        for s, (l, r) in enumerate(self.LR):
            first = lo + (n-l-r-lo) % h
            last = min(n-l-r, hi, self.ceiling)
            if first > last:
                continue
            points = []
            for u, Q, A in seg.summary[s]:
                if Q > limit:
                    continue
                step = Q*h
                residue = (Q*first + A[0][0]) % step
                key = u, Q, residue
                if key not in samples:
                    start = Q*(lo-D)
                    stop = min(nz, self.ceiling, Q*hi + 2*(Q-1))
                    start += (residue-start) % step
                    pts = []
                    for x in range(start, stop+1, step):
                        c = value(bottom, u, x)
                        if c != INF:
                            pts.append((x, c))
                    samples[key] = lower(pts, step)
                B = samples[key]
                if B:
                    mink_batch_into(A, B, Q, points, D, n-l-r, first, h)
            hull = lower(points, h)
            costs = []
            rows[s].parts.append((first, costs))
            pos = 0
            for m in range(first, last+1, h):
                while hull[pos][0] < m:
                    pos += 1
                x, c = hull[pos]
                if x != m:
                    y, d = hull[pos-1]
                    c, rem = divmod((m-y)*c + (x-m)*d, x-y)
                    assert rem == 0
                costs.append(c)

    def down(self, v, row):
        """Enumerate (b)–(e), scanning the light child in (b),(c)."""
        k = self.k
        l, r = self.LR[row.state]
        m = row.m
        light = self.J[v]
        right = self.H[v] == self.R[v]
        for t in range(-1, k):
            u, w = (0, 0) if t == -1 else (t, k-1-t)
            for x in range(min(m, self.N[light]+1)):
                i, j = (x, m-1-x) if right else (m-1-x, x)
                yield k*l+u, i, k*w+r, j, int(t >= 0)
        for t in range(l):
            yield k*t, 0, k*(l-1-t)+r, m, 1
        for t in range(r):
            yield k*l+t, m, r-1-t, 0, 1

    def step(self, v, row, bottom):
        light = self.J[v]
        right = self.H[v] == self.R[v]
        for a, i, b, j, extra in self.down(v, row):
            if not right:
                a, i, b, j = b, j, a, i
            c = value(self.F[light], a, i)
            if c == INF:
                continue
            d = value(bottom, b, j)
            if d != INF and c+d+extra*self.a[v] == row.cost:
                self.depths[v] = row.depth+extra
                if self.N[light]:
                    self.pending.append((light, Row(a, i, row.depth, c)))
                return Row(b, j, row.depth, d)
        return None

    def expand(self, v, row):
        l, r = self.LR[row.state]
        return Row(0, self.k*row.m+l+r, row.depth+1, row.cost-self.W[v])

    def high(self, seg, row, limit, bottom):
        if seg.left is None:
            v = self.v[seg.i]
            while True:
                dest = self.step(v, row, bottom)
                if dest is not None:
                    return dest
                assert limit >= self.k and row.m <= self.mass[v]
                row = self.expand(v, row)
                limit //= self.k
        left, right = seg.left, seg.right
        loss = self.d[left.j] - self.d[left.i]
        mid = [Bands(self.h) for _ in self.LR]
        q = 1
        while q <= limit:
            self.band(right, q*(row.m-loss), q*row.m+2*(q-1), limit//q, bottom, mid)
            q *= self.k
        dest = self.high(left, row, limit, mid)
        used = self.k**(dest.depth-row.depth)
        return self.high(right, dest, limit//used, bottom)

    def trace(self, a, b, row):
        i, j = self.cuts[a], self.cuts[b]
        v = self.v[i]
        bottom = self.F[self.v[j]]
        k, h = self.k, self.h
        if a+1 < b:
            U = 2*(self.d[j]-self.d[i]) + k*max(self.peaks[a:b]) + 2*h
            if row.m <= U:
                for x, y in split3(self.weights, a, b):
                    row = self.trace(x, y, row)
                return row
            self.ceiling = row.m
            return self.high(self.tree(i, j, 1), row, 1, bottom)
        if i+1 == j:
            while True:
                if row.m:
                    result = self.step(v, row, bottom)
                    if result is not None:
                        return result
                assert row.m <= self.mass[v] and row.m <= self.N[v]
                row = self.expand(v, row)
        T = (self.mass[v]-2*h+k-1)//k
        while row.m < T:
            row = self.expand(v, row)
        self.ceiling = max(row.m, k*self.peaks[a]+2*h)
        return self.high(self.tree(i, j, k*k), row, k*k, bottom)


def reconstruct(weights, k=3):
    """Return Plan(cost, depths, merges), or None for an infeasible length."""
    a = list(weights)
    n = len(a)
    if not n or not isinstance(k, int) or k < 3 or any(not isinstance(x, int) or x < 0 for x in a):
        raise ValueError('nonempty nonnegative integer weights and integer k >= 3 required')
    if (n-1) % (k-1):
        return None
    root, tables, data = evaluate_all(a, k, Counter(), keep=True)
    cost = tables[root][0][1]
    depths = [-1]*n
    pending = [(root, Row(0, 1, 0, cost))]
    while pending:
        head, row = pending.pop()
        chain = Trace(head, tables, data)
        chain.pending, chain.depths = pending, depths
        end = chain.trace(0, len(chain.cuts)-1, row)
        assert end.state == end.m == end.cost == 0
    return Plan(cost, depths, list(intervals(depths, k)))
