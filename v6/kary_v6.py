"""V6: ordered full k-ary merge costs. Nonnegative integers, fixed k>=3.

Self-contained. Public entry point solve(weights,k). The proof and the cost
model are in the accompanying V6 manuscript. The low-row updates below are
adapted from the V4 code; no external Python dependencies are needed.
"""
from __future__ import annotations
from collections import defaultdict
from itertools import product
from math import inf as INF
import sys

def get(F, s: int, m: int):
    return F[s][m] if 0 <= m < len(F[s]) else INF


def convolution(A, B, adj: int, C, top: int, h: int) -> None:
    """Min-plus convolution of step-h discrete convex lists, shifted by +1 root."""
    i = next((x for x in range(min(h + 1, len(A))) if A[x] < INF), None)
    j = next((x for x in range(min(h + 1, len(B))) if B[x] < INF), None)
    if i is None or j is None:
        return
    while i + j + 1 <= top:
        idx = i + j + 1
        val = A[i] + B[j] + adj
        if val < C[idx]:
            C[idx] = val
        da = A[i + h] - A[i] if i + h < len(A) and A[i+h]!=INF else INF
        db = B[j + h] - B[j] if j + h < len(B) and B[j+h]!=INF else INF
        if da == db == INF:
            break
        if da <= db:
            i += h
        else:
            j += h


def finish(C, A, B, w: int, W: int, top: int, k: int, LR, max_a: int | None = None) -> None:
    """Directly fill m = 0..top via step-(k-1) convex merge and local expansion (a)."""
    h = k - 1
    for s, (l, r) in enumerate(LR):
        D = C[s]
        convolution(A[k * l], B[r], 0, D, top, h)
        for t in range(k):
            convolution(A[k * l + t], B[k * (h - t) + r], w, D, top, h)
        for t in range(l):
            c = get(A, k * t, 0)
            if c < INF:
                row = B[k * (l - 1 - t) + r]
                base = c + w
                for m in range(1, min(top + 1, len(row))):
                    rv = row[m]
                    if rv != INF:
                        v = base + rv
                        if v < D[m]:
                            D[m] = v
        for t in range(r):
            c = get(B, r - 1 - t, 0)
            if c < INF:
                row = A[k * l + t]
                base = c + w
                for m in range(1, min(top + 1, len(row))):
                    rv = row[m]
                    if rv != INF:
                        v = base + rv
                        if v < D[m]:
                            D[m] = v
    # By Lemma 2 (High.lean: skip_up), Case (a) is never needed for m > R[v].
    C0 = C[0]
    lim_c0 = len(C0)
    top_a = top if max_a is None or max_a > top else max_a
    for m in range(top_a, -1, -1):
        km = k * m
        for s, (l, r) in enumerate(LR):
            lr = l + r
            if m + lr:
                idx = km + lr
                if idx < lim_c0:
                    value = C0[idx]
                    if value != INF:
                        v = W + value
                        if v < C[s][m]:
                            C[s][m] = v


def transitions(side, right: bool, w: int, k: int, LR):
    """(dest_state, decrement d, extra_cost) transitions on a large-m heavy step."""
    h = k - 1
    for s, (l, r) in enumerate(LR):
        E = []

        def add(i, j, d, cost):
            if cost < INF:
                E.append((k * i + j, d, cost))

        # (b) pivot is depth-0 root (t=-1) and (c) pivot is direct child with u=t, v=h-t
        for t in range(-1, k):
            u, v, x = (0, 0, 0) if t < 0 else (t, h - t, w)
            for m_side, cost in enumerate(side[k * l + u if right else k * v + r]):
                if cost==INF:
                    continue
                if right:
                    add(v, r, m_side + 1, cost + x)
                else:
                    add(l, u, m_side + 1, cost + x)
        # (d)/(e) pivot in depth-1 boundary slots with heavy child carrying m
        if right:
            for t in range(l):
                value=get(side, k * t, 0)
                if value!=INF:
                    add(l - t - 1,r,0,value+w)
        else:
            for t in range(r):
                value=get(side, r - t - 1, 0)
                if value!=INF:
                    add(l,t,0,value+w)
        yield E


def lower(points, stride):
    """Integer bucket order (with small-list fast path), then strict lower hull."""
    n = len(points)
    if n <= 1:
        return points
    if n == 2:
        p0, p1 = points[0], points[1]
        if p0[0] == p1[0]:
            return [p0] if p0[1] <= p1[1] else [p1]
        return [p0, p1] if p0[0] < p1[0] else [p1, p0]
    if n <= 12:
        pts = sorted(points)
        H = []
        prev_x = None
        for x, c in pts:
            if x == prev_x:
                continue
            prev_x = x
            while len(H) >= 2:
                a, b = H[-2]
                u, v = H[-1]
                if (v - b) * (x - u) < (c - v) * (u - a):
                    break
                H.pop()
            H.append((x, c))
        return H
    lo = hi = points[0][0]
    for x, _ in points:
        if x < lo:
            lo = x
        elif x > hi:
            hi = x
    span = (hi - lo) // stride + 1
    H = []
    bucket = [INF] * span
    for x, c in points:
        j = (x - lo) // stride
        if c < bucket[j]:
            bucket[j] = c
    for j, c in enumerate(bucket):
        if c == INF:
            continue
        x = lo + stride * j
        while len(H) >= 2:
            a, b = H[-2]
            u, v = H[-1]
            if (v - b) * (x - u) < (c - v) * (u - a):
                break
            H.pop()
        H.append((x, c))
    return H


def mink_extend(A, B, factor, out):
    """Append sorted lower boundary of (factor*xA + xB, costA + costB) into out."""
    nA = len(A)
    nB = len(B)
    if nA == 1:
        fx, c = factor * A[0][0], A[0][1]
        if nB == 1:
            out.append((fx + B[0][0], c + B[0][1]))
        else:
            out.extend((fx + y, c + d) for y, d in B)
        return
    if nB == 1:
        y, d = B[0]
        if factor == 1:
            out.extend((x + y, c + d) for x, c in A)
        else:
            out.extend((factor * x + y, c + d) for x, c in A)
        return
    i = j = 0
    endA = nA - 1
    endB = nB - 1
    x, c = A[0]
    y, d = B[0]
    append = out.append
    while True:
        append((factor * x + y, c + d))
        if i == endA:
            if j == endB:
                return
            j += 1
            y, d = B[j]
        elif j == endB:
            i += 1
            x, c = A[i]
        else:
            nx, nc = A[i + 1]
            ny, nd = B[j + 1]
            if (nc - c) * (ny - y) <= (nd - d) * (nx - x) * factor:
                i += 1
                x, c = nx, nc
            else:
                j += 1
                y, d = ny, nd


def mink_batch_into(A, B, Q, out, D, max_y, first, h):
    """Minkowski sum of reflected A (reversed, negated x) with strict hull B, dividing x by Q."""
    nA = len(A)
    nB = len(B)
    append = out.append
    if Q == 1:
        if nA == 1:
            delta, c = A[0]
            for y, d in B:
                q = y - delta
                cd = c + d
                assert cd != INF and D < q <= max_y and (q - first) % h == 0
                append((q, cd))
            return
        if nB == 1:
            y, d = B[0]
            for i in range(nA - 1, -1, -1):
                delta, c = A[i]
                q = y - delta
                cd = c + d
                assert cd != INF and D < q <= max_y and (q - first) % h == 0
                append((q, cd))
            return
        i = nA - 1
        j = 0
        endB = nB - 1
        dx, c = A[i]
        x = -dx
        y, d = B[0]
        while True:
            q = x + y
            cd = c + d
            assert cd != INF and D < q <= max_y and (q - first) % h == 0
            append((q, cd))
            if i == 0:
                if j == endB:
                    return
                j += 1
                y, d = B[j]
            elif j == endB:
                i -= 1
                dx, c = A[i]
                x = -dx
            else:
                ndx, nc = A[i - 1]
                nx = -ndx
                ny, nd = B[j + 1]
                if (nc - c) * (ny - y) <= (nd - d) * (nx - x):
                    i -= 1
                    x, c = nx, nc
                else:
                    j += 1
                    y, d = ny, nd
    if nA == 1:
        delta, c = A[0]
        for y, d in B:
            z = y - delta
            assert z % Q == 0 and c + d != INF
            q = z // Q
            assert D < q <= max_y and (q - first) % h == 0
            append((q, c + d))
        return
    if nB == 1:
        y, d = B[0]
        for i in range(nA - 1, -1, -1):
            delta, c = A[i]
            z = y - delta
            assert z % Q == 0 and c + d != INF
            q = z // Q
            assert D < q <= max_y and (q - first) % h == 0
            append((q, c + d))
        return
    i = nA - 1
    j = 0
    endB = nB - 1
    dx, c = A[i]
    x = -dx
    y, d = B[0]
    while True:
        z = x + y
        assert z % Q == 0 and c + d != INF
        q = z // Q
        assert D < q <= max_y and (q - first) % h == 0
        append((q, c + d))
        if i == 0:
            if j == endB:
                return
            j += 1
            y, d = B[j]
        elif j == endB:
            i -= 1
            dx, c = A[i]
            x = -dx
        else:
            ndx, nc = A[i - 1]
            nx = -ndx
            ny, nd = B[j + 1]
            if (nc - c) * (ny - y) <= (nd - d) * (nx - x):
                i -= 1
                x, c = nx, nc
            else:
                j += 1
                y, d = ny, nd


def packed(groups,modulus):
    return [[(u,q,lower(P,modulus)) for (u,q,_),P in row.items()] for row in groups]


def leaf_map(edges,W,k,LR,limit):
    modulus=limit*(k-1)
    groups=[defaultdict(list) for _ in LR]
    for s,(l,r) in enumerate(LR):
        q=1
        extra=shift=0
        gs=groups[s]
        while q<=limit:
            for u,d,c in edges[s if q==1 else 0]:
                x=shift-d
                gs[u,q,x%modulus].append((x,extra+c))
            shift=l+r if q==1 else k*shift
            q*=k
            extra+=W
    return packed(groups,modulus)


def compose(A,B,limit,h):
    modulus=limit*h
    groups=[defaultdict(list) for _ in A]
    for s,row in enumerate(A):
        gs=groups[s]
        for t,q,P in row:
            p0x=P[0][0]
            lenP=len(P)
            p0c=P[0][1]
            for u,b,Q in B[t]:
                qb=q*b
                if qb<=limit:
                    key=(u,qb,(b*p0x+Q[0][0])%modulus)
                    if lenP==1 and len(Q)==1:
                        gs[key].append((b*p0x+Q[0][0],p0c+Q[0][1]))
                    else:
                        mink_extend(P,Q,b,gs[key])
    return packed(groups,modulus)


def pure(A,h):
    """At outer levels only multiplier 1 is needed."""
    groups=[defaultdict(list) for _ in A]
    for s,row in enumerate(A):
        gs=groups[s]
        for u,q,P in row:
            if q==1:
                gs[u,1,P[0][0]%h].extend(P)
    return packed(groups,h)


def batch(P,bottom,Nz,Nv,D,start,end,k,LR,output,stats):
    """Recover a whole interval of integer rows by Minkowski sums and interpolation."""
    if start>end:
        return
    h=k-1
    assert start>2*D+2
    samples={}
    for s,(l,r) in enumerate(LR):
        max_y=Nv-l-r
        hi=min(max_y,end)
        first=start+(max_y-start)%h
        if first>hi:
            continue
        # Coalesce multiple mod-(limit*h) buckets that share the same (u, Q, residue mod Q*h)
        # into one lower hull BEFORE Minkowski summation with the large terminal hull B.
        coalesced={}
        for u,Q,A in P[s]:
            a,b=LR[u]
            step=Q*h
            residue=(Q*first+A[0][0])%step
            if (Nz-a-b-residue)%h:
                continue
            key=u,Q,residue
            prev=coalesced.get(key)
            if prev is None:
                coalesced[key]=A
            elif isinstance(prev,tuple):
                prev[0].extend(A)
            else:
                buf=list(prev)
                buf.extend(A)
                coalesced[key]=(buf,)
        points=[]
        for key,A_obj in coalesced.items():
            u,Q,residue=key
            step=Q*h
            B=samples.get(key)
            if B is None:
                # Compress sorted convex terminal samples to their strict lower hull once
                # per (u, Q, residue); exactness is proved in Lean 4 (Summary.batchTable_exact).
                a,b=LR[u]
                row=bottom[u]
                lo=Q*(start-D)
                cap=min(Nz-a-b,len(row)-1,end)
                x0=lo+(residue-lo)%step
                H_b=[]
                for x in range(x0,cap+1,step):
                    c=row[x]
                    if c==INF:
                        continue
                    while len(H_b)>=2:
                        a0,b0=H_b[-2]
                        u0,v0=H_b[-1]
                        if (v0-b0)*(x-u0)<(c-v0)*(u0-a0):
                            break
                        H_b.pop()
                    H_b.append((x,c))
                B=samples[key]=H_b
            if not B:
                continue
            A=lower(A_obj[0],step) if isinstance(A_obj,tuple) else A_obj
            if Q>stats['max_Q']:
                stats['max_Q']=Q
            # Every pair is a certificate at y=(x-delta)/Q. Keep the
            # lower boundary; nonvertices are recovered in one linear scan.
            mink_batch_into(A,B,Q,points,D,max_y,first,h)
        H=lower(points,h)
        last=hi-(hi-first)%h
        assert H and H[0][0]<=first<=last<=H[-1][0]
        pos=0
        out_s=output[s]
        interpolated=0
        batch_rows=0
        for m in range(first,hi+1,h):
            while H[pos][0]<m:
                pos+=1
            x,c=H[pos]
            if x==m:
                out_s[m]=c
            else:
                z,d=H[pos-1]
                value,rem=divmod((m-z)*c+(x-m)*d,x-z)
                assert rem==0
                out_s[m]=value
                interpolated+=1
            batch_rows+=1
        stats['interpolated']+=interpolated
        stats['batch_rows']+=batch_rows


def split3(prefix,i,j):
    """Weighted middle item, with left and right residual intervals."""
    target=prefix[i]+(prefix[j]-prefix[i]-1)//2
    t=i
    while prefix[t+1]<=target:
        t+=1
    return ([(i,t)] if i<t else [])+[(t,t+1)]+([(t+1,j)] if t+1<j else [])


class Chain:
    def __init__(self,head,F,data):
        self.a,self.L,self.R,self.N,self.W,self.mass,self.H,self.J,self.k,self.LR,self.stats,self.audit=data
        self.F=F
        self.h=self.k-1
        self.v=[head]
        while self.v[-1]!=len(self.a):
            self.v.append(self.H[self.v[-1]])
        self.d=[self.N[head]-self.N[x] for x in self.v]
        self.cuts=[0]
        self.weights=[0]
        self.peaks=[]
        i=0
        while i+1<len(self.v):
            r=self.mass[self.v[i]]
            j=i
            while j+1<len(self.v) and self.mass[self.v[j]]<=2*r and 8*self.k*(self.d[j+1]-self.d[i])<=r:
                j+=1
            if j==i:
                j+=1
            if j>i+1:
                self.stats['chunks']+=1
            peak=max(self.mass[self.v[t]] for t in range(i,j))
            self.peaks.append(peak)
            b=max(self.d[j]-self.d[i],(peak+8*self.k-1)//(8*self.k))
            self.weights.append(self.weights[-1]+b)
            self.cuts.append(j)
            i=j

    def summary(self,i,j,limit):
        self.stats['inner_work']+=self.d[j]-self.d[i]
        if i+1==j:
            v=self.v[i]
            edges=list(transitions(self.F[self.J[v]],self.H[v]==self.R[v],self.a[v],self.k,self.LR))
            return leaf_map(edges,self.W[v],self.k,self.LR,limit)
        P=None
        for l,r in split3(self.d,i,j):
            A=self.summary(l,r,limit)
            P=A if P is None else compose(P,A,limit,self.h)
        return P

    def evaluate(self,left,right,M,bottom,export):
        # Input: F at the lower endpoint through min(M,Nz).
        # Return: prefix through min(M,Nv) and optional Q=1 transfer.
        i,j=self.cuts[left],self.cuts[right]
        v,z=self.v[i],self.v[j]
        n=self.N[v]
        M=min(M,n)
        D=self.d[j]-self.d[i]
        b=self.weights[right]-self.weights[left]
        k,h=self.k,self.h
        U=2*D+k*max(self.peaks[left:right])+2*h
        assert M>=min(n,U)
        assert len(bottom[0])>min(M,self.N[z])
        self.stats['outer_work']+=b
        self.stats['prefix_budget']+=M+1

        if left+1==right:
            C=[[INF]*(M+1) for _ in self.LR]
            if j==i+1:
                light=self.F[self.J[v]]
                A,B=(light,bottom) if self.H[v]==self.R[v] else (bottom,light)
                finish(C,A,B,self.a[v],self.W[v],M,k,self.LR,self.mass[v])
                P=self.summary(i,j,1) if export else None
            else:
                T=(self.mass[v]-2*h+k-1)//k
                assert T>=8*D-1
                limit=1
                while limit<k**2 and limit*k*(T-D)<=min(self.N[z],M):
                    limit*=k
                P=self.summary(i,j,limit)
                batch(P,bottom,self.N[z],n,D,T,M,k,self.LR,C,self.stats)
                for m in range(T-1,-1,-1):
                    for s,(l,r) in enumerate(self.LR):
                        if 1<=m+l+r<=n and (n-m-l-r)%h==0:
                            target=k*m+l+r
                            assert target<=M and C[0][target]!=INF
                            C[s][m]=self.W[v]+C[0][target]
                            self.stats['forced']+=1
                P=pure(P,h) if export else None
        else:
            # Right-to-left: consume the child's table immediately.
            C=bottom
            P=None
            need=export or M>U
            for p,q in reversed(split3(self.weights,left,right)):
                C,A=self.evaluate(p,q,min(U,n),C,need)
                if need:
                    P=A if P is None else compose(A,P,1,h)
            if M>U:
                self.stats['outer_batches']+=1
                for row in C:
                    row.extend([INF]*(M-U))
                batch(P,bottom,self.N[z],n,D,U+1,M,k,self.LR,C,self.stats)
            if not export:
                P=None
        if self.audit:
            self.audit(v,n,C,self.N[self.L[v]])
        return C,P


def valley_cost(a,k):
    """Cost of a weakly V-shaped sequence, or None if it has another peak.

    Ties are resolved by extending the current contiguous valley. The two
    input arms and the queue of newly merged nodes are all nondecreasing.
    """
    n=len(a)
    j=0
    while j+1<n and a[j+1]<=a[j]:
        j+=1
    if any(a[i]>a[i+1] for i in range(j,n-1)):
        return None
    left,right=j,j+1
    queue=[]
    front=answer=0
    for _ in range((n-1)//(k-1)):
        merged=0
        for _ in range(k):
            x=a[left] if left>=0 else INF
            y=a[right] if right<n else INF
            z=queue[front] if front<len(queue) else INF
            if x<=y and x<=z:
                merged+=x
                left-=1
            elif y<=z:
                merged+=y
                right+=1
            else:
                merged+=z
                front+=1
        queue.append(merged)
        answer+=merged
    return answer


def solve(weights,k=3,*,audit=None,stats=None,use_valley=True):
    """Optimal full k-way adjacent merge cost. Infeasible length gives -1."""
    a=list(weights)
    n=len(a)
    if n==0 or not isinstance(k,int) or k<3 or any(not isinstance(w,int) or w<0 for w in a):
        raise ValueError('nonempty nonnegative integer weights and integer k >= 3 required')
    if stats is None:
        stats={}
    stats.update(chains=0,outer_batches=0,chunks=0,batch_rows=0,forced=0,interpolated=0,
                 max_Q=0,inner_work=0,outer_work=0,prefix_budget=0)
    stats["valley"]=0
    if n==1:
        return 0
    if (n-1)%(k-1):
        return -1
    if use_valley and audit is None:
        result=valley_cost(a,k)
        if result is not None:
            stats["valley"]=1
            return result
    return evaluate_all(a,k,stats,audit)


def evaluate_all(a,k,stats,audit=None,*,keep=False):
    """When tracing, retain the computed prefixes indexed by their top node."""
    n=len(a)
    LR=list(product(range(k),repeat=2))
    left,right,stack=[n]*n,[n]*n,[]
    for i,w in enumerate(a):
        while stack and a[stack[-1]]<w:
            left[i]=stack.pop()
        if stack:
            right[stack[-1]]=i
        stack.append(i)
    root=stack[0]
    order=[root]
    for v in order:
        order.extend(u for u in (left[v],right[v]) if u!=n)
    N,W,R=[0]*(n+1),[0]*(n+1),[0]*(n+1)
    H,J=[n]*n,[n]*n
    for v in reversed(order):
        i,j=left[v],right[v]
        N[v]=N[i]+N[j]+1
        W[v]=W[i]+W[j]+a[v]
        R[v]=W[v]//a[v] if a[v] else 1
        H[v],J[v]=(i,j) if N[i]>=N[j] else (j,i)
    F=[None]*n+[[[0]]+[[INF] for _ in range(k*k-1)]]
    data=a,left,right,N,W,R,H,J,k,LR,stats,audit
    if keep:
        def save(v,size,table,left_size):
            F[v]=table
        data=(*data[:-1],save)
    for head in reversed([root]+[J[v] for v in order if J[v]!=n]):
        stats['chains']+=1
        chain=Chain(head,F,data)
        F[head],_=chain.evaluate(0,len(chain.cuts)-1,N[head],F[n],False)
        if not keep:
            for v in chain.v[:-1]:
                if J[v]!=n:
                    F[J[v]]=None
    if keep:
        return root,F,data
    return F[root][0][1]


if __name__=='__main__':
    print(solve([int(x) for x in sys.stdin.read().split()],int(sys.argv[1]) if len(sys.argv)>1 else 3))
