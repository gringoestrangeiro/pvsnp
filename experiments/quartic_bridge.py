"""Exact GF(3) closure for PCFoldBridge.lean, fixed degree four.
No search over colourings; no fallback; no degree increases.
A finite-instance checker, not a universal proof of FoldStep 4.
Input vertices are 0,...,n-1; edges are unordered, distinct, loop-free.
"""
from collections import Counter, deque
from itertools import combinations_with_replacement, combinations
import argparse
import json

DEGREE = 4

def normal(m):
    return tuple(v for v, e in sorted(Counter(m).items())
                 for _ in range(1 + (e - 1) % 2))

def multiply(p, q):
    out = {}
    for m, a in p.items():
        for t, b in q.items():
            k = normal(m + t)
            out[k] = (out.get(k, 0) + a*b) % 3
    return {k: c for k, c in out.items() if c}

def lin(u, v):
    if u == v:
        return {}
    return {(u,): 1, (v,): 2}

def edge(u, v):
    p = multiply(lin(u, v), lin(u, v))
    p[()] = (p.get((), 0) + 2) % 3
    return {k: c for k, c in p.items() if c}

class Closure4:
    def __init__(self, n, edges):
        self.n = n
        self.mons = [m for d in range(DEGREE + 1)
                     for m in combinations_with_replacement(range(n), d)
                     if max(Counter(m).values(), default=0) <= 2]
        self.index = {m: i for i, m in enumerate(self.mons)}
        self.low = sum(len(m) < DEGREE for m in self.mons)
        self.mul_index = [[self.index[normal(m + (v,))]
                           for m in self.mons[:self.low]] for v in range(n)]
        self.rows = {}
        self.queue = deque()
        self.multiplications = 0
        for u, v in edges:
            self.insert(*self.bits(edge(u, v)))
        while self.queue and not self.refuted:
            j = self.queue.popleft()
            a, b = self.rows[j]
            for v in range(n):
                self.insert(*self.times_var(a, b, v))
                self.multiplications += 1
                if self.refuted:
                    break

    def bits(self, p):
        a = b = 0
        for m, c in p.items():
            if c % 3 == 1: a |= 1 << self.index[m]
            if c % 3 == 2: b |= 1 << self.index[m]
        return a, b

    @staticmethod
    def add(a, b, x, y):
        return ((a & ~(x|y)) | (x & ~(a|b)) | (b & y),
                (b & ~(x|y)) | (y & ~(a|b)) | (a & x))

    def reduce(self, a, b):
        while a | b:
            j = (a|b).bit_length()-1
            if j not in self.rows:
                break
            x, y = self.rows[j]
            if (a >> j) & 1: x, y = y, x
            a, b = self.add(a, b, x, y)
        return a, b

    def insert(self, a, b):
        a, b = self.reduce(a, b)
        if not (a | b): return
        j = (a|b).bit_length()-1
        if (b >> j) & 1: a, b = b, a
        self.rows[j] = a, b
        if j < self.low: self.queue.append(j)

    def times_var(self, a, b, v):
        x = y = 0
        mi = self.mul_index[v]
        for mask, c in ((a, 1), (b, 2)):
            while mask:
                bit = mask & -mask
                mask ^= bit
                out = 1 << mi[bit.bit_length()-1]
                x, y = self.add(x, y, out if c == 1 else 0,
                                out if c == 2 else 0)
        return x, y

    @property
    def refuted(self):
        return 0 in self.rows

    def contains(self, p):
        # Validate degree even if 1 was derived. Multiples of 1 of degree
        # at most four are derivable by the same multiplication rules.
        assert all(m in self.index for m in p)
        return self.refuted or self.reduce(*self.bits(p)) == (0, 0)

    def verify_closed(self, edges):
        # An independent invariant check of the final span, for negative results.
        # If refuted, this method is not needed: the span can generate all lines.
        if self.refuted: return True
        assert all(self.reduce(*self.bits(edge(u,v))) == (0,0) for u,v in edges)
        for j, (a,b) in self.rows.items():
            assert (a|b).bit_length() == j+1 and (a >> j)&1 and not (a&b)
            if j < self.low:
                for v in range(self.n):
                    assert self.reduce(*self.times_var(a,b,v)) == (0,0)
        return True

def canon(n, edges):
    es = sorted(set(tuple(sorted(e)) for e in edges))
    assert all(0 <= u < v < n for u,v in es)
    return es

def tight4(n, edges):
    return all(Closure4(n, [g for g in edges if g != f]).contains(lin(*f))
               for f in edges)

def bridge_products(n, edges, x, y1, y2):
    es = canon(n, edges)
    a, b = tuple(sorted((x,y1))), tuple(sorted((x,y2)))
    assert len({x,y1,y2}) == 3 and tuple(sorted((y1,y2))) in es
    assert all(0 <= v < n for v in (x,y1,y2)) and a not in es and b not in es
    t1 = tight4(n, sorted(es+[a]))
    t2 = tight4(n, sorted(es+[b]))
    results = []
    for f in es:
        remaining = [g for g in es if g != f]
        S = Closure4(n, remaining)
        L = lin(*f)
        P1 = multiply(lin(x,y1), L)
        P2 = multiply(lin(x,y2), L)
        p1, p2 = S.contains(P1), S.contains(P2)
        if not (p1 and p2):
            S.verify_closed(remaining)
        results.append(dict(f=f, P1=p1, P2=p2, rank=len(S.rows)))
    return dict(degree=DEGREE, n=n, edges=len(es), triple=[x,y1,y2],
                child1_tight=t1, child2_tight=t2, eligible=t1 and t2,
                P1_pass=sum(r['P1'] for r in results),
                P2_pass=sum(r['P2'] for r in results), results=results)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph', nargs='?', help='JSON with n, edges, triple; default: K4 + isolated vertex')
    args = parser.parse_args()
    if args.graph:
        with open(args.graph) as f: g = json.load(f)
        result = bridge_products(g['n'], g['edges'], *g['triple'])
    else:
        result = bridge_products(5, list(combinations(range(4), 2)), 4, 0, 1)
    print(json.dumps(result, indent=2))
