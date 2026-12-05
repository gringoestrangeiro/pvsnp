"""Exact GF(3) closure for PCFoldBridge.lean, fixed degree four.
Original closure and bridge functions retained. SAT extension below uses
bounded greedy conditioning, with no recursive branching or backtracking.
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

# SAT extension: the original Closure4 arithmetic and elimination methods
# above are unchanged. The new layer only adds equations and reads witnesses.
from itertools import product
from copy import copy
from time import perf_counter

class EquationClosure(Closure4):
    """Run the original GF(3) closure on arbitrary degree <= 4 equations."""
    def __init__(self, n, equations):
        super().__init__(n, [])
        self.extend(equations)

    def extend(self, equations):
        for p in equations:
            if any(m not in self.index for m in p):
                raise ValueError("Equation outside the degree-4 monomial space")
            self.insert(*self.bits(p))
        while self.queue and not self.refuted:
            j = self.queue.popleft()
            a, b = self.rows[j]
            for v in range(self.n):
                self.insert(*self.times_var(a, b, v))
                self.multiplications += 1
                if self.refuted:
                    break

    def fork(self):
        # Only mutable closure state is copied; immutable indexing is shared.
        out = copy(self)
        out.rows = self.rows.copy()
        out.queue = deque(self.queue)
        return out


def evaluate(p, assignment):
    total = 0
    for m, c in p.items():
        term = c
        for i in m:
            term *= assignment[i]
        total += term
    return total % 3


def solve(n, equations, domains=None, validator=None):
    """Sound partial SAT/UNSAT solver, never exponential backtracking.

    At most 1 + sum(len(domain) for domain in domains) closure calls.
    SAT requires a complete independently checked assignment. UNSAT requires
    a constant refutation of the original unconditioned equations. A failed
    greedy path is UNDECIDED, never an UNSAT claim about the original input.
    Domains must be encoded by equations or otherwise implied by the input.
    A problem-specific validator checks the original constraints, not just
    their GF(3) encoding. It must be polynomial-time for that guarantee.
    """
    if not isinstance(n, int) or n < 0:
        raise ValueError("n must be a nonnegative integer")
    equations = list(equations)
    domains = [tuple(d) for d in domains] if domains is not None else [(0,1,2)] * n
    if len(domains) != n or any(not d or len(set(d)) != len(d) or
                                any(v not in (0,1,2) for v in d) for d in domains):
        raise ValueError("Expected one nonempty GF(3) domain per variable")
    start = perf_counter()
    state = EquationClosure(n, equations)
    work = state.multiplications
    probes = 0
    def result(verdict, witness=None, reason=None):
        return dict(verdict=verdict, witness=witness, reason=reason, degree=DEGREE,
                    probes=probes, closure_calls=1+probes, multiplications=work,
                    seconds=perf_counter()-start, backtracks=0)
    if state.refuted:
        return result('UNSAT', reason='unconditioned constant refutation')
    assignment = []
    for i, domain in enumerate(domains):
        chosen = False
        for value in domain:
            trial = state.fork()
            before = trial.multiplications
            # Condition on x_i = value with a degree-one equation.
            p = {(i,): 1}
            if value:
                p[()] = (-value) % 3
            trial.extend([p])
            probes += 1
            work += trial.multiplications - before
            if not trial.refuted:
                state = trial
                assignment.append(value)
                chosen = True
                break
        if not chosen:
            return result('UNDECIDED', reason='greedy prefix cannot be extended; no backtracking')
    if any(evaluate(p, assignment) for p in equations):
        return result('UNDECIDED', reason='candidate failed original equation check')
    if validator is not None and not validator(assignment):
        return result('UNDECIDED', reason='candidate failed original constraint check')
    return result('SAT', assignment, 'verified complete witness')


def solve_graph(n, edges):
    edges = [tuple(e) for e in edges]
    if any(len(e) != 2 or any(not isinstance(i, int) or not 0 <= i < n for i in e) for e in edges):
        raise ValueError('Invalid graph edge')
    return solve(n, [edge(u,v) for u,v in edges],
                 validator=lambda x: all(x[u] != x[v] for u,v in edges))


def binary_equations(n):
    return [{(i,i):1, (i,):2} for i in range(n)]


def solve_x3c(universe, triples):
    triples = [tuple(t) for t in triples]
    if not isinstance(universe, int) or universe < 0 or any(len(t)!=3 or len(set(t))!=3 or
        any(not isinstance(e,int) or not 0<=e<universe for e in t) for t in triples):
        raise ValueError('Expected three-element subsets of range(universe)')
    n = len(triples)
    equations = binary_equations(n)
    for e in range(universe):
        ids = [i for i,t in enumerate(triples) if e in t]
        equations.append({():2, **{(i,):1 for i in ids}})
        equations.extend({(i,j):1} for i,j in combinations(ids,2))
    return solve(n, equations, [(0,1)]*n,
                 lambda x: all(sum(x[i] for i,t in enumerate(triples) if e in t)==1
                               for e in range(universe)))


def solve_ilp(n, constraints):
    """Exact integer <= constraints, at most four distinct variables per row."""
    constraints = [(tuple(ids),tuple(weights),rhs) for ids,weights,rhs in constraints]
    equations = binary_equations(n)
    for ids, weights, rhs in constraints:
        if len(ids)!=len(weights) or len(ids)>4 or len(set(ids))!=len(ids) or            any(not isinstance(i,int) or not 0<=i<n for i in ids) or            any(not isinstance(w,int) for w in weights) or not isinstance(rhs,int):
            raise ValueError('Expected integer constraints of width <= 4 with distinct indices')
        for vals in product((0,1),repeat=len(ids)):
            if sum(w*v for w,v in zip(weights,vals))<=rhs:
                continue
            p = {():1}
            for i,v in zip(ids,vals):
                p = multiply(p, {(i,):1} if v else {():1,(i,):2})
            equations.append(p)
    return solve(n, equations, [(0,1)]*n,
                 lambda x: all(sum(w*x[i] for i,w in zip(ids,weights))<=rhs
                               for ids,weights,rhs in constraints))


def main():
    parser = argparse.ArgumentParser(description='Degree-4 closure with bounded SAT witness extraction')
    parser.add_argument('instance', help='JSON input with type graph, x3c or ilp')
    args = parser.parse_args()
    with open(args.instance) as f:
        obj = json.load(f)
    kind = obj['type']
    if kind == 'graph':
        res = solve_graph(obj['n'],obj['edges'])
    elif kind == 'x3c':
        res = solve_x3c(obj['universe'],obj['triples'])
    elif kind == 'ilp':
        res = solve_ilp(obj['n'],obj['constraints'])
    else:
        parser.error('Unknown instance type')
    print(json.dumps(res,indent=2))

if __name__ == '__main__':
    main()
