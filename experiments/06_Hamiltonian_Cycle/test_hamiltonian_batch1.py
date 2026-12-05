import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from quartic_bridge_SAT import solve,binary_equations,DEGREE
ROOT=Path(__file__).parent
R=random.Random(120605)

def edge(a,b): return tuple(sorted((a,b)))
def encode(n,es):
    assert 3<=n<=8
    idx={e:i for i,e in enumerate(es)}
    eq=binary_equations(len(es))
    for v in range(n):
        ids=[i for i,e in enumerate(es) if v in e]
        # sum = 2 modulo 3 and at most 2 selected => integer sum exactly 2
        eq.append({():1,**{(i,):1 for i in ids}})
        eq.extend({t:1} for t in it.combinations(ids,3))
    # Every disconnected spanning 2-factor has a cycle of length <= n/2.
    for k in range(3,n//2+1):
        for vs in it.combinations(range(n),k):
            for tail in it.permutations(vs[1:]):
                if tail[0]>tail[-1]:continue
                cyc=(vs[0],)+tail
                edges=[edge(cyc[i],cyc[(i+1)%k]) for i in range(k)]
                if all(e in idx for e in edges):eq.append({tuple(sorted(idx[e] for e in edges)):1})
    return eq

def valid(n,es,x):
    adj=[[] for _ in range(n)]
    for (a,b),v in zip(es,x):
        if v:adj[a].append(b);adj[b].append(a)
    if any(len(a)!=2 for a in adj):return False
    seen={0};todo=[0]
    while todo:
        for v in adj[todo.pop()]:
            if v not in seen:seen.add(v);todo.append(v)
    return len(seen)==n

def oracle(n,es):
    s=set(es)
    return any(all(edge(c[i],c[(i+1)%n]) in s for i in range(n)) for t in it.permutations(range(1,n)) for c in [(0,)+t])

def gen(kind,n):
    pairs=list(it.combinations(range(n),2)); p=list(range(n));R.shuffle(p)
    if kind=='random_sparse':return sorted(R.sample(pairs,R.randint(n,min(14,n+4))))
    if kind=='planted_cycle':
        s={edge(p[i],p[(i+1)%n]) for i in range(n)};s.update(R.sample([e for e in pairs if e not in s],R.randint(0,min(4,14-n))));return sorted(s)
    if kind=='bipartite':
        s=[edge(a,b) for a in p[:n//2] for b in p[n//2:]];return sorted(R.sample(s,R.randint(min(n,len(s)),min(14,len(s)))))
    if kind=='articulation':
        cut=p[0]; a=p[:n//2+1];b=[cut]+p[n//2+1:];s=set(it.combinations(sorted(a),2))|set(it.combinations(sorted(b),2));return sorted(R.sample(sorted(s),14)) if len(s)>14 else sorted(s)
    if kind=='two_cycle_trap':
        a=p[:3];b=p[3:];s={edge(q[i],q[(i+1)%len(q)]) for q in (a,b) for i in range(len(q))};s.add(edge(a[0],b[0]));return sorted(s)
    if kind=='cycle_with_chords':
        s={edge(p[i],p[(i+1)%n]) for i in range(n)};s.update(R.sample([e for e in pairs if e not in s],3));s.remove(R.choice(sorted(s)));return sorted(s)

def main():
    path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();start=time.perf_counter();results=[];seen=set()
    for kind in ['random_sparse','planted_cycle','bipartite','articulation','two_cycle_trap','cycle_with_chords']:
        for k in range(4):
            n=6+k%3
            for _ in range(1000):
                es=gen(kind,n);key=(n,tuple(es))
                if len(es)<=14 and key not in seen:break
            else:raise RuntimeError('generation limit')
            seen.add(key);truth=oracle(n,es);eq=encode(n,es);assert max(len(m) for p in eq for m in p)<=4
            res=solve(len(es),eq,[(0,1)]*len(es),lambda x:valid(n,es,x))
            if res['verdict']=='SAT':assert valid(n,es,res['witness'])
            results.append(dict(kind=kind,vertices=n,edges=es,variables=len(es),truth='SAT' if truth else 'UNSAT',**res))
        print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
    assert DEGREE==4 and hashlib.sha256(path.read_bytes()).hexdigest()==h
    old=json.loads((ROOT/'circuit_batch10_results.json').read_text());assert old['engine_sha256']==h
    out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch1_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
