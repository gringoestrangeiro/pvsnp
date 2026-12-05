import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch1 import valid,edge
from quartic_bridge_SAT import solve,binary_equations,DEGREE
ROOT=Path(__file__).parent
R=random.Random(6120526)
def encode(n,es):
 assert 3<=n<=9
 idx={e:i for i,e in enumerate(es)}; eq=binary_equations(len(es))
 for v in range(n):
  ids=[i for i,e in enumerate(es) if v in e]; eq.append({():1,**{(i,):1 for i in ids}});eq.extend({t:1} for t in it.combinations(ids,3))
 for k in range(3,n//2+1):
  for vs in it.combinations(range(n),k):
   for tail in it.permutations(vs[1:]):
    if tail[0]>tail[-1]:continue
    cyc=(vs[0],)+tail; ee=[edge(cyc[i],cyc[(i+1)%k]) for i in range(k)]
    if all(e in idx for e in ee):eq.append({tuple(sorted(idx[e] for e in ee)):1})
 return eq
def oracle(n,es):
 adj=[set() for _ in range(n)]
 for a,b in es:adj[a].add(b);adj[b].add(a)
 def dfs(v,seen):
  if len(seen)==n:return 0 in adj[v]
  return any(dfs(w,seen|{w}) for w in adj[v]-seen)
 return dfs(0,{0})
def gen(kind):
 n=9;p=list(range(n));R.shuffle(p);pairs=list(it.combinations(range(n),2))
 if kind=='cycle_chord':base=[(i,(i+1)%n) for i in range(n)];allowed=pairs
 elif kind=='bipartite':base=[];allowed=[(i,j) for i in range(4) for j in range(4,9)]
 elif kind=='separator':base=[(0,2),(2,3),(3,1),(0,4),(4,5),(5,1),(0,6),(6,7),(7,8),(8,1)];allowed=[(i,j) for i,j in pairs if i<2 or any(i in g and j in g for g in [{2,3},{4,5},{6,7,8}])]
 elif kind=='random_regularish':base=[];allowed=pairs
 elif kind=='triangle_ring':base=[(a+i,a+(i+1)%3) for a in (0,3,6) for i in range(3)]+[(0,3),(4,6),(7,1)];allowed=pairs
 else:base=[(i,(i+1)%4) for i in range(4)]+[(4+i,4+(i+1)%5) for i in range(5)]+[(0,4)];allowed=pairs
 s={edge(*e) for e in base}; target=R.choice([15,16]); pool=sorted({edge(*e) for e in allowed}-s);s.update(R.sample(pool,min(target-len(s),len(pool))));return n,sorted(edge(p[i],p[j]) for i,j in s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for i in range(1,6):
  old=json.loads((ROOT/f'hamiltonian_batch{i}_results.json').read_text());assert old['engine_sha256']==h;seen.update((r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results'])
 for kind in ['cycle_chord','bipartite','separator','random_regularish','triangle_ring','two_cycle_bridge']:
  for _ in range(4):
   for attempt in range(1000):
    n,es=gen(kind);key=(n,tuple(es))
    if key not in seen and 15<=len(es)<=16 and min(sum(v in e for e in es) for v in range(n))>=2:break
   else:raise RuntimeError(kind)
   seen.add(key);truth='SAT' if oracle(n,es) else 'UNSAT';eq=encode(n,es);assert max(len(m) for p in eq for m in p)<=4
   res=solve(len(es),eq,[(0,1)]*len(es),lambda x:valid(n,es,x));results.append(dict(kind=kind,vertices=n,edges=es,variables=len(es),truth=truth,**res))
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert DEGREE==4 and hashlib.sha256(path.read_bytes()).hexdigest()==h
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch6_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
