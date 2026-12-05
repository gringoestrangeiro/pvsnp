import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch1 import encode,valid,oracle,edge
from quartic_bridge_SAT import solve,DEGREE
ROOT=Path(__file__).parent
R=random.Random(520612)
def gen(kind):
 n=8; p=list(range(n)); R.shuffle(p)
 if kind=='octagonal_antiprism_sparse':
  base=[(i,(i+1)%8) for i in range(8)]+[(i,(i+2)%8) for i in range(8)]
 elif kind=='two_triangles_two_bridges':
  base=[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,6),(6,3),(1,7),(7,4),(2,5)]
 elif kind=='subdivided_K4':
  base=[(0,4),(4,1),(0,5),(5,2),(0,6),(6,3),(1,7),(7,2),(1,3),(2,3)]
 elif kind=='pentagon_triangle_attachments':
  base=[(i,(i+1)%5) for i in range(5)]+[(5,6),(6,7),(7,5),(0,5),(2,6),(4,7)]
 elif kind=='bipartite_lopsided_separator':
  base=[(i,j) for i in range(4) for j in range(4,8) if not (i in (2,3) and j in (5,6,7))]+[(2,5),(3,5)]
 else:
  base=[(0,1),(1,2),(2,3),(3,0),(0,4),(1,5),(2,6),(3,7),(4,6),(6,5),(5,7),(7,4)]
 s={edge(p[i],p[j]) for i,j in base}; pairs=list(it.combinations(range(n),2))
 if len(s)>14:s=set(R.sample(sorted(s),14))
 for _ in range(R.randint(0,3)):
  s.remove(R.choice(sorted(s)));s.add(R.choice([e for e in pairs if e not in s]))
 return n,sorted(s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set()
 for i in (1,2,3,4):
  old=json.loads((ROOT/f'hamiltonian_batch{i}_results.json').read_text());assert old['engine_sha256']==h;seen.update((r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results'])
 assert DEGREE==4;results=[];start=time.perf_counter()
 for kind in ['octagonal_antiprism_sparse','two_triangles_two_bridges','subdivided_K4','pentagon_triangle_attachments','bipartite_lopsided_separator','twisted_prism']:
  for _ in range(4):
   for attempt in range(1000):
    n,es=gen(kind);key=(n,tuple(es))
    if key not in seen and len(es)<=14 and min(sum(v in e for e in es) for v in range(n))>=2:break
   else:raise RuntimeError(kind)
   seen.add(key);truth='SAT' if oracle(n,es) else 'UNSAT';eq=encode(n,es);assert max(len(m) for p in eq for m in p)<=4
   res=solve(len(es),eq,[(0,1)]*len(es),lambda x:valid(n,es,x))
   if res['verdict']=='SAT':assert valid(n,es,res['witness'])
   results.append(dict(kind=kind,vertices=n,edges=es,variables=len(es),truth=truth,**res))
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert hashlib.sha256(path.read_bytes()).hexdigest()==h
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch5_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
