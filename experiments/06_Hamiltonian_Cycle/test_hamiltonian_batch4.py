import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch1 import encode,valid,oracle,edge
from quartic_bridge_SAT import solve,DEGREE
ROOT=Path(__file__).parent
R=random.Random(912714)
def gen(kind):
 n=8;p=list(range(n));R.shuffle(p)
 pairs=list(it.combinations(range(n),2))
 if kind=='crown_graph':
  s={edge(p[i],p[4+j]) for i in range(4) for j in range(4) if i!=j}
 elif kind=='triangular_prism_subdivision':
  s={edge(p[i],p[j]) for q in (range(3),range(3,6)) for i,j in it.combinations(q,2)}|{edge(p[0],p[3]),edge(p[1],p[4]),edge(p[2],p[5])}
  for i,j,k in [(0,3,6),(1,4,7)]:
   s.remove(edge(p[i],p[j]));s.update([edge(p[i],p[k]),edge(p[k],p[j])])
 elif kind=='three_component_separator':
  s={edge(p[i],p[j]) for i,j in [(2,3),(4,5),(6,7)]}|{edge(p[i],p[j]) for i in (0,1) for j in range(2,8)}
  s.remove(R.choice(sorted(s)))
 elif kind=='four_cycle_necklace':
  s={edge(p[i],p[j]) for i,j in [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(2,6),(1,5)]}
 elif kind=='independent_set_barrier':
  s={edge(p[i],p[j]) for i in range(3) for j in range(3,8)};s=set(R.sample(sorted(s),14))
 else:
  s={edge(p[i],p[j]) for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),(0,3),(1,4),(2,5),(3,6)]}
 for _ in range(R.randint(0,3)):
  s.remove(R.choice(sorted(s)));s.add(R.choice([e for e in pairs if e not in s]))
 return n,sorted(s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set()
 for i in (1,2,3):
  old=json.loads((ROOT/f'hamiltonian_batch{i}_results.json').read_text());assert old['engine_sha256']==h;seen.update((r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results'])
 assert DEGREE==4;results=[];start=time.perf_counter()
 for kind in ['crown_graph','triangular_prism_subdivision','three_component_separator','four_cycle_necklace','independent_set_barrier','offset_chord_path']:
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch4_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
