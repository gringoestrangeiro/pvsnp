import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch1 import encode,valid,oracle,edge
from quartic_bridge_SAT import solve,DEGREE
ROOT=Path(__file__).parent
R=random.Random(912713)
def gen(kind):
 n=8;p=list(range(n));R.shuffle(p)
 pairs=list(it.combinations(range(n),2))
 if kind=='cube_perturbations':
  s={edge(p[i],p[i^(1<<b)]) for i in range(8) for b in range(3)}
 elif kind=='wheel_perturbations':
  s={edge(p[0],p[i]) for i in range(1,8)}|{edge(p[i],p[1+i%7]) for i in range(1,8)}
 elif kind=='barbell_two_links':
  s={edge(a,b) for q in (p[:4],p[4:]) for a,b in it.combinations(q,2)}|{edge(p[0],p[4]),edge(p[1],p[5])}
 elif kind=='complete_bipartite_perturbations':
  s={edge(a,b) for a in p[:4] for b in p[4:]};s=set(R.sample(sorted(s),R.randint(10,14)))
 elif kind=='triangular_expansion':
  s={edge(p[i],p[(i+1)%6]) for i in range(6)}|{edge(p[6],p[0]),edge(p[6],p[1]),edge(p[7],p[3]),edge(p[7],p[4])}
 else:
  s={edge(p[i],p[(i+1)%8]) for i in range(8)}|{edge(p[i],p[(i+2)%8]) for i in range(0,8,2)}
 for _ in range(R.randint(0,3)):
  s.remove(R.choice(sorted(s)));s.add(R.choice([e for e in pairs if e not in s]))
 return n,sorted(s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set()
 for i in (1,2):
  old=json.loads((ROOT/f'hamiltonian_batch{i}_results.json').read_text());assert old['engine_sha256']==h;seen.update((r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results'])
 assert DEGREE==4;results=[];start=time.perf_counter()
 for kind in ['cube_perturbations','wheel_perturbations','barbell_two_links','complete_bipartite_perturbations','triangular_expansion','alternating_chord_ring']:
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch3_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
