import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch6 import encode, oracle
from test_hamiltonian_batch1 import valid, edge
from quartic_bridge_SAT import solve, DEGREE
ROOT=Path(__file__).parent
R=random.Random(701269)
def gen(kind):
 n=9; pairs=list(it.combinations(range(n),2)); p=list(range(n));R.shuffle(p)
 if kind=='petersen_vertex_deleted':
  base=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,i+5) for i in range(5)];base=[e for e in base if 9 not in e];allowed=pairs
 elif kind=='clique_chain':
  groups=[(0,1,2,3),(3,4,5,6),(6,7,8)];base=[e for g in groups for e in it.combinations(g,2)];allowed=base+[(0,4),(1,5),(4,8),(2,7)]
 elif kind=='grid_diagonals':
  base=[(i,j) for i,j in pairs if abs(i//3-j//3)+abs(i%3-j%3)==1];allowed=base+[(i,j) for i,j in pairs if abs(i//3-j//3)==abs(i%3-j%3)==1]
 elif kind=='independent_barrier':
  base=[];allowed=[(i,j) for i,j in pairs if i<4]
 elif kind=='subdivided_k33':
  base=[(i,j) for i in range(3) for j in range(3,6)];chosen=R.sample(base,3)
  for k,(i,j) in enumerate(chosen,6):base.remove((i,j));base.extend([(i,k),(j,k)])
  allowed=pairs
 else:
  base=[(i,(i+1)%9) for i in range(9)]+[(i,(i+3)%9) for i in range(0,9,2)];allowed=pairs
 s={edge(*e) for e in base};pool=sorted({edge(*e) for e in allowed}-s);target=R.choice([15,16]);
 if len(s)>target:s=set(R.sample(sorted(s),target))
 else:s.update(R.sample(pool,min(target-len(s),len(pool))))
 return n,sorted(edge(p[i],p[j]) for i,j in s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for i in range(1,7):
  old=json.loads((ROOT/f'hamiltonian_batch{i}_results.json').read_text());assert old['engine_sha256']==h;seen.update((r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results'])
 for kind in ['petersen_vertex_deleted','clique_chain','grid_diagonals','independent_barrier','subdivided_k33','long_chord_ring']:
  for _ in range(4):
   for attempt in range(1000):
    n,es=gen(kind);key=(n,tuple(es))
    if key not in seen and 15<=len(es)<=16 and min(sum(v in e for e in es) for v in range(n))>=2:break
   else:raise RuntimeError(kind)
   seen.add(key);truth='SAT' if oracle(n,es) else 'UNSAT';eq=encode(n,es);assert max(len(m) for p in eq for m in p)<=4
   res=solve(len(es),eq,[(0,1)]*len(es),lambda x:valid(n,es,x));results.append(dict(kind=kind,vertices=n,edges=es,variables=len(es),truth=truth,**res))
   if res['verdict']=='SAT':assert valid(n,es,res['witness'])
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert DEGREE==4 and hashlib.sha256(path.read_bytes()).hexdigest()==h
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch7_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
