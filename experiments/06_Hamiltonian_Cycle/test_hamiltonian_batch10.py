import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch6 import encode, oracle
from test_hamiltonian_batch1 import valid, edge
from quartic_bridge_SAT import solve, DEGREE
ROOT=Path(__file__).parent
R=random.Random(1001269)
def gen(kind):
 n=9; pairs=list(it.combinations(range(n),2)); p=list(range(n));R.shuffle(p)
 if kind=='complement_cycle': allowed=[(i,j) for i,j in pairs if (j-i)%n not in (1,n-1)];base=[]
 elif kind=='three_clique_bottleneck': allowed=[(i,j) for i,j in pairs if i<2 or (i>=2 and ((i-2)//2==(j-2)//2))];base=[]
 elif kind=='knight_augmented_grid': allowed=[(i,j) for i,j in pairs if sorted([abs(i//3-j//3),abs(i%3-j%3)]) in ([1,2],[0,1])];base=[]
 elif kind=='distance_two_three': allowed=[(i,j) for i,j in pairs if min(j-i,n-j+i) in (2,3)];base=[]
 elif kind=='split_independent': allowed=[(i,j) for i,j in pairs if i<4];base=[]
 else: allowed=[(i,j) for i,j in pairs if i%3!=j%3 and (i+j)%4!=0];base=[]
 s=set(base);target=R.choice([15,16]);pool=sorted(set(allowed)-s);s.update(R.sample(pool,target-len(s)))
 return n,sorted(edge(p[i],p[j]) for i,j in s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for i in range(1,10):
  old=json.loads((ROOT/f'hamiltonian_batch{i}_results.json').read_text());assert old['engine_sha256']==h;seen.update((r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results'])
 for kind in ['complement_cycle','three_clique_bottleneck','knight_augmented_grid','distance_two_three','split_independent','tripartite_mask']:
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch10_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
