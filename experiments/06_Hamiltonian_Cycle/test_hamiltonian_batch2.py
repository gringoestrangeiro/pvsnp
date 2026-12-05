import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from test_hamiltonian_batch1 import encode,valid,oracle,edge
from quartic_bridge_SAT import solve,DEGREE
ROOT=Path(__file__).parent
R=random.Random(70318)
def gen(kind):
 n=R.choice([6,7,8]); p=list(range(n));R.shuffle(p)
 pairs=list(it.combinations(range(n),2))
 if kind=='theta':
  n=8;p=list(range(n));R.shuffle(p); a,b=p[:2]; paths=[[a,p[2],p[3],b],[a,p[4],p[5],b],[a,p[6],p[7],b]];s={edge(x,y) for q in paths for x,y in zip(q,q[1:])};s.update(R.sample([e for e in it.combinations(range(n),2) if e not in s],R.randrange(3)))
 elif kind=='ladder':
  n=8;p=list(range(n));R.shuffle(p);s={edge(p[i],p[i+1]) for i in [0,1,2,4,5,6]}|{edge(p[i],p[i+4]) for i in range(4)};s.remove(R.choice(sorted(s)));s.update(R.sample([e for e in it.combinations(range(n),2) if e not in s],R.randrange(3)))
 elif kind=='split_graph':
  a=p[:3];b=p[3:];s={edge(x,y) for x,y in it.combinations(a,2)};s.update(R.sample([edge(x,y) for x in a for y in b],R.randint(6,min(11,3*len(b)))))
 elif kind=='circulant_deletions':
  s={edge(p[i],p[(i+j)%n]) for i in range(n) for j in (1,2)};s=set(R.sample(sorted(s),R.randint(n,min(14,len(s)))))
 elif kind=='two_vertex_separator':
  n=8;p=list(range(n));R.shuffle(p);a,b=p[:2];s={edge(x,y) for q in [p[2:4],p[4:6],p[6:8]] for x,y in it.combinations([a,b]+q,2) if {x,y}!={a,b}};s=set(R.sample(sorted(s),R.randint(10,14)))
 else:
  n=8;p=list(range(n));R.shuffle(p);s={edge(p[i],p[(i+1)%n]) for i in range(n)}|{edge(p[i],p[i+4]) for i in range(4)};s.remove(R.choice(sorted(s)))
 return n,sorted(s)
def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();old=json.loads((ROOT/'hamiltonian_batch1_results.json').read_text());assert old['engine_sha256']==h and DEGREE==4
 seen={(r['vertices'],tuple(map(tuple,r['edges']))) for r in old['results']};results=[];start=time.perf_counter()
 for kind in ['theta','ladder','split_graph','circulant_deletions','two_vertex_separator','mobius_ladder_deletions']:
  for _ in range(4):
   for attempt in range(1000):
    n,es=gen(kind);key=(n,tuple(es))
    if key not in seen and len(es)<=14 and min(sum(v in e for e in es) for v in range(n))>=2:break
   else:raise RuntimeError(kind)
   seen.add(key);truth='SAT' if oracle(n,es) else 'UNSAT';eq=encode(n,es);assert max(len(m) for p in eq for m in p)<=4
   res=solve(len(es),eq,[(0,1)]*len(es),lambda x:valid(n,es,x));
   if res['verdict']=='SAT':assert valid(n,es,res['witness'])
   results.append(dict(kind=kind,vertices=n,edges=es,variables=len(es),truth=truth,**res))
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert hashlib.sha256(path.read_bytes()).hexdigest()==h
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(ROOT/'hamiltonian_batch2_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
