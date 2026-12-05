from test_x3c import encode, oracle, ILPClosure
from itertools import combinations
from pathlib import Path
from collections import Counter
import random,time,json
r=random.Random(88321)
F=['straight tromino tilings','rooted tree forks','dominating triples of cubic graphs','zero-sum signed triples','rainbow edge triangles','connected triples of random trees']
def gen(f,k):
 u=12; pool=list(combinations(range(u),3))
 if f==F[0]:
  allowed=[t for t in pool if (len({i//4 for i in t})==1 and t[2]-t[0]==2) or (len({i%4 for i in t})==1 and t[2]-t[0]==8)]
 elif f in (F[1],F[5]):
  es={tuple(sorted((i,r.randrange(i)))) for i in range(1,u)}
  if f==F[1]: allowed=[t for t in pool if sum((t[0],v) in es for v in t[1:])==2]
  else: allowed=[t for t in pool if sum(e in es for e in combinations(t,2))==2]
 elif f==F[2]:
  p=r.sample(range(u),u);es={tuple(sorted((p[i],p[(i+1)%u]))) for i in range(u)}|{tuple(sorted((p[i],p[i+6]))) for i in range(6)}
  # triples which dominate at least 9 vertices of this cubic graph
  adj=[{i}|{b if a==i else a for a,b in es if i in (a,b)} for i in range(u)]
  allowed=[t for t in pool if len(set.union(*(adj[i] for i in t)))>=10]
 elif f==F[3]:
  weights=[-3,-2,-1,0,1,2,3,0,-2,2,-1,1];r.shuffle(weights)
  allowed=[t for t in pool if sum(weights[i] for i in t)==0]
 else:
  c={e:r.randrange(3) for e in combinations(range(u),2)}
  allowed=[t for t in pool if len({c[e] for e in combinations(t,2)})==3]
 p=r.sample(range(u),u);ts=r.sample(allowed,min(len(allowed),10+k%5));return u,sorted(tuple(sorted(p[i] for i in t)) for t in ts)
def main():
 start=time.monotonic();out=[];seen=set();path=Path(__file__).with_name('x3c_batch8_results.json')
 for p in path.parent.glob('x3c*results.json'):
  if p!=path:seen.update((a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(p.read_text()))
 for f in F:
  count=0
  for k in range(1500):
   if count>=12 or time.monotonic()-start>12:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen or not ts or len(set().union(*map(set,ts)))!=u:continue
   seen.add(key);count+=1;truth=oracle(u,ts);t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed,queue_empty=not s.queue))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 path.write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start)
if __name__=='__main__':main()
