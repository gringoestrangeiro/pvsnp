from test_x3c import encode, oracle, ILPClosure
from itertools import combinations
from collections import Counter
import random,time,json
from pathlib import Path
r=random.Random(20261205)
def gen(f,k):
 u=9 if k%2==0 else 12; q=u//3; pool=list(combinations(range(u),3)); n=10+k%5
 if f=='cyclic intervals':
  pool=sorted({tuple(sorted((i,(i+a)%u,(i+b)%u))) for i in range(u) for a,b in [(1,2),(1,3),(2,4)]})
 elif f=='two-block separator':
  pool=[t for t in pool if max(t)<u//2 or min(t)>=u//2 or 0 in t]
 elif f=='degree-two incidence':
  # sample two partitions, then remove or exchange a triple
  ts=set()
  for _ in range(2):
   a=r.sample(range(u),u);ts.update(tuple(sorted(a[i:i+3])) for i in range(0,u,3))
  if k%3: ts.remove(r.choice(sorted(ts)))
  if k%3==2:ts.add(r.choice(pool))
  return u,sorted(ts)
 elif f=='pair-cluster gadgets':
  pool=[t for t in pool if any(i in t and i+1 in t for i in range(0,u-1,2))]
 elif f=='modular label sums':
  labels=[r.randrange(3) for _ in range(u)];pool=[t for t in pool if sum(labels[i] for i in t)%3==0]
 elif f=='dense core sparse fringe':
  pool=[t for t in pool if sum(i>=u-3 for i in t)<=1]
 return u,sorted(r.sample(pool,min(n,len(pool))))
def main():
 start=time.monotonic(); out=[]; seen={(a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(Path(__file__).with_name('x3c_results.json').read_text())}
 for f in ['cyclic intervals','two-block separator','degree-two incidence','pair-cluster gadgets','modular label sums','dense core sparse fringe']:
  for k in range(12):
   if time.monotonic()-start>15:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen:continue
   seen.add(key);truth=oracle(u,ts); t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 Path(__file__).with_name('x3c_variety_results.json').write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start,'closure seconds',sum(a['seconds'] for a in out))
if __name__=='__main__':main()
