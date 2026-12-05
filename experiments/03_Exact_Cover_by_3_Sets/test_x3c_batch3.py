from test_x3c import encode, oracle, ILPClosure
from itertools import combinations
from collections import Counter
from pathlib import Path
import random,time,json
r=random.Random(752113)
families=['bounded intersection','three-block capacity','rainbow labels','paired twins','hub avoidance','forbidden pair design']
def gen(f,k):
 u=9 if k%2==0 else 12; pool=list(combinations(range(u),3)); n=11+k%4
 if f=='bounded intersection':
  base=set(r.sample(range(u),4)); pool=[t for t in pool if len(base.intersection(t))!=1]
 elif f=='three-block capacity':
  blocks=[set(range(0,2)),set(range(2,6)),set(range(6,u))];pool=[t for t in pool if sorted(len(b.intersection(t)) for b in blocks)==[0,1,2]]
 elif f=='rainbow labels':
  labels=[r.randrange(4) for _ in range(u)];pool=[t for t in pool if len({labels[i] for i in t})==3]
 elif f=='paired twins':
  pairs=[{0,1},{2,3},{4,5}];pool=[t for t in pool if all(len(p.intersection(t))!=1 for p in pairs)]
 elif f=='hub avoidance':
  hubs=set(r.sample(range(u),u//3));pool=[t for t in pool if len(hubs.intersection(t))<=1]
 elif f=='forbidden pair design':
  bad=set(r.sample(list(combinations(range(u),2)),u));pool=[t for t in pool if not any(p in bad for p in combinations(t,2))]
 return u,sorted(r.sample(pool,min(n,len(pool))))
def main():
 start=time.monotonic();out=[];seen=set()
 for name in ['x3c_results.json','x3c_variety_results.json']:
  seen.update((a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(Path(__file__).with_name(name).read_text()))
 for f in families:
  count=0
  for k in range(100):
   if count>=12 or time.monotonic()-start>15:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen or not ts or len(set().union(*map(set,ts)))!=u:continue
   seen.add(key); count+=1;truth=oracle(u,ts);t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 Path(__file__).with_name('x3c_batch3_results.json').write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start,'closure seconds',sum(a['seconds'] for a in out))
if __name__=='__main__':main()
