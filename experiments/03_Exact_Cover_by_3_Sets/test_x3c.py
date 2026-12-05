from test_binary_ilp import ILPClosure
from itertools import combinations
import random,time,json,collections
from pathlib import Path
r=random.Random(612059)
def encode(u,ts):
 n=len(ts); p=[{(i,i):1,(i,):2} for i in range(n)]
 for e in range(u):
  ids=[i for i,t in enumerate(ts) if e in t]
  p.append({():2,**{(i,):1 for i in ids}})
  p.extend({(i,j):1} for i,j in combinations(ids,2))
 return p

def oracle(u,ts):
 masks=[sum(1<<e for e in t) for t in ts]; full=(1<<u)-1
 def visit(covered):
  if covered==full:return True
  e=((full^covered)&-(full^covered)).bit_length()-1
  return any(visit(covered|m) for m in masks if m&(1<<e) and not m&covered)
 return visit(0)

def gen(f,k):
 u=9 if k%2==0 else 12
 pool=list(combinations(range(u),3)); n=10+k%5
 if f=='planted cover':
  a=r.sample(range(u),u); t={tuple(sorted(a[i:i+3])) for i in range(0,u,3)}
 elif f=='parity obstruction':
  # every triple intersects odd-size A in even cardinality, so impossible
  A=set(range(3 if k%2==0 else 5)); pool=[t for t in pool if len(A.intersection(t))%2==0]; t=set()
 elif f=='bottleneck':
  # more than two elements per anchor on average, so no disjoint cover
  A=set(range(u//3-1)); pool=[t for t in pool if len(A.intersection(t))==1];t=set()
 elif f=='tripartite matching':
  q=u//3;pool=[t for t in pool if len({x//q for x in t})==3];t=set()
 elif f=='linear hypergraph':
  t=set();r.shuffle(pool)
  for a in pool:
   if all(len(set(a)&set(b))<=1 for b in t):t.add(a)
   if len(t)==n:break
  return u,sorted(t)
 else:t=set()
 t.update(r.sample([a for a in pool if a not in t],n-len(t)));return u,sorted(t)

def main():
 start=time.monotonic();out=[];seen=set()
 for f in ['random triples','planted cover','parity obstruction','bottleneck','tripartite matching','linear hypergraph']:
  for k in range(10):
   if time.monotonic()-start>18:break
   u,ts=gen(f,k); key=(u,tuple(ts))
   if key in seen:continue
   seen.add(key); truth=oracle(u,ts); t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts)); elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed))
  print(f,collections.Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 Path(__file__).with_name('x3c_results.json').write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start,'closure seconds',sum(a['seconds'] for a in out))
if __name__=='__main__':main()
