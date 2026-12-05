from test_x3c import encode, oracle, ILPClosure
from itertools import combinations
from collections import Counter
from pathlib import Path
import random,time,json
r=random.Random(84019)
families=['regular incidence','affine plane subdesign','Pasch trades','two-overlap chains','degree-skewed incidence','forbidden transversal']
def gen(f,k):
 u=9 if k%2==0 else 12; pool=list(combinations(range(u),3)); n=12+k%3
 if f=='regular incidence':
  u=12; ts=set(); stubs=list(range(u))*3
  for _ in range(100):
   r.shuffle(stubs); ts={tuple(sorted(stubs[i:i+3])) for i in range(0,len(stubs),3)}
   if len(ts)==12 and all(len(set(t))==3 for t in ts):return u,sorted(ts)
  return u,[]
 if f=='affine plane subdesign':
  u=9; lines={tuple(sorted(((x+t*a)%3)*3+(y+t*b)%3 for t in range(3))) for x in range(3) for y in range(3) for a,b in [(0,1),(1,0),(1,1),(1,2)]}; perm=r.sample(range(u),u); ts={tuple(sorted(perm[i] for i in t)) for t in lines}; return u,sorted(r.sample(sorted(ts),7+k%5))
 if f=='Pasch trades':
  a=r.sample(range(u),6); pat=[(0,1,2),(0,3,4),(5,1,3),(5,2,4),(0,1,3),(0,2,4),(5,1,2),(5,3,4)]; ts={tuple(sorted(a[i] for i in t)) for t in pat};ts.update(r.sample([t for t in pool if t not in ts],n-len(ts)));return u,sorted(ts)
 if f=='two-overlap chains':
  a=r.sample(range(u),u);ts={tuple(sorted(a[i:i+3])) for i in range(u-2)};ts.update(r.sample([t for t in pool if t not in ts],n-len(ts)));return u,sorted(ts)
 if f=='degree-skewed incidence':
  weights=[1/(i+1)**0.8 for i in range(u)]; perm=r.sample(range(u),u); ts=set()
  while len(ts)<n:ts.add(tuple(sorted(r.choices(perm,weights,k=3)))) if False else None; t=tuple(sorted(r.choices(perm,weights,k=3)));ts.add(t) if len(set(t))==3 else None
  return u,sorted(ts)
 if f=='forbidden transversal':
  a=r.sample(range(u),u); groups=[set(a[i:i+3]) for i in range(0,u,3)];pool=[t for t in pool if sum(bool(set(t)&g) for g in groups)!=3]
 return u,sorted(r.sample(pool,n))
def main():
 start=time.monotonic();out=[];seen=set()
 for p in Path(__file__).parent.glob('x3c*results.json'):
  if p.name!='x3c_batch4_results.json':seen.update((a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(p.read_text()))
 for f in families:
  count=0
  for k in range(300):
   if count>=12 or time.monotonic()-start>15:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen or not ts or len(set().union(*map(set,ts)))!=u:continue
   seen.add(key);count+=1;truth=oracle(u,ts);t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 Path(__file__).with_name('x3c_batch4_results.json').write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start,'closure seconds',sum(a['seconds'] for a in out))
if __name__=='__main__':main()
