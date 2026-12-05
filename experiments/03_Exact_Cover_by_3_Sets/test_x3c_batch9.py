from test_x3c import encode, oracle, ILPClosure
from itertools import combinations
from pathlib import Path
from collections import Counter
import random,time,json
r=random.Random(90521)
F=['affine line triples over F4','poset chains','metric triangle inequalities','three-term product labels','complementary neighbourhood triples','random geometric distance triples']
def gen(f,k):
 u=12; pool=list(combinations(range(u),3))
 if f==F[0]:
  # affine plane over F4, remove four points; use triples on each surviving line
  def mul(a,b):
   z=0
   while b:
    if b&1:z^=a
    b>>=1;a<<=1
    if a&4:a^=7
   return z
  pts=r.sample([(x,y) for x in range(4) for y in range(4)],u)
  allowed=[t for t in pool if (len({pts[i][0] for i in t})==1 or any(len({pts[i][1]^mul(m,pts[i][0]) for i in t})==1 for m in range(4)))]
 elif f==F[1]:
  p=r.sample(range(u),u); allowed=[t for t in pool if p[t[0]]<p[t[1]]<p[t[2]]]
 elif f==F[2]:
  a=[r.randrange(1,20) for i in range(u)];allowed=[t for t in pool if 2*max(a[i] for i in t)<sum(a[i] for i in t)]
 elif f==F[3]:
  a=[r.randrange(1,7) for i in range(u)];allowed=[t for t in pool if a[t[0]]*a[t[1]]*a[t[2]]%7 in (1,2)]
 elif f==F[4]:
  adj=[set() for i in range(u)]
  for i,j in combinations(range(u),2):
   if r.random()<.45:adj[i].add(j);adj[j].add(i)
  allowed=[t for t in pool if len(set.union(*(adj[i] for i in t)))>=9 and not set.intersection(*(adj[i] for i in t))]
 else:
  pts=[(r.random(),r.random()) for i in range(u)]
  allowed=[t for t in pool if all(.04<sum((a-b)**2 for a,b in zip(pts[i],pts[j]))<.65 for i,j in combinations(t,2))]
 if not allowed:return u,[]
 return u,sorted(r.sample(allowed,min(len(allowed),10+k%5)))
def main():
 start=time.monotonic();out=[];seen=set();path=Path(__file__).with_name('x3c_batch9_results.json')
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
