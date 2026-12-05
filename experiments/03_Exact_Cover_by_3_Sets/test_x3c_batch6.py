from test_x3c import encode,oracle,ILPClosure
from itertools import combinations
from collections import Counter
from pathlib import Path
import random,time,json
r=random.Random(45123)
F=['arithmetic progressions','binary xor triples','tournament cycles','three-part unequal incidence','noncrossing chords','minimal unsatisfiable covers']
def gen(f,k):
 u=12; pool=list(combinations(range(u),3)); p=r.sample(range(u),u)
 if f==F[0]: allowed=[t for t in pool if t[0]+t[2]==2*t[1] or (t[0]+t[2]-2*t[1])%u==0]
 elif f==F[1]: allowed=[t for t in pool if (t[0]^t[1]^t[2]) in (0,1,2,3)]
 elif f==F[2]:
  edges={e:r.randrange(2) for e in combinations(range(u),2)}; allowed=[(a,b,c) for a,b,c in pool if edges[a,b]==edges[b,c]!=edges[a,c]]
 elif f==F[3]: allowed=[t for t in pool if len({0 if i<3 else 1 if i<7 else 2 for i in t})==3 or (sum(i<3 for i in t)==0 and sum(i<7 for i in t)==2)]
 elif f==F[4]: allowed=[t for t in pool if max(t)-min(t)<=6 or (t[1]-t[0]>=4 and t[2]-t[1]>=4)]
 else:
  ts=r.sample(pool,14)
  if oracle(u,ts):return u,[]
  # Remove sets only if all elements remain covered and infeasibility persists; then retain minimal coverage-preserving obstruction.
  for t in ts[:]:
   q=[x for x in ts if x!=t]
   if q and len(set().union(*map(set,q)))==u and not oracle(u,q):ts=q
  return u,sorted(ts)
 ts=r.sample(allowed,min(len(allowed),12+k%3));return u,sorted(tuple(sorted(p[i] for i in t)) for t in ts)
def main():
 start=time.monotonic();out=[];seen=set();path=Path(__file__).with_name('x3c_batch6_results.json')
 for p in path.parent.glob('x3c*results.json'):
  if p!=path:seen.update((a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(p.read_text()))
 for f in F:
  count=0
  for k in range(500):
   if count>=12 or time.monotonic()-start>12:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen or not ts or len(set().union(*map(set,ts)))!=u:continue
   seen.add(key);count+=1;truth=oracle(u,ts);t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed,queue_empty=not s.queue))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 path.write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start)
if __name__=='__main__':main()
