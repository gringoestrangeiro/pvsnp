from test_x3c import encode, oracle, ILPClosure
from itertools import combinations
from pathlib import Path
from collections import Counter
import random,time,json
r=random.Random(105301)
F=['interval Helly triples','divisibility triples','permutation inversions','convex hull origin triples','binary mask union triples','projective determinant triples']
def gen(f,k):
 u=9 if k%2 else 12; pool=list(combinations(range(u),3))
 if f==F[0]:
  a=[(r.randrange(8),r.randrange(2,7)) for _ in range(u)]; allowed=[t for t in pool if max(a[i][0] for i in t)<=min(sum(a[i]) for i in t)]
 elif f==F[1]:
  a=[r.randrange(1,25) for _ in range(u)];allowed=[t for t in pool if any(a[i]%a[j]==0 for i,j in combinations(t,2))]
 elif f==F[2]:
  a=r.sample(range(u),u);allowed=[t for t in pool if sum(a[i]>a[j] for i,j in combinations(t,2)) in (1,3)]
 elif f==F[3]:
  a=[r.random() for _ in range(u)];allowed=[]
  for t in pool:
   x,y,z=sorted(a[i] for i in t)
   if max(y-x,z-y,1+x-z)<.5:allowed.append(t)
 elif f==F[4]:
  a=[r.randrange(1,32) for _ in range(u)];allowed=[t for t in pool if a[t[0]]|a[t[1]]|a[t[2]]==31 and not(a[t[0]]&a[t[1]]&a[t[2]])]
 else:
  a=[(r.randrange(5),r.randrange(5)) for _ in range(u)];allowed=[t for t in pool if ((a[t[1]][0]-a[t[0]][0])*(a[t[2]][1]-a[t[0]][1])-(a[t[2]][0]-a[t[0]][0])*(a[t[1]][1]-a[t[0]][1]))%5==0]
 return u,sorted(r.sample(allowed,min(len(allowed),10+k%5)))
def main():
 start=time.monotonic();out=[];seen=set();path=Path(__file__).with_name('x3c_batch10_results.json')
 for p in path.parent.glob('x3c*results.json'):
  if p!=path:seen.update((a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(p.read_text()))
 for f in F:
  count=0
  for k in range(2000):
   if count>=12 or time.monotonic()-start>12:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen or not ts or len(set().union(*map(set,ts)))!=u:continue
   seen.add(key);count+=1;truth=oracle(u,ts);t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed,queue_empty=not s.queue))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 path.write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start)
if __name__=='__main__':main()
