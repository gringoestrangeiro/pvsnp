from test_x3c import encode,oracle,ILPClosure
from itertools import combinations
from collections import Counter
from pathlib import Path
import random,time,json
r=random.Random(73917)
F=['perfect matching triples of K6','three-layer path triples','binary Hamming triples','rectangular L trominoes','Latin transversal triples','cycle edge plus witness']
def gen(f,k):
 u=12; pool=list(combinations(range(u),3))
 if f==F[0]:
  # twelve edges of a four-regular graph on six vertices
  es=[e for e in combinations(range(6),2) if e not in [(0,1),(2,3),(4,5)]]
  allowed=[t for t in pool if len({v for i in t for v in es[i]})==6]
 elif f==F[1]:
  a={(i,j) for i in range(4) for j in range(4,8) if r.random()<.75};b={(j,l) for j in range(4,8) for l in range(8,12) if r.random()<.75}
  allowed=[t for t in pool if (t[0],t[1]) in a and (t[1],t[2]) in b]
 elif f==F[2]:
  allowed=[t for t in pool if sum((a^b).bit_count() for a,b in combinations(t,2))==6]
 elif f==F[3]:
  allowed=[t for t in pool if len({i//4 for i in t})==2 and len({i%4 for i in t})==2 and max(i//4 for i in t)-min(i//4 for i in t)==1 and max(i%4 for i in t)-min(i%4 for i in t)==1]
 elif f==F[4]:
  allowed=[(i,4+j,8+((i+j)%4)) for i in range(4) for j in range(4)]
 else:
  allowed=[t for t in pool if sum(i<8 for i in t)==2 and ((t[1]-t[0])%8 in (1,7))]
 if len(allowed)<8:return u,[]
 p=r.sample(range(u),u);ts=r.sample(allowed,min(len(allowed),10+k%5));return u,sorted(tuple(sorted(p[i] for i in t)) for t in ts)
def main():
 start=time.monotonic();out=[];seen=set();path=Path(__file__).with_name('x3c_batch7_results.json')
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
