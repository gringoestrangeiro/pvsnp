from test_x3c import encode,oracle,ILPClosure
from itertools import combinations
from collections import Counter
from pathlib import Path
import random,time,json
r=random.Random(193750)
F=['Fano plane with extensions','tetrahedral faces','cyclic difference orbits','clique triangles','grid corner triples','Steiner trade deletion']
def gen(f,k):
 u=12; p=r.sample(range(u),u); pool=list(combinations(range(u),3)); n=12+k%3
 if f==F[0]:
  base=[tuple(sorted(p[i] for i in t)) for t in [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]]; allowed=[t for t in pool if len(set(t)&set(p[:7]))!=2]
 elif f==F[1]:
  base=[tuple(sorted(t)) for j in range(0,12,4) for t in combinations(p[j:j+4],3)]; allowed=pool; base=r.sample(base,8)
 elif f==F[2]:
  a,b=r.sample(range(1,u),2); base=list({tuple(sorted(p[i] for i in (j,(j+a)%u,(j+b)%u))) for j in range(u)});base=r.sample(sorted(base),min(9,len(base)));allowed=pool
 elif f==F[3]:
  edges={e for e in combinations(range(u),2) if r.random()<.55};allowed=[t for t in pool if all(e in edges for e in combinations(t,2))];base=[]
 elif f==F[4]:
  allowed=[tuple(sorted(p[i] for i in t)) for t in pool if len({i//4 for i in t})==2 and len({i%4 for i in t})==2];base=[]
 else:
  u=9;p=r.sample(range(u),u); lines={tuple(sorted(p[((x+t*a)%3)*3+(y+t*b)%3] for t in range(3))) for x in range(3) for y in range(3) for a,b in [(0,1),(1,0),(1,1),(1,2)]};base=r.sample(sorted(lines),6);allowed=list(combinations(range(u),3));n=10+k%3
 rest=sorted(set(allowed)-set(base));return u,sorted(set(base+r.sample(rest,min(len(rest),n-len(base)))))
def main():
 start=time.monotonic();out=[];seen=set();path=Path(__file__).with_name('x3c_batch5_results.json')
 for p in path.parent.glob('x3c*results.json'):
  if p!=path:seen.update((a['universe'],tuple(map(tuple,a['triples']))) for a in json.loads(p.read_text()))
 for f in F:
  count=0
  for k in range(300):
   if count>=12 or time.monotonic()-start>12:break
   u,ts=gen(f,k);key=(u,tuple(ts))
   if key in seen or not ts or len(set().union(*map(set,ts)))!=u:continue
   seen.add(key);count+=1;truth=oracle(u,ts);t=time.monotonic();s=ILPClosure(len(ts),encode(u,ts));elapsed=time.monotonic()-t
   out.append(dict(family=f,universe=u,triples=ts,truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',rank=len(s.rows),multiplications=s.multiplications,seconds=elapsed))
  print(f,Counter((a['truth'],a['verdict']) for a in out if a['family']==f),flush=True)
 path.write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start)
if __name__=='__main__':main()
