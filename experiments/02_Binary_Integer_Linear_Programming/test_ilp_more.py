from test_ilp_extended_large import ILPClosure,encode
from itertools import product,combinations
import random,time,json,collections
from pathlib import Path
r=random.Random(612052)
def eq(i,w,b): return [(i,w,b),(i,[-a for a in w],-b)]
def gen(cat,k):
 n=10; c=[]
 if cat=='3D matching':
  triples=r.sample(list(product(range(3),repeat=3)),n)
  for j in range(3):
   for v in range(3):
    i=[a for a,t in enumerate(triples) if t[j]==v]
    if len(i)>4:return gen(cat,k)
    c+=eq(i,[1]*len(i),1)
 elif cat=='binary quadratic linearisation':
  n=12
  for j in range(6):
   a,b=r.sample(range(6),2); z=6+j
   c += [([z,a],[1,-1],0),([z,b],[1,-1],0),([a,b,z],[1,1,-1],1)]
  for _ in range(7+k%4):
   i=r.sample(range(n),3); w=[r.choice([-1,1]) for _ in i]; c.append((i,w,r.choice([0,1])))
 elif cat=='signed majority networks':
  for _ in range(12+k):
   i=r.sample(range(n),3); w=[r.choice([-1,1]) for _ in i]; c.append((i,w,1-w.count(-1)))
 elif cat=='cyclic window sums':
  for j in range(n):
   i=[(j+a)%n for a in range(4)]; c+=eq(i,[1]*4,r.choice([1,2,3]))
 elif cat=='small coefficient modular gadgets':
  n=12
  for j in range(4):
   i=r.sample(range(8),3)+[8+j]; c+=eq(i,[1,1,1,-2],r.randrange(2))
  for _ in range(7+k%4):
   i=r.sample(range(8),3); c.append((i,[1]*3,r.choice([1,2])))
 elif cat=='binary order and separation':
  for _ in range(12+k):
   i=r.sample(range(n),4); c.append((i,[1,2,-1,-2],r.choice([-1,0,1])))
 return n,c

def main():
 start=time.monotonic(); out=[]; seen=set()
 for cat in ['3D matching','binary quadratic linearisation','signed majority networks','cyclic window sums','small coefficient modular gadgets','binary order and separation']:
  for k in range(12):
   if time.monotonic()-start>12:break
   n,c=gen(cat,k); key=(n,tuple(sorted(set((tuple(sorted(zip(i,w))),b) for i,w,b in c))))
   if key in seen:continue
   seen.add(key)
   sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=b for ids,ws,b in c) for x in product((0,1),repeat=n))
   t=time.monotonic(); s=ILPClosure(n,encode(n,c)); elapsed=time.monotonic()-t
   out.append(dict(family=cat,n=n,constraints=c,truth='SAT' if sat else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,multiplications=s.multiplications,seconds=elapsed))
  print(cat,collections.Counter((a['truth'],a['verdict']) for a in out if a['family']==cat),flush=True)
 Path(__file__).with_name('ilp_more_results.json').write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start,'closure seconds',sum(a['seconds'] for a in out))
if __name__=='__main__':main()
