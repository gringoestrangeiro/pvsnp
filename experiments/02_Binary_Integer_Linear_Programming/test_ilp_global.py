from test_ilp_extended_large import ILPClosure,encode
from itertools import product,combinations
import random,time,json,collections
from pathlib import Path
r=random.Random(612057)
def eq(i,w,b):return [(i,w,b),(i,[-a for a in w],-b)]
def gen(cat,k):
 c=[]
 if cat=='Hall-deficient matching':
  n=12
  for j in range(4):c+=eq(list(range(3*j,3*j+3)),[1]*3,1)
  for j in range(3):c.append(([j+3*a for a in range(4)],[1]*4,1+(k%2 if j==0 else 0)))
  for _ in range(k%4):c.append(([r.randrange(n)],[1],0))
 elif cat=='overlapping parity checks':
  n=12
  for j in range(6):
   i=r.sample(range(6),3)+[6+j];c+=eq(i,[1,1,1,-2],r.randrange(2))
  for _ in range(3):
   i=r.sample(range(6),3);c.append((i,[1]*3,r.choice([1,2])))
 elif cat=='binary contingency with forbidden cells':
  n=12
  for j in range(3):c+=eq(list(range(4*j,4*j+4)),[1]*4,r.choice([1,2]))
  for j in range(4):c+=eq([j,j+4,j+8],[1]*3,r.choice([1,2]))
  for j in r.sample(range(n),3):c.append(([j],[1],0))
 elif cat=='odd-cycle exact edge cover':
  n=9+2*(k%2)
  for j in range(n):c+=eq([j,(j+1)%n],[1,1],1)
  if k%3==0:c.pop(0);c.pop(0)
  for j in r.sample(range(n),k%3):c.append(([j],[1],1))
 elif cat=='threshold circuit feasibility':
  n=12
  for j in range(6,12):
   i=r.sample(range(j),3); t=r.choice([1,2,3]);c.extend([(i+[j],[1]*3+[-(4-t)],t-1),(i+[j],[-1]*3+[t],0)])
  for j in r.sample(range(6,12),3):c+=eq([j],[1],r.randrange(2))
 else:
  n=12
  for _ in range(18+k%4):
   i=r.sample(range(n),4);w=[r.choice([-3,-2,-1,1,2,3]) for _ in i];lo=sum(min(0,a) for a in w);hi=sum(max(0,a) for a in w);c.append((i,w,r.randint(lo+1,hi-1)))
 # scramble labels
 p=r.sample(range(n),n);return n,[([p[j] for j in i],w,b) for i,w,b in c]
def main():
 start=time.monotonic();out=[];seen=set()
 for cat in ['Hall-deficient matching','overlapping parity checks','binary contingency with forbidden cells','odd-cycle exact edge cover','threshold circuit feasibility','signed weighted feasibility']:
  for k in range(12):
   if time.monotonic()-start>15:break
   n,c=gen(cat,k);key=(n,tuple(sorted(set((tuple(sorted(zip(i,w))),b) for i,w,b in c))))
   if key in seen:continue
   seen.add(key)
   sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=b for ids,ws,b in c) for x in product((0,1),repeat=n))
   t=time.monotonic();s=ILPClosure(n,encode(n,c));elapsed=time.monotonic()-t
   out.append(dict(family=cat,n=n,constraints=c,truth='SAT' if sat else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,multiplications=s.multiplications,seconds=elapsed))
  print(cat,collections.Counter((a['truth'],a['verdict']) for a in out if a['family']==cat),flush=True)
 Path(__file__).with_name('ilp_global_results.json').write_text(json.dumps(out,indent=2));print('total',len(out),'seconds',time.monotonic()-start,'closure seconds',sum(a['seconds'] for a in out))
if __name__=='__main__':main()
