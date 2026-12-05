from test_ilp_extended_large import ILPClosure, encode
import random,itertools,time,collections,json
from pathlib import Path
r=random.Random(53421)
def eq(ids,w,b): return [(ids,w,b),(ids,[-v for v in w],-b)]
def forbid(ids,vals): return (ids,[1 if v else -1 for v in vals],sum(vals)-1)
def gen(cat,k):
 n=8+k%3; cs=[]
 if cat=='pigeonhole':
  p,h=[(3,3),(4,3),(3,4),(4,4)][k%4]; n=p*h
  for i in range(p): cs+=eq(list(range(i*h,(i+1)*h)),[1]*h,1)
  for j in range(h): cs.append(([i*h+j for i in range(p)],[1]*p,1))
  if k>=4:
   # Randomly forbid two placements, changing the instance.
   for i in r.sample(range(n),2): cs.append(([i],[1],0))
 elif cat=='random 3-CNF ILP':
  for _ in range(4*n+k%5):
   ids=sorted(r.sample(range(n),3)); cs.append(forbid(ids,[r.randrange(2) for _ in ids]))
 elif cat=='XOR-4 ILP':
  for _ in range(n+2):
   ids=sorted(r.sample(range(n),4)); parity=r.randrange(2)
   cs.extend(forbid(ids,v) for v in itertools.product((0,1),repeat=4) if sum(v)%2!=parity)
 elif cat=='NAE-3 ILP':
  for _ in range(2*n+k%5):
   ids=sorted(r.sample(range(n),3)); v=[r.randrange(2) for _ in ids]; cs.extend([forbid(ids,v),forbid(ids,[1-x for x in v])])
 elif cat=='weighted two-sided':
  for _ in range(n):
   ids=sorted(r.sample(range(n),4)); w=[r.randint(1,7) for _ in ids]; b=sum(w)//2; cs.extend([(ids,w,b+1),(ids,[-a for a in w],-b+1)])
 elif cat=='resource allocation':
  # Three jobs each assigned one of three machines, with random capacities and demands.
  n=9
  for i in range(3): cs+=eq(list(range(3*i,3*i+3)),[1]*3,1)
  demands=[r.randint(1,5) for _ in range(3)]
  for j in range(3): cs.append(([j,3+j,6+j],demands,r.randint(2,6)))
 return n,cs

def main():
 start=time.monotonic(); records=[]; seen=set()
 for cat in ['pigeonhole','random 3-CNF ILP','XOR-4 ILP','NAE-3 ILP','weighted two-sided','resource allocation']:
  for k in range(16):
   if time.monotonic()-start>18: break
   n,cs=gen(cat,k); key=(n,tuple(sorted(set((tuple(i),tuple(w),b) for i,w,b in cs))))
   if key in seen: continue
   seen.add(key)
   sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=b for ids,ws,b in cs) for x in itertools.product((0,1),repeat=n))
   t=time.monotonic(); s=ILPClosure(n,encode(n,cs)); elapsed=time.monotonic()-t
   records.append(dict(family=cat,n=n,constraints=cs,truth='SAT' if sat else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,multiplications=s.multiplications,seconds=elapsed))
  print(cat,collections.Counter((a['truth'],a['verdict']) for a in records if a['family']==cat),flush=True)
 Path(__file__).with_name('ilp_new_results.json').write_text(json.dumps(records,indent=2)); print('total',len(records),'seconds',time.monotonic()-start,flush=True)
if __name__=='__main__': main()
