from test_ilp_extended_large import ILPClosure, encode
from itertools import product, combinations
import random,time,json,collections
from pathlib import Path
r=random.Random(89137)
def eq(ids,w,b): return [(ids,w,b),(ids,[-a for a in w],-b)]
def gen(cat,k):
 if cat=='fractional triangle packing':
  n=9; cs=[]
  for i in range(0,n,3):
   for a,b in combinations(range(i,i+3),2): cs.append(([a,b],[1,1],1))
  for _ in range(5):
   ids=r.sample(range(n),4); cs.append((ids,[-1]*4,-r.choice([1,2])))
 elif cat=='Latin square order 2':
  n=8; cs=[]
  for axis in range(3):
   for a,b in product(range(2),repeat=2):
    ids=[i for i in range(8) if tuple((i>>j)&1 for j in range(3) if j!=axis)==(a,b)]; cs+=eq(ids,[1,1],1)
  for i in r.sample(range(n),k%4+1): cs.append(([i],[1],r.randrange(2)))
 elif cat=='binary flow conservation':
  n=12; cs=[]
  edges=[(i,(i+1)%6) for i in range(6)]+[(i,(i+2)%6) for i in range(6)]
  demand=[0]*6; a,b=r.sample(range(6),2); demand[a]=1; demand[b]=-1
  for v in range(6):
   ids=[i for i,(a,b) in enumerate(edges) if v in (a,b)]; w=[1 if edges[i][0]==v else -1 for i in ids]; cs+=eq(ids,w,demand[v])
  for i in r.sample(range(n),k%7): cs.append(([i],[1],0))
 elif cat=='binary matrix margins':
  n=12; cs=[]
  for i in range(3): cs+=eq(list(range(4*i,4*i+4)),[1]*4,r.choice([1,2,3]))
  for j in range(4): cs+=eq([j,j+4,j+8],[1]*3,r.choice([1,2]))
 elif cat=='one-in-three signed':
  n=10; cs=[]
  for _ in range(6+k%6):
   ids=r.sample(range(n),3); w=[r.choice([-1,1]) for _ in ids]; cs+=eq(ids,w,1-w.count(-1))
 elif cat=='balanced 4-uniform hypergraph':
  n=12; cs=[]
  for ids in r.sample(list(combinations(range(n),4)),8+k%9): cs+=eq(list(ids),[1]*4,2)
 return n,cs

def main():
 start=time.monotonic(); records=[]; seen=set()
 for cat in ['fractional triangle packing','Latin square order 2','binary flow conservation','binary matrix margins','one-in-three signed','balanced 4-uniform hypergraph']:
  for k in range(20):
   if time.monotonic()-start>15: break
   n,cs=gen(cat,k); key=(n,tuple(sorted(set((tuple(sorted(zip(i,w))),b) for i,w,b in cs))))
   if key in seen: continue
   seen.add(key)
   sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=b for ids,ws,b in cs) for x in product((0,1),repeat=n))
   t=time.monotonic(); eqs=encode(n,cs); s=ILPClosure(n,eqs); elapsed=time.monotonic()-t
   records.append(dict(family=cat,n=n,constraints=cs,truth='SAT' if sat else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,multiplications=s.multiplications,seconds=elapsed))
  print(cat,collections.Counter((a['truth'],a['verdict']) for a in records if a['family']==cat),flush=True)
 Path(__file__).with_name('ilp_structural_results.json').write_text(json.dumps(records,indent=2)); print('total',len(records),'seconds',time.monotonic()-start,flush=True)
if __name__=='__main__': main()
