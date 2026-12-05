from test_ilp_extended_large import ILPClosure, encode
from itertools import product, combinations
import random,time,json,collections
from pathlib import Path
r=random.Random(612051)
def eq(ids,w,b): return [(ids,w,b),(ids,[-a for a in w],-b)]
def gen(cat,k):
 n=12; cs=[]
 if cat=='Tseitin cubic parity':
  # Cube graph, edge variables, parity at vertices encoded as forbidden triples.
  edges=[(v,v^(1<<j)) for v in range(8) for j in range(3) if v<v^(1<<j)]
  for v in range(8):
   ids=[i for i,e in enumerate(edges) if v in e]; parity=r.randrange(2)
   for a in product((0,1),repeat=3):
    if sum(a)%2!=parity: cs.append((ids,[2*x-1 for x in a],sum(a)-1))
 elif cat=='random 4-SAT':
  n=10
  for _ in range(65+k*3):
   ids=r.sample(range(n),4); a=[r.randrange(2) for i in ids]; cs.append((ids,[2*x-1 for x in a],sum(a)-1))
 elif cat=='binary code distance':
  for _ in range(16+k%5):
   ids=r.sample(range(n),4); a=[r.randrange(2) for i in ids]; cs.append((ids,[2*x-1 for x in a],sum(a)-2))
 elif cat=='overlapping exact weighted sums':
  for _ in range(7+k%5):
   ids=r.sample(range(n),4); w=[r.randint(1,7) for i in ids]; b=r.choice([sum(a*x for a,x in zip(w,v)) for v in product((0,1),repeat=4)]); cs+=eq(ids,w,b)
 elif cat=='disjunctive scheduling':
  # Three jobs, four possible start slots each, plus random pairwise incompatibilities.
  for i in range(3): cs+=eq(list(range(4*i,4*i+4)),[1]*4,1)
  pairs=[(i,j) for i,j in combinations(range(n),2) if i//4!=j//4]
  for i,j in r.sample(pairs,20+k): cs.append(([i,j],[1,1],1))
 elif cat=='signed balanced cuts':
  n=10
  for _ in range(12+k):
   ids=r.sample(range(n),4); w=[r.choice([-1,1]) for i in ids]; cs.append((ids,w,1-w.count(-1))); 
 return n,cs

def main():
 start=time.monotonic(); records=[]; seen=set()
 for cat in ['Tseitin cubic parity','random 4-SAT','binary code distance','overlapping exact weighted sums','disjunctive scheduling','signed balanced cuts']:
  for k in range(12):
   if time.monotonic()-start>18: break
   n,cs=gen(cat,k); key=(n,tuple(sorted(set((tuple(sorted(zip(i,w))),b) for i,w,b in cs))))
   if key in seen: continue
   seen.add(key)
   sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=b for ids,ws,b in cs) for x in product((0,1),repeat=n))
   t=time.monotonic(); s=ILPClosure(n,encode(n,cs)); elapsed=time.monotonic()-t
   records.append(dict(family=cat,n=n,constraints=cs,truth='SAT' if sat else 'UNSAT',verdict='UNSAT' if s.refuted else 'UNDECIDED',queue_empty=not s.queue,multiplications=s.multiplications,seconds=elapsed))
  print(cat,collections.Counter((a['truth'],a['verdict']) for a in records if a['family']==cat),flush=True)
 Path(__file__).with_name('ilp_adversarial_results.json').write_text(json.dumps(records,indent=2)); print('total',len(records),'seconds',time.monotonic()-start,flush=True)
if __name__=='__main__': main()
