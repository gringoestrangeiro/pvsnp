import importlib.util, itertools, random, time, collections
spec=importlib.util.spec_from_file_location('bridge','/mnt/data/quartic_bridge(1).py'); b=importlib.util.module_from_spec(spec); spec.loader.exec_module(b)
# Preserve closure operations; replace only initial equations.
class ILPClosure(b.Closure4):
 def __init__(self,n,eqs):
  super().__init__(n,[])
  for p in eqs: self.insert(*self.bits(p))
  while self.queue and not self.refuted:
   j=self.queue.popleft(); a,c=self.rows[j]
   for v in range(n):
    self.insert(*self.times_var(a,c,v)); self.multiplications+=1
    if self.refuted: break
# Encode bounded-width integer inequalities exactly by forbidding violating local assignments.
def encode(n, constraints):
 eqs=[{(i,i):1,(i,):2} for i in range(n)]
 for ids,weights,rhs in constraints:
  for vals in itertools.product((0,1),repeat=len(ids)):
   if sum(a*x for a,x in zip(weights,vals))<=rhs: continue
   p={():1}
   for i,x in zip(ids,vals): p=b.multiply(p,{(i,):1} if x else {():1,(i,):2})
   eqs.append(p)
 return eqs

def run():
 rng=random.Random(2027); results=collections.Counter(); start=time.monotonic()
 for cat in ['cover','exact','mixed','knapsack','random','contradictory']:
  for k in range(30):
   n=8+k%9; cs=[]
   for _ in range(10):
    ids=rng.sample(range(n),4); w=[1]*4
    if cat=='cover': cs.append((ids,[-1]*4,-1))
    elif cat=='exact': cs.extend([(ids,w,1),(ids,[-1]*4,-1)])
    elif cat=='mixed': cs.append((ids,[rng.choice([-3,-2,1,2]) for i in ids],rng.randint(-2,3)))
    elif cat=='knapsack': cs.append((ids,[rng.randint(1,5) for i in ids],rng.randint(2,7)))
    else: cs.append((ids,w,rng.randint(0,2)))
   if cat=='contradictory': cs.extend([([0],[1],0),([0],[-1],-1)])
   sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=r for ids,ws,r in cs) for x in itertools.product((0,1),repeat=n))
   s=ILPClosure(n,encode(n,cs)); verdict='UNSAT' if s.refuted else 'UNDECIDED'; results[cat,sat,verdict]+=1
  print(cat,[(key[1:],v) for key,v in results.items() if key[0]==cat],flush=True)
 print('seconds',time.monotonic()-start)
if __name__=='__main__': run()
