from test_subset_sum_batch1 import encode,truth,solve,DEGREE,ROOT
import random,time,json,hashlib
from collections import Counter
R=random.Random(6281)
old=json.loads((ROOT/'subset_sum_batch1_results.json').read_text()); seen={(tuple(sorted(r['weights'])),r['target']) for r in old['results']}
p=ROOT/'quartic_bridge_SAT.py'; h=hashlib.sha256(p.read_bytes()).hexdigest(); assert h==old['engine_sha256']; rows=[]; start=time.perf_counter()
for kind in ['consecutive','paired','powers_of_two','common_offset','coprime_pool','ternary_boundary']:
 for wanted in [True,False,True,False]:
  for attempt in range(10000):
   if kind=='consecutive': w=R.sample(range(9,24),8)
   elif kind=='paired': w=[a+b for a in R.sample(range(5,25),4) for b in (0,1)]
   elif kind=='powers_of_two': w=[2**i+R.randrange(3) for i in range(6)]
   elif kind=='common_offset': w=[R.randint(30,40) for _ in range(8)]
   elif kind=='coprime_pool': w=R.sample([7,11,13,17,19,23,29,31,37,41,43],8)
   else: w=[R.choice([8,9,10,26,27,28,80,81,82]) for _ in range(6)]
   R.shuffle(w); t=sum(a for a in w if R.randrange(2))
   if not wanted: t+=R.choice([-5,-3,-2,-1,1,2,3,5])
   key=(tuple(sorted(w)),t)
   if 0<t<sum(w) and key not in seen and truth(w,t)==wanted: break
  else: raise RuntimeError(kind)
  seen.add(key); k,eq,dom=encode(w,t); res=solve(k,eq,dom,lambda x:sum(a*b for a,b in zip(w,x))==t)
  if res['verdict']=='SAT': assert sum(a*b for a,b in zip(w,res['witness']))==t
  rows.append(dict(kind=kind,weights=w,target=t,variables=k,truth='SAT' if wanted else 'UNSAT',**res))
 print(kind,Counter((r['truth'],r['verdict']) for r in rows if r['kind']==kind),flush=True)
assert DEGREE==4 and hashlib.sha256(p.read_bytes()).hexdigest()==h
out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows); (ROOT/'subset_sum_batch2_results.json').write_text(json.dumps(out,indent=2)); print(Counter((r['truth'],r['verdict']) for r in rows),sum(r['seconds'] for r in rows),out['wall_seconds'],min(r['variables'] for r in rows),max(r['variables'] for r in rows),h)
