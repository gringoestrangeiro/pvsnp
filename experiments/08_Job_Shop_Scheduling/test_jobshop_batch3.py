import itertools as I, random, time, json, hashlib
from pathlib import Path
from quartic_bridge_SAT import solve,binary_equations,DEGREE
ROOT=Path(__file__).parent

def windows(jobs,H):
 return [(j,k,m,d,list(range(sum(v for _,v in job[:k]),H-sum(v for _,v in job[k:])+1))) for j,job in enumerate(jobs) for k,(m,d) in enumerate(job)]
def valid(ops,starts):
 for a,(j,k,m,d,_) in enumerate(ops):
  for b,(l,r,p,e,_) in enumerate(ops):
   if j==l and r==k+1 and starts[a]+d>starts[b]: return False
   if a<b and m==p and starts[a]<starts[b]+e and starts[b]<starts[a]+d:return False
 return True
def oracle(jobs,H):
 ops=windows(jobs,H)
 return any(valid(ops,s) for s in I.product(*(o[4] for o in ops)))
def encode(jobs,H):
 ops=windows(jobs,H); idx={}; n=0
 for a,o in enumerate(ops):
  for t in o[4]:idx[a,t]=n;n+=1
 eq=binary_equations(n)
 for a,o in enumerate(ops):
  vs=[idx[a,t] for t in o[4]];eq.append({():2,**{(v,):1 for v in vs}})
  eq.extend({(v,w):1} for v,w in I.combinations(vs,2))
 for a,(j,k,m,d,ts) in enumerate(ops):
  for b,(l,r,p,e,us) in enumerate(ops):
   for t,u in I.product(ts,us):
    if (j==l and r==k+1 and t+d>u) or (a<b and m==p and t<u+e and u<t+d):eq.append({tuple(sorted((idx[a,t],idx[b,u]))):1})
 def validator(x):
  ss=[[t for t in o[4] if x[idx[a,t]]] for a,o in enumerate(ops)]
  return all(len(s)==1 for s in ss) and valid(ops,[s[0] for s in ss])
 return n,eq,validator

def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25' and DEGREE==4
 R=random.Random(99481);seen={(tuple(tuple(tuple(op) for op in job) for job in r["jobs"]),r["horizon"]) for b in (1,2) for r in json.loads((ROOT/f"jobshop_batch{b}_results.json").read_text())["results"]};rows=[];start=time.perf_counter()
 for kind,routes in [('crossed_long', [[0, 1, 2], [2, 0, 1]]), ('three_reentrant', [[0, 1, 0], [1], [0]]), ('shared_first', [[0, 1], [0, 2], [0]]), ('four_machine', [[0, 1, 2, 3], [0, 1, 2, 3]]), ('three_job_chain', [[0, 1], [1, 2], [1, 3]]), ('single_machine_mix', [[0], [0], [0]])]:
  for want in [True,False]*2:
   for _ in range(10000):
    jobs=tuple(tuple((m,R.randint(1,3)) for m in route) for route in routes); H=R.randint(4,9);key=(jobs,H)
    if key in seen or any(not o[4] for o in windows(jobs,H)):continue
    n,eq,val=encode(jobs,H)
    if n>18 or oracle(jobs,H)!=want:continue
    break
   else: raise RuntimeError((kind,want))
   seen.add(key);r=solve(n,eq,[(0,1)]*n,val);rows.append(dict(kind=kind,jobs=jobs,horizon=H,variables=n,truth='SAT' if want else 'UNSAT',**r));print(kind,n,rows[-1]['truth'],r['verdict'],round(r['seconds'],3),flush=True)
   assert hashlib.sha256(path.read_bytes()).hexdigest()==h
   (ROOT/'jobshop_batch3_results.json').write_text(json.dumps(dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows),indent=2))
if __name__=='__main__':main()
