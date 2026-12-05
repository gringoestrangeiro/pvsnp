import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve
R=random.Random(120517)
KINDS=['or_distributivity','and_distributivity','xor_associativity','absorption','consensus','parity_permutation']
def generate(kind,k):
 m=5; gates=[]
 def g(op,a,b):
  assert a!=b;gates.append((op,a,b));return m+len(gates)-1
 a,b,c,d,e=R.sample(range(m),m)
 if kind=='or_distributivity':
  u=g('OR',b,c);v=g('AND',a,u);w=g('AND',a,b);x=g('AND',a,c);y=g('OR',w,x)
 elif kind=='and_distributivity':
  u=g('AND',b,c);v=g('OR',a,u);w=g('OR',a,b);x=g('OR',a,c);y=g('AND',w,x)
 elif kind=='xor_associativity':
  u=g('XOR',a,b);v=g('XOR',u,c);w=g('XOR',b,c);x=g('XOR',a,w);y=x; g('OR',x,v)
 elif kind=='absorption':
  u=g('OR',a,b);v=g('AND',a,u);w=g('AND',a,c);x=g('OR',a,w);y=x;g('XOR',d,e)
 elif kind=='consensus':
  u=g('AND',a,b);w=g('NOR',a,d);x=g('AND',w,c);v=g('OR',u,x);y=g('OR',v,u)
 else:
  u=g('XOR',a,b);v=g('XOR',u,c);w=g('XOR',c,a);x=g('XOR',w,b);y=x;g('AND',d,e)
 # compare the two signals after a shared mask; output 1 is infeasible for equivalent branches
 p=g('XOR',v,d);q=g('XOR',y,d);z=g('XOR',p,q);g('OR',z,e)
 assert len(gates)==9
 return m,gates,[(z,k%2),(13,1)]
def main():
 p=Path('quartic_bridge_SAT.py');h=hashlib.sha256(p.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for f in Path('.').glob('circuit_batch[1-6]_results.json'):
  old=json.loads(f.read_text());assert h==old['engine_sha256'];seen.update(json.dumps([r['inputs'],r['gates'],r['targets']]) for r in old['results'])
 for kind in KINDS:
  for k in range(4):
   while True:
    m,gates,targets=generate(kind,k);key=json.dumps([m,gates,targets])
    if key not in seen:seen.add(key);break
   truth=False
   for inp in itertools.product((0,1),repeat=m):
    x=list(inp)
    for op,a,b in gates:x.append(OPS[op](x[a],x[b]))
    if all(x[i]==v for i,v in targets):truth=True;break
   n=m+len(gates);assert n==14
   res=solve(n,encode(m,gates,targets),[(0,1)]*n,lambda x:valid(m,gates,targets,x))
   if res['verdict']=='SAT':assert valid(m,gates,targets,res['witness'])
   results.append(dict(kind=kind,n=n,inputs=m,gates=gates,targets=targets,truth='SAT' if truth else 'UNSAT',**res))
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);Path('circuit_batch7_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
