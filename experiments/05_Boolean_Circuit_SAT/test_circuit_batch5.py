import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve
R=random.Random(120515)
KINDS=['deep_mixed','dual_parity_miter','shared_fanout','arithmetic_products','reconvergent','random_dag']
def generate(kind,k):
 m=5; gates=[]
 def g(op,a,b):
  assert a!=b; gates.append((op,a,b));return m+len(gates)-1
 a,b,c,d,e=R.sample(range(m),m)
 if kind=='deep_mixed':
  u=g('XOR',a,b)
  for j in range(8): u=g(R.choice(list(OPS)),u,R.randrange(m))
 elif kind=='dual_parity_miter':
  u=g('XOR',a,b);v=g('XOR',c,d);w=g('XOR',u,v);x=g('XOR',w,e);y=g('XOR',a,c);z=g('XOR',b,e);t=g('XOR',y,z);q=g('XOR',t,d);g('XOR',x,q)
 elif kind=='shared_fanout':
  u=g('AND',a,b);v=g('XOR',u,c);w=g('OR',u,d);x=g('NAND',u,e);y=g('XOR',v,w);z=g('AND',w,x);t=g('OR',y,z);q=g('XOR',t,v);g('AND',q,x)
 elif kind=='arithmetic_products':
  u=g('AND',a,c);v=g('AND',a,d);w=g('AND',b,c);x=g('AND',b,d);y=g('XOR',v,w);z=g('AND',v,w);t=g('XOR',x,z);q=g('XOR',y,e);g('OR',t,q)
 elif kind=='reconvergent':
  u=g('OR',a,b);v=g('AND',u,c);w=g('NAND',u,d);x=g('XOR',v,w);y=g('OR',x,e);z=g('AND',v,e);t=g('XOR',y,z);q=g('OR',t,w);g('XNOR',q,v)
 else:
  for j in range(9):g(R.choice(list(OPS)),*R.sample(range(m+j),2))
 targets=[(13,k%2)]
 if k%3: targets.append((R.randrange(13),R.randrange(2)))
 if k%2==0:targets.extend((i,R.randrange(2)) for i in R.sample(range(m),2))
 return m,gates,sorted(set(targets))
def main():
 p=Path(__file__).with_name('quartic_bridge_SAT.py');h=hashlib.sha256(p.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for f in Path('.').glob('circuit_batch[1-4]_results.json'):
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);Path('circuit_batch5_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
