import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve
R=random.Random(120516)
KINDS=['carry_propagation','demorgan_miter','crossed_selectors','product_parity','masked_comparator','random_nand']
def generate(kind,k):
 m=5; gates=[]
 def g(op,a,b):
  assert a!=b; gates.append((op,a,b));return m+len(gates)-1
 a,b,c,d,e=R.sample(range(m),m)
 if kind=='carry_propagation':
  u=g('XOR',a,b);v=g('AND',a,b);w=g('AND',u,c);x=g('OR',v,w);y=g('XOR',d,e);z=g('AND',d,e);t=g('AND',x,y);q=g('OR',z,t);g('XOR',q,u)
 elif kind=='demorgan_miter':
  u=g('NAND',a,b);v=g('NOR',c,d);w=g('AND',u,v);x=g('OR',a,b);y=g('AND',c,d);z=g('NOR',x,y);t=g('XOR',w,e);q=g('XOR',z,e);g('XNOR',t,q)
 elif kind=='crossed_selectors':
  u=g('AND',a,b);v=g('NOR',a,c);w=g('OR',u,v);x=g('AND',w,d);y=g('NAND',w,e);z=g('XOR',x,y);t=g('AND',z,b);q=g('OR',t,c);g('XOR',q,w)
 elif kind=='product_parity':
  u=g('AND',a,b);v=g('AND',b,c);w=g('AND',c,d);x=g('AND',d,e);y=g('AND',e,a);z=g('XOR',u,v);t=g('XOR',w,x);q=g('XOR',z,t);g('XOR',q,y)
 elif kind=='masked_comparator':
  u=g('XNOR',a,b);v=g('XNOR',c,d);w=g('AND',u,v);x=g('XOR',a,c);y=g('AND',x,e);z=g('OR',w,y);t=g('NAND',b,d);q=g('AND',z,t);g('XNOR',q,e)
 else:
  for j in range(9):g('NAND',*R.sample(range(m+j),2))
 targets=[(13,k%2)]
 if k%3: targets.append((R.randrange(13),R.randrange(2)))
 if k%2==0:targets.extend((i,R.randrange(2)) for i in R.sample(range(m),2))
 return m,gates,sorted(set(targets))
def main():
 p=Path(__file__).with_name('quartic_bridge_SAT.py');h=hashlib.sha256(p.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for f in Path('.').glob('circuit_batch[1-5]_results.json'):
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);Path('circuit_batch6_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
