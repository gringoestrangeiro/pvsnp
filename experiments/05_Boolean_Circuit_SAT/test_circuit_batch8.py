import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve,DEGREE
R=random.Random(120518)
KINDS=['parity_and_mesh','nor_cascade','xnor_equality_mesh','mixed_reconvergence','product_xor_tree','nand_diamond_mesh']
def generate(kind):
 m=5; gates=[]
 a,b,c,d,e=R.sample(range(m),m)
 def g(op,a,b):
  assert a!=b; gates.append((op,a,b));return m+len(gates)-1
 if kind=='parity_and_mesh':
  u=g('XOR',a,b);v=g('XOR',c,d);w=g('AND',u,v);x=g('XOR',u,e);y=g('AND',v,e);z=g('OR',x,y);t=g('XOR',w,z);q=g('AND',t,b);g('XOR',q,c)
 elif kind=='nor_cascade':
  u=g('NOR',a,b);v=g('NOR',b,c);w=g('NOR',u,v);x=g('NOR',w,d);y=g('NOR',v,e);z=g('NOR',x,y);t=g('NOR',z,a);q=g('NOR',t,u);g('NOR',q,y)
 elif kind=='xnor_equality_mesh':
  u=g('XNOR',a,b);v=g('XNOR',b,c);w=g('XNOR',c,d);x=g('XNOR',d,e);y=g('AND',u,w);z=g('AND',v,x);t=g('XOR',y,z);q=g('XNOR',u,x);g('OR',t,q)
 elif kind=='mixed_reconvergence':
  u=g('AND',a,b);v=g('XOR',a,c);w=g('NOR',u,v);x=g('XOR',w,d);y=g('OR',w,e);z=g('NAND',x,y);t=g('AND',z,v);q=g('XNOR',t,u);g('AND',q,x)
 elif kind=='product_xor_tree':
  u=g('AND',a,b);v=g('AND',a,c);w=g('AND',b,d);x=g('AND',c,e);y=g('XOR',u,v);z=g('XOR',w,x);t=g('AND',y,z);q=g('XOR',t,e);g('XNOR',q,d)
 else:
  u=g('NAND',a,b);v=g('NAND',u,c);w=g('NAND',u,d);x=g('NAND',v,w);y=g('NAND',x,e);z=g('NAND',v,e);t=g('NAND',y,z);q=g('NAND',t,a);g('NAND',q,w)
 return m,gates

def main():
 root=Path(__file__).parent;p=root/'quartic_bridge_SAT.py';h=hashlib.sha256(p.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for f in root.glob('circuit_batch[1-7]_results.json'):
  old=json.loads(f.read_text());assert h==old['engine_sha256'];seen.update(json.dumps([r['inputs'],r['gates'],r['targets']]) for r in old['results'])
 for kind in KINDS:
  for k in range(4):
   wanted=k%2==0
   for attempt in range(1000):
    m,gates=generate(kind);n=m+len(gates);assert n==14
    targets=sorted((i,R.randrange(2)) for i in R.sample(range(m,n),4))
    key=json.dumps([m,gates,targets])
    if key in seen:continue
    truth=False
    for inp in itertools.product((0,1),repeat=m):
     x=list(inp)
     for op,a,b in gates:x.append(OPS[op](x[a],x[b]))
     if all(x[i]==v for i,v in targets):truth=True;break
    if truth==wanted:break
   else:raise RuntimeError('generation budget exhausted')
   seen.add(key)
   res=solve(n,encode(m,gates,targets),[(0,1)]*n,lambda x:valid(m,gates,targets,x))
   if res['verdict']=='SAT':assert valid(m,gates,targets,res['witness'])
   results.append(dict(kind=kind,n=n,inputs=m,gates=gates,targets=targets,truth='SAT' if truth else 'UNSAT',**res))
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h and DEGREE==4
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(root/'circuit_batch8_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
