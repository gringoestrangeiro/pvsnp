import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve,DEGREE
R=random.Random(120520)
KINDS=['priority_encoder','masked_carry','agreement_tree','conditional_parity','inhibit_network','dual_product']
def generate(kind):
 m=5; gates=[]
 a,b,c,d,e=R.sample(range(m),m)
 def g(op,a,b):
  assert a!=b; gates.append((op,a,b));return m+len(gates)-1
 if kind=='priority_encoder':
  u=g('NOR',a,b);v=g('AND',u,c);w=g('OR',a,b);x=g('AND',w,d);y=g('OR',v,x);z=g('XOR',a,c);t=g('AND',z,e);q=g('OR',y,t);g('XNOR',q,w)
 elif kind=='masked_carry':
  u=g('XOR',a,b);v=g('AND',a,b);w=g('AND',u,c);x=g('OR',v,w);y=g('AND',x,d);z=g('XOR',u,c);t=g('AND',z,e);q=g('OR',y,t);g('XOR',q,x)
 elif kind=='agreement_tree':
  u=g('XNOR',a,b);v=g('XNOR',c,d);w=g('AND',u,v);x=g('XNOR',b,c);y=g('AND',x,e);z=g('OR',w,y);t=g('XOR',a,d);q=g('NOR',z,t);g('XOR',q,w)
 elif kind=='conditional_parity':
  u=g('XOR',a,b);v=g('XOR',c,d);w=g('AND',u,e);x=g('NOR',v,e);y=g('XOR',w,x);z=g('XNOR',u,v);t=g('OR',z,e);q=g('AND',y,t);g('XOR',q,x)
 elif kind=='inhibit_network':
  u=g('NAND',a,b);v=g('NOR',c,d);w=g('AND',u,v);x=g('NAND',w,e);y=g('XOR',u,e);z=g('AND',x,y);t=g('NOR',z,v);q=g('OR',t,w);g('XNOR',q,x)
 else:
  u=g('AND',a,b);v=g('AND',c,d);w=g('XOR',u,v);x=g('OR',a,c);y=g('AND',x,e);z=g('XOR',w,y);t=g('NAND',b,d);q=g('AND',z,t);g('OR',q,w)
 return m,gates

def main():
 root=Path(__file__).parent;p=root/'quartic_bridge_SAT.py';h=hashlib.sha256(p.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for f in root.glob('circuit_batch[1-9]_results.json'):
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(root/'circuit_batch10_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
