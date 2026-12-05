import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve,DEGREE
R=random.Random(120519)
KINDS=['ripple_borrow','conditional_inversion','exclusive_enable','carry_save','dual_threshold','shared_mask_miter']
def generate(kind):
 m=5; gates=[]
 a,b,c,d,e=R.sample(range(m),m)
 def g(op,a,b):
  assert a!=b; gates.append((op,a,b));return m+len(gates)-1
 if kind=='ripple_borrow':
  u=g('XNOR',a,b);v=g('NOR',a,u);w=g('AND',u,c);x=g('OR',v,w);y=g('XNOR',d,e);z=g('NOR',d,y);t=g('AND',y,x);q=g('OR',z,t);g('XOR',q,x)
 elif kind=='conditional_inversion':
  u=g('XOR',a,e);v=g('XOR',b,e);w=g('XNOR',c,e);x=g('AND',u,v);y=g('OR',v,w);z=g('XOR',x,y);t=g('AND',z,d);q=g('XOR',t,e);g('NOR',q,w)
 elif kind=='exclusive_enable':
  u=g('XOR',a,b);v=g('XOR',c,d);w=g('AND',u,e);x=g('AND',v,e);y=g('XOR',w,x);z=g('OR',u,v);t=g('NAND',z,e);q=g('AND',y,t);g('OR',q,w)
 elif kind=='carry_save':
  u=g('XOR',a,b);v=g('AND',a,b);w=g('AND',u,c);x=g('OR',v,w);y=g('XOR',u,c);z=g('XOR',d,e);t=g('AND',y,z);q=g('XOR',x,t);g('XNOR',q,y)
 elif kind=='dual_threshold':
  u=g('AND',a,b);v=g('OR',a,b);w=g('AND',c,d);x=g('OR',c,d);y=g('OR',u,w);z=g('AND',v,x);t=g('AND',y,z);q=g('OR',t,e);g('XOR',q,z)
 else:
  u=g('AND',a,e);v=g('AND',b,e);w=g('XOR',u,v);x=g('XOR',a,b);y=g('AND',x,e);z=g('XOR',w,y);t=g('OR',c,d);q=g('AND',z,t);g('XNOR',q,t)
 return m,gates

def main():
 root=Path(__file__).parent;p=root/'quartic_bridge_SAT.py';h=hashlib.sha256(p.read_bytes()).hexdigest();seen=set();results=[];start=time.perf_counter()
 for f in root.glob('circuit_batch[1-8]_results.json'):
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
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results);(root/'circuit_batch9_results.json').write_text(json.dumps(out,indent=2));print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h)
if __name__=='__main__':main()
