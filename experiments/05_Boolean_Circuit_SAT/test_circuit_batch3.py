import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve
R=random.Random(120513)
KINDS=['majority_vote','one_hot_detector','carry_select','dual_rail','masked_parity','priority_encoder']
def generate(kind,k):
 m=4; gates=[]
 def g(op,a,b):
  assert a!=b
  gates.append((op,a,b));return m+len(gates)-1
 a,b,c,d=R.sample(range(m),4)
 if kind=='majority_vote':
  u=g('AND',a,b);v=g('OR',a,b);w=g('AND',v,c);o=g('OR',u,w)
 elif kind=='one_hot_detector':
  u=g('XOR',a,b);v=g('XOR',u,c);w=g('AND',a,b);z=g('AND',w,c);o=g('AND',v,g('NAND',z,d))
 elif kind=='carry_select':
  u=g('AND',a,b);v=g('XOR',a,b);w=g('AND',v,c);z=g('OR',u,w);o=g('XOR',z,d)
 elif kind=='dual_rail':
  u=g('NOR',a,b);v=g('OR',a,b);w=g('AND',u,c);z=g('AND',v,d);o=g('OR',w,z)
 elif kind=='masked_parity':
  u=g('AND',a,c);v=g('AND',b,d);w=g('XOR',u,v);z=g('XOR',a,b);o=g('XNOR',w,z)
 else:
  u=g('NOR',a,b);v=g('AND',u,c);w=g('OR',a,v);o=g('AND',w,d)
 targets=[(o,k%2)]
 if k%3!=0:targets.append((R.randrange(o),R.randrange(2)))
 if k%2==0:targets.extend((i,R.randrange(2)) for i in R.sample(range(m),2))
 return m,gates,sorted(set(targets))
def main():
 path=Path(__file__).with_name('quartic_bridge_SAT.py');h=hashlib.sha256(path.read_bytes()).hexdigest();seen=set()
 for f in ['circuit_batch1_results.json','circuit_batch2_results.json']:
  old=json.loads(Path(f).read_text());assert h==old['engine_sha256'];seen.update(json.dumps([r['inputs'],r['gates'],r['targets']]) for r in old['results'])
 results=[];start=time.perf_counter()
 for kind in KINDS:
  for k in range(12):
   for _ in range(1000):
    m,gates,targets=generate(kind,k);key=json.dumps([m,gates,targets])
    if key not in seen:seen.add(key);break
   else:raise RuntimeError('duplicate budget')
   n=m+len(gates);truth=False
   for inp in itertools.product((0,1),repeat=m):
    x=list(inp)
    for op,a,b in gates:x.append(OPS[op](x[a],x[b]))
    if all(x[i]==v for i,v in targets):truth=True;break
   res=solve(n,encode(m,gates,targets),[(0,1)]*n,lambda x:valid(m,gates,targets,x))
   if res['verdict']=='SAT':assert valid(m,gates,targets,res['witness'])
   results.append(dict(kind=kind,n=n,inputs=m,gates=gates,targets=targets,truth='SAT' if truth else 'UNSAT',**res))
  print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
 assert hashlib.sha256(path.read_bytes()).hexdigest()==h
 out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results)
 Path('circuit_batch3_results.json').write_text(json.dumps(out,indent=2));print('total',Counter((r['truth'],r['verdict']) for r in results),'solver',sum(r['seconds'] for r in results),'wall',out['wall_seconds'],'hash',h)
if __name__=='__main__':main()
