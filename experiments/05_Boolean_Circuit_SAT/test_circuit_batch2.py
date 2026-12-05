import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from test_circuit_batch1 import OPS,encode,valid
from quartic_bridge_SAT import solve
R=random.Random(120512)
KINDS=['multiplexer','half_adder_chain','comparator','demorgan_equivalence','parity_reconvergence','two_bit_product']
def generate(kind,k):
    m=4; gates=[]
    def g(op,a,b):
        assert a!=b
        gates.append((op,a,b));return m+len(gates)-1
    a,b,c,d=R.sample(range(m),4)
    if kind=='multiplexer':
        # s*a OR (~s)*b, using NAND(s,a) and OR(s,~b) via XNOR with pinned d
        ns=g('XNOR',c,d);u=g('AND',c,a);v=g('AND',ns,b);o=g('OR',u,v); extra=[(d,0)]
    elif kind=='half_adder_chain':
        u=g('XOR',a,b);v=g('AND',a,b);w=g('XOR',u,c);z=g('AND',u,c);o=g('OR',v,z);extra=[(w,R.randrange(2))]
    elif kind=='comparator':
        u=g('XNOR',a,c);v=g('XNOR',b,d);o=g('AND',u,v);extra=[(u,R.randrange(2))] if k%2 else []
    elif kind=='demorgan_equivalence':
        u=g('AND',a,b);v=g('NAND',a,b);o=g('XOR',u,v);extra=[]
    elif kind=='parity_reconvergence':
        u=g('XOR',a,b);v=g('XOR',b,c);w=g('XOR',u,v);z=g('XOR',a,c);o=g('XNOR',w,z);extra=[]
    else:
        u=g('AND',a,c);v=g('AND',a,d);w=g('AND',b,c);z=g('AND',b,d);o=g('XOR',v,w);extra=[(u,R.randrange(2)),(z,R.randrange(2))]
    targets=extra+[(o,k%2)]
    if k%3==0: targets.append((R.randrange(m),R.randrange(2)))
    if k%5==0: targets.append((R.randrange(m),R.randrange(2)))
    return m,gates,sorted(set(targets))
def main():
    path=Path(__file__).with_name('quartic_bridge_SAT.py');h=hashlib.sha256(path.read_bytes()).hexdigest();old=json.loads(Path('circuit_batch1_results.json').read_text());assert h==old['engine_sha256'];seen={json.dumps([r['inputs'],r['gates'],r['targets']]) for r in old['results']};results=[];start=time.perf_counter()
    for kind in KINDS:
        for k in range(12):
            for _ in range(1000):
                m,gates,targets=generate(kind,k);key=json.dumps([m,gates,targets]);
                if key not in seen:seen.add(key);break
            else:raise RuntimeError('duplicate budget')
            n=m+len(gates)
            # Independent truth oracle: evaluate the acyclic circuit for every primary input.
            truth=False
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
    Path('circuit_batch2_results.json').write_text(json.dumps(out,indent=2))
    print('total',Counter((r['truth'],r['verdict']) for r in results),'solver',sum(r['seconds'] for r in results),'wall',out['wall_seconds'],'hash',h)
if __name__=='__main__':main()
