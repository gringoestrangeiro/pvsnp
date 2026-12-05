import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from quartic_bridge_SAT import solve,binary_equations
R=random.Random(120511)
OPS={'AND':lambda a,b:a&b,'OR':lambda a,b:a|b,'XOR':lambda a,b:a^b,'NAND':lambda a,b:1-(a&b),'NOR':lambda a,b:1-(a|b),'XNOR':lambda a,b:1-(a^b)}
KINDS=['and_or_tree','xor_parity','nand_nor_network','shared_fanout','mixed_gate_dag','reconvergent_diamond']
def generate(kind,k):
    m=4+k%2; gates=[]
    def gate(op,a,b):
        gates.append((op,a,b));return m+len(gates)-1
    if kind=='and_or_tree':
        a,b,c,d=R.sample(range(m),4);u=gate('AND',a,b);v=gate('OR',c,d);gate(R.choice(['AND','OR']),u,v)
    elif kind=='xor_parity':
        ids=R.sample(range(m),m);u=ids[0]
        for v in ids[1:]:u=gate(R.choice(['XOR','XNOR']),u,v)
    elif kind=='nand_nor_network':
        for j in range(5):gate(R.choice(['NAND','NOR']),*R.sample(range(m+j),2))
    elif kind=='shared_fanout':
        u=gate(R.choice(list(OPS)),*R.sample(range(m),2));v=gate(R.choice(list(OPS)),u,R.randrange(m));w=gate(R.choice(list(OPS)),u,R.randrange(m));gate(R.choice(list(OPS)),v,w)
    elif kind=='mixed_gate_dag':
        for j in range(5):gate(R.choice(list(OPS)),*R.sample(range(m+j),2))
    else:
        a,b,c,d=R.sample(range(m),4);u=gate(R.choice(list(OPS)),a,b);v=gate(R.choice(list(OPS)),u,c);w=gate(R.choice(list(OPS)),u,d);gate(R.choice(list(OPS)),v,w)
    # Output assertion and, on alternating cases, an additional signal assertion.
    targets=[(m+len(gates)-1,R.randrange(2))]
    if k%2:targets.append((R.randrange(m+len(gates)-1),R.randrange(2)))
    if k%3==0:targets.extend((i,R.randrange(2)) for i in R.sample(range(m),2))
    return m,gates,sorted(targets)
def encode(m,gates,targets):
    eq=binary_equations(m+len(gates))
    # Truth function coefficients via finite differences, exact on Boolean inputs.
    for j,(op,a,b) in enumerate(gates):
        f=OPS[op]; c=f(0,0);u=f(1,0)-c;v=f(0,1)-c;w=f(1,1)-c-u-v
        p={(m+j,):1,():-c,(a,):-u,(b,):-v,tuple(sorted((a,b))):-w}
        eq.append({t:z%3 for t,z in p.items() if z%3})
    eq.extend({(i,):1,**({():2} if v else {})} for i,v in targets)
    return eq
def valid(m,gates,targets,x):
    return all(x[m+j]==OPS[op](x[a],x[b]) for j,(op,a,b) in enumerate(gates)) and all(x[i]==v for i,v in targets)
def main():
    path=Path(__file__).with_name('quartic_bridge_SAT.py'); h=hashlib.sha256(path.read_bytes()).hexdigest(); start=time.perf_counter(); results=[];seen=set()
    for kind in KINDS:
        for k in range(12):
            while True:
                m,gates,targets=generate(kind,k);key=str((m,gates,targets))
                if key not in seen:seen.add(key);break
            n=m+len(gates)
            oracle=any(valid(m,gates,targets,x) for x in itertools.product((0,1),repeat=n))
            res=solve(n,encode(m,gates,targets),[(0,1)]*n,lambda x:valid(m,gates,targets,x))
            if res['verdict']=='SAT':assert valid(m,gates,targets,res['witness'])
            results.append(dict(kind=kind,n=n,inputs=m,gates=gates,targets=targets,truth='SAT' if oracle else 'UNSAT',**res))
        print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
    assert hashlib.sha256(path.read_bytes()).hexdigest()==h
    out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results)
    Path('circuit_batch1_results.json').write_text(json.dumps(out,indent=2))
    print('total',Counter((r['truth'],r['verdict']) for r in results),'solver',sum(r['seconds'] for r in results),'wall',out['wall_seconds'],'hash',h)
    old=json.loads(Path('mq_batch10_results.json').read_text());print('same MQ hash',old['engine_sha256']==h)
if __name__=='__main__':main()
