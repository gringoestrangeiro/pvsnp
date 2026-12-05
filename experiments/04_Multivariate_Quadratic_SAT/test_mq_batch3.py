import random,json,time,hashlib,itertools
from pathlib import Path
from quartic_bridge_SAT import solve
from test_mq_batch1 import val,encode
R=random.Random(120503)
KINDS=['selector_mux','quadratic_path','disjoint_and_xor','complete_four_products','alternating_linear_quadratic','quadratic_recurrence']
def generate(kind,n,k):
    w=[R.randrange(2) for _ in range(n)]; eq=[]
    for j in range(n+2):
        a,b,c,d=R.sample(range(n),4)
        if kind=='selector_mux': t=[(a,b),(a,c),(c,),(d,)]
        elif kind=='quadratic_path': t=[(a,b),(b,c),(c,d)]
        elif kind=='disjoint_and_xor': t=[(a,b),(c,d),(a,),(d,)]
        elif kind=='complete_four_products': t=list(itertools.combinations([a,b,c,d],2))
        elif kind=='alternating_linear_quadratic': t=[(a,b),(c,),(d,)] if j%2 else [(a,),(b,),(c,),(d,)]
        else: t=[(j%n,),( (j+1)%n,(j+2)%n),((j+3)%n,)]
        rhs=sum(all(w[i] for i in q) for q in t)%2 if k%2==0 else R.randrange(2)
        eq.append((t,rhs))
    return eq
def key(eq):return tuple(sorted((tuple(sorted(tuple(sorted(t)) for t in ts)),b) for ts,b in eq))
def main():
    results=[]; start=time.perf_counter(); seen=set()
    for i in (1,2):
        for r in json.loads(Path(f'mq_batch{i}_results.json').read_text())['results']:seen.add(key(r['equations']))
    for kind in KINDS:
        for k in range(12):
            n=8+k%3
            while True:
                eq=generate(kind,n,k); q=key(eq)
                if q not in seen:seen.add(q);break
            oracle=any(all(val(e,x) for e in eq) for x in itertools.product((0,1),repeat=n))
            res=solve(n,encode(n,eq),[(0,1)]*n,lambda x:all(val(e,x) for e in eq))
            if res['verdict']=='SAT':assert all(val(e,res['witness']) for e in eq)
            results.append(dict(kind=kind,n=n,equations=eq,truth='SAT' if oracle else 'UNSAT',**res))
    out=dict(engine_sha256=hashlib.sha256(Path('quartic_bridge_SAT.py').read_bytes()).hexdigest(),wall_seconds=time.perf_counter()-start,results=results)
    Path('mq_batch3_results.json').write_text(json.dumps(out,indent=2))
    for kind in KINDS:
        print(kind,[(t,v,sum(r['kind']==kind and r['truth']==t and r['verdict']==v for r in results)) for t in ['SAT','UNSAT'] for v in ['SAT','UNSAT','UNDECIDED']])
    print('wall',out['wall_seconds'],'solver',sum(r['seconds'] for r in results),'hash',out['engine_sha256'])
if __name__=='__main__':main()
