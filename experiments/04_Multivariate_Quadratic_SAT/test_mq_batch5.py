import random,json,time,hashlib,itertools
from pathlib import Path
from quartic_bridge_SAT import solve
from test_mq_batch1 import val,encode
from test_mq_batch3 import key
R=random.Random(120505)
KINDS=['quadratic_implication','four_variable_symmetric','quadratic_ladder','signed_product_balance','quadratic_star','sparse_quadratic_ring']
def generate(kind,n,k):
    w=[R.randrange(2) for _ in range(n)]; eq=[]
    for j in range(n+1):
        a,b,c,d=R.sample(range(n),4)
        if kind==KINDS[0]: t=[(a,b),(a,c),(a,)]
        elif kind==KINDS[1]: t=list(itertools.combinations([a,b,c,d],2))+[(a,),(b,),(c,),(d,)]
        elif kind==KINDS[2]:
            a=j%(n//2); b=(a+1)%(n//2); c=a+n//2; d=b+n//2; t=[(a,b),(c,d),(a,c)]
        elif kind==KINDS[3]: t=[(a,b),(c,d),(a,),(b,),(c,)]
        elif kind==KINDS[4]: t=[(a,b),(a,c),(a,d),(b,)]
        else: t=[(j%n,(j+1)%n),((j+2)%n,(j+3)%n),(j%n,)]
        rhs=sum(all(w[i] for i in q) for q in t)%2 if k%2==0 else R.randrange(2)
        eq.append((t,rhs))
    return eq
def main():
    start=time.perf_counter(); results=[]; seen=set(); h=hashlib.sha256(Path('quartic_bridge_SAT.py').read_bytes()).hexdigest()
    for i in (1,2,3,4):
        old=json.loads(Path(f'mq_batch{i}_results.json').read_text()); assert old['engine_sha256']==h
        for r in old['results']:seen.add(key(r['equations']))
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
    out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results)
    Path('mq_batch5_results.json').write_text(json.dumps(out,indent=2))
    from collections import Counter
    for kind in KINDS: print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind))
    print('wall',out['wall_seconds'],'solver',sum(r['seconds'] for r in results),'hash',h)
    for i in range(1,6):
        rs=json.loads(Path(f'mq_batch{i}_results.json').read_text())['results']; print(i,Counter((r['truth'],r['verdict']) for r in rs),sum(r['seconds'] for r in rs))
if __name__=='__main__':main()
