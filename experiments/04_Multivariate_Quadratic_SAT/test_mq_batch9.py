import random,json,time,hashlib,itertools
from pathlib import Path
from collections import Counter
from quartic_bridge_SAT import solve
from test_mq_batch1 import val,encode
from test_mq_batch3 import key
R=random.Random(120509)
KINDS=['quadratic_square_diagonals','two_control_products','quadratic_cancellation_chain','shared_output_feedback','dense_four_variable_quadratic','overlapping_product_sums']
def generate(kind,n,k):
    w=[R.randrange(2) for _ in range(n)]; eq=[]
    for j in range(n if k%3 else n+3):
        a,b,c,d=R.sample(range(n),4)
        if kind==KINDS[0]: t=[(a,b),(b,c),(c,d),(d,a),(a,c),(b,d)]
        elif kind==KINDS[1]: t=[(a,c),(b,c),(a,d),(b,)]
        elif kind==KINDS[2]:
            a,b,c,d=(j%n,(j+1)%n,(j+2)%n,(j+3)%n); t=[(a,b),(b,c),(c,d),(b,),(c,)]
        elif kind==KINDS[3]: t=[(a,b),(a,c),(a,d),(a,),(b,),(d,)]
        elif kind==KINDS[4]: t=[(a,b),(a,c),(a,d),(b,c),(b,d),(c,d),(a,),(c,)]
        else: t=[(a,b),(a,c),(b,d),(c,d),(b,c),(d,)]
        rhs=sum(all(w[i] for i in q) for q in t)%2 if k%2==0 else R.randrange(2)
        eq.append((t,rhs))
    return eq
def main():
    start=time.perf_counter(); results=[]; seen=set(); h=hashlib.sha256(Path('quartic_bridge_SAT.py').read_bytes()).hexdigest()
    for i in range(1,9):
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
    Path('mq_batch9_results.json').write_text(json.dumps(out,indent=2))
    for kind in KINDS: print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind))
    print('wall',out['wall_seconds'],'solver',sum(r['seconds'] for r in results),'hash',h)
    allrs=[]
    for i in range(1,10):
        rs=json.loads(Path(f'mq_batch{i}_results.json').read_text())['results']; allrs+=rs; print(i,Counter((r['truth'],r['verdict']) for r in rs),sum(r['seconds'] for r in rs))
    print('total',Counter((r['truth'],r['verdict']) for r in allrs),sum(r['seconds'] for r in allrs))
if __name__=='__main__':main()
