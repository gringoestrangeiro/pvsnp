import random,json,time,hashlib,itertools
from pathlib import Path
from quartic_bridge_SAT import solve
from test_mq_batch1 import val,encode
R=random.Random(120502)
def generate(kind,n,k):
    w=[R.randrange(2) for _ in range(n)]; eq=[]
    for j in range(n+ (k%3)-1):
        a,b,c,d=R.sample(range(n),4)
        if kind=='quadratic_triangle': t=[(a,b),(b,c),(a,c)]
        elif kind=='product_equality': t=[(a,b),(c,d)]
        elif kind=='controlled_xor': t=[(a,b),(a,c),(d,)]
        elif kind=='cycle_chords': t=[(j%n,(j+1)%n),(j%n,(j+3)%n),((j+2)%n,)]
        elif kind=='linearised_and': t=[(a,b),(c,)]
        else: t=[(a,b),(b,c),(c,d),(d,a)]
        rhs=sum(all(w[i] for i in q) for q in t)%2 if k%2==0 else R.randrange(2)
        eq.append((t,rhs))
    return eq

def main():
    results=[]; start=time.perf_counter(); seen=set()
    for kind in ['quadratic_triangle','product_equality','controlled_xor','cycle_chords','linearised_and','four_cycle_products']:
        for k in range(12):
            n=8+k%3
            while True:
                eq=generate(kind,n,k); key=repr(sorted((tuple(sorted(tuple(sorted(t)) for t in ts)),b) for ts,b in eq))
                if key not in seen: seen.add(key); break
            oracle=any(all(val(e,x) for e in eq) for x in itertools.product((0,1),repeat=n))
            res=solve(n,encode(n,eq),[(0,1)]*n,lambda x:all(val(e,x) for e in eq))
            if res['verdict']=='SAT': assert all(val(e,res['witness']) for e in eq)
            results.append(dict(kind=kind,n=n,equations=eq,truth='SAT' if oracle else 'UNSAT',**res))
    out=dict(engine_sha256=hashlib.sha256(Path(__file__).with_name('quartic_bridge_SAT.py').read_bytes()).hexdigest(),wall_seconds=time.perf_counter()-start,results=results)
    Path(__file__).with_name('mq_batch2_results.json').write_text(json.dumps(out,indent=2))
    for kind in sorted(set(r['kind'] for r in results)):
        print(kind,[(t,v,sum(r['kind']==kind and r['truth']==t and r['verdict']==v for r in results)) for t in ['SAT','UNSAT'] for v in ['SAT','UNSAT','UNDECIDED']])
    print('wall',out['wall_seconds'],'solver',sum(r['seconds'] for r in results),'hash',out['engine_sha256'])
if __name__=='__main__':main()
