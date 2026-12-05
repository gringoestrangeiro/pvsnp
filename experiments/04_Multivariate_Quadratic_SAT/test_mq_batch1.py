import random,json,time,hashlib,itertools
from pathlib import Path
from quartic_bridge_SAT import solve,binary_equations,multiply
R=random.Random(1205)
def val(eq,x):
    terms,b=eq
    return sum(all(x[i] for i in t) for t in terms)%2==b

def encode(n,eqs):
    p=binary_equations(n)
    for terms,b in eqs:
        ids=sorted(set(i for t in terms for i in t)); assert len(ids)<=4
        for a in itertools.product((0,1),repeat=len(ids)):
            x=dict(zip(ids,a))
            if val((terms,b),x):continue
            q={():1}
            for i,v in zip(ids,a):q=multiply(q,{(i,):1} if v else {():1,(i,):2})
            p.append(q)
    return p

def generate(kind,n):
    eq=[]; witness=[R.randrange(2) for _ in range(n)]
    for k in range(12 if kind!='dense' else 19):
        a,b,c,d=R.sample(range(n),4)
        if kind=='bilinear': terms=[(a,b),(c,d)]
        elif kind=='mixed': terms=[(a,b),(c,), (d,)]
        elif kind=='shared': terms=[(a,b),(a,c),(a,d)]
        elif kind=='dense': terms=R.sample(list(itertools.combinations(sorted([a,b,c,d]),2))+[(i,) for i in [a,b,c,d]],5)
        elif kind=='cycle': terms=[(k%n,(k+1)%n),((k+2)%n,),((k+3)%n,)]
        else: terms=[(a,b),(b,c),(c,d),(a,)]
        rhs=sum(all(witness[i] for i in t) for t in terms)%2 if kind=='planted' else R.randrange(2)
        eq.append((terms,rhs))
    return eq

def main():
    results=[]; start=time.perf_counter()
    for kind in ['bilinear','mixed','shared','dense','cycle','planted']:
        for k in range(8):
            n=8+k%3; eq=generate(kind,n)
            oracle=any(all(val(e,x) for e in eq) for x in itertools.product((0,1),repeat=n))
            res=solve(n,encode(n,eq),[(0,1)]*n,lambda x:all(val(e,x) for e in eq))
            results.append(dict(kind=kind,n=n,equations=eq,truth='SAT' if oracle else 'UNSAT',**res))
    output=dict(engine_sha256=hashlib.sha256(Path(__file__).with_name('quartic_bridge_SAT.py').read_bytes()).hexdigest(),wall_seconds=time.perf_counter()-start,results=results)
    Path(__file__).with_name('mq_batch1_results.json').write_text(json.dumps(output,indent=2))
    for kind in sorted(set(r['kind'] for r in results)):
        print(kind,[(t,v,sum(r['kind']==kind and r['truth']==t and r['verdict']==v for r in results)) for t in ['SAT','UNSAT'] for v in ['SAT','UNSAT','UNDECIDED']])
    print('wall',output['wall_seconds'],'solver',sum(r['seconds'] for r in results),'hash',output['engine_sha256'])
if __name__=='__main__':main()
