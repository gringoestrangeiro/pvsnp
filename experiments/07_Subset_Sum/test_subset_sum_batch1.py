import itertools as it, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from quartic_bridge_SAT import solve, DEGREE, binary_equations, multiply
ROOT=Path(__file__).parent
R=random.Random(20261205)

def encode(weights,target):
    # Each block has at most four bits. Shared base-3 digits enforce integer equality.
    n=len(weights); k=n//2
    assert 0<k<=4 and 0<n-k<=4 and target>=0 and min(weights)>0
    offset=sum(weights[k:]); bound=max(sum(weights[:k])+offset,target+offset)
    d=1
    while 3**d<=bound: d+=1
    equations=binary_equations(n)
    for ids,sign,base in [(tuple(range(k)),1,offset),(tuple(range(k,n)),-1,target+offset)]:
        polys=[{(n+j,):2} for j in range(d)]
        for vals in it.product((0,1),repeat=len(ids)):
            val=base+sign*sum(weights[i]*v for i,v in zip(ids,vals)); assert val>=0
            indicator={():1}
            for i,v in zip(ids,vals): indicator=multiply(indicator,{(i,):1} if v else {():1,(i,):2})
            for j,p in enumerate(polys):
                digit=(val//3**j)%3
                for m,c in indicator.items(): p[m]=(p.get(m,0)+digit*c)%3
        equations.extend({m:c for m,c in p.items() if c} for p in polys)
    assert max(len(m) for p in equations for m in p)<=4
    return n+d,equations,[(0,1)]*n+[(0,1,2)]*d

def truth(w,t): return any(sum(a*b for a,b in zip(w,x))==t for x in it.product((0,1),repeat=len(w)))

def generate(kind):
    n=8 if kind in ('dense_small','repeated_weights') else 6
    if kind=='dense_small': w=[R.randint(2,12) for _ in range(n)]
    elif kind=='superincreasing':
        w=[]
        for i in range(n): w.append(sum(w)+R.randint(1,3))
    elif kind=='modular_gaps': w=[5*R.randint(1,10) for _ in range(n)]
    elif kind=='large_coefficients': w=[R.randint(25,100) for _ in range(n)]
    elif kind=='repeated_weights': w=[R.choice([3,7,11]) for _ in range(n)]
    else: w=[R.randint(8,30) for _ in range(n)]
    R.shuffle(w)
    return w

def main():
    p=ROOT/'quartic_bridge_SAT.py'; h=hashlib.sha256(p.read_bytes()).hexdigest(); results=[]; seen=set(); start=time.perf_counter()
    for kind in ['dense_small','superincreasing','modular_gaps','large_coefficients','repeated_weights','near_target']:
        for wanted in [True,False,True,False]:
            for attempt in range(2000):
                w=generate(kind); t=sum(a for a in w if R.randrange(2))
                if not wanted: t+=R.choice([-3,-2,-1,1,2,3])
                if not 0<t<sum(w) or (tuple(w),t) in seen or truth(w,t)!=wanted: continue
                break
            else: raise RuntimeError(kind)
            seen.add((tuple(w),t)); k,eq,dom=encode(w,t)
            res=solve(k,eq,dom,lambda x:sum(a*b for a,b in zip(w,x))==t)
            if res['verdict']=='SAT': assert sum(a*b for a,b in zip(w,res['witness']))==t
            results.append(dict(kind=kind,weights=w,target=t,variables=k,truth='SAT' if wanted else 'UNSAT',**res))
        print(kind,Counter((r['truth'],r['verdict']) for r in results if r['kind']==kind),flush=True)
    assert DEGREE==4 and hashlib.sha256(p.read_bytes()).hexdigest()==h
    out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=results)
    (ROOT/'subset_sum_batch1_results.json').write_text(json.dumps(out,indent=2))
    print(Counter((r['truth'],r['verdict']) for r in results),sum(r['seconds'] for r in results),out['wall_seconds'],h, 'variables',min(r['variables'] for r in results),max(r['variables'] for r in results))
if __name__=='__main__':main()
