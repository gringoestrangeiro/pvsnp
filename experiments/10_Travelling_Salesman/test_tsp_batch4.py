import itertools as I, random, time, json, hashlib
from pathlib import Path
from collections import Counter
from quartic_bridge_SAT import solve, DEGREE
from test_hamiltonian_batch1 import encode, valid, edge
ROOT=Path(__file__).parent
R=random.Random(6120513)
def optimum(n,es,w):
    d=dict(zip(es,w))
    return min(sum(d[edge(c[i],c[(i+1)%n])] for i in range(n)) for t in I.permutations(range(1,n)) for c in [(0,)+t])
def main():
    path=ROOT/'quartic_bridge_SAT.py'; h=hashlib.sha256(path.read_bytes()).hexdigest(); assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25' and DEGREE==4
    start=time.perf_counter(); rows=[]; seen={(r["vertices"],tuple(r["weights"]),r["K"]) for b in (1,2,3) for r in json.loads((ROOT/f"tsp_batch{b}_results.json").read_text())["results"]}
    for kind,n,extra,weights in [('wide_penalties',7,3,[1,1,2,7]),('two_level_penalties',7,2,[1,3]),('mixed_large_penalties',7,1,[1,1,2,9]),('four_weight_levels',7,3,[1,1,2,3,4]),('sparse_cheap_edges',7,0,[1,1,8]),('mixed_double_penalties',7,2,[1,1,3,6])]:
        es=list(I.combinations(range(n),2)); K=n+extra
        for want in [True,False]:
            for _ in range(10000):
                w=[R.choice(weights) for e in es]; key=(n,tuple(w),K); opt=optimum(n,es,w)
                if key not in seen and (opt<=K)==want and len(set(w))>1:break
            else:raise RuntimeError(kind)
            seen.add(key); eq=encode(n,es)
            # Exactly n edges in a tour. Forbid minimal subsets whose positive excess cost exceeds slack.
            ids=[i for i,v in enumerate(w) if v>1]
            for k in range(1,extra+2):
                for s in I.combinations(ids,k):
                    total=sum(w[i]-1 for i in s)
                    if total>extra and all(total-(w[i]-1)<=extra for i in s):eq.append({s:1})
            assert max(len(m) for p in eq for m in p)<=4
            def validator(x):return valid(n,es,x) and sum(a*b for a,b in zip(w,x))<=K
            r=solve(len(es),eq,[(0,1)]*len(es),validator)
            rows.append(dict(kind=kind,vertices=n,edges=es,weights=w,K=K,optimum=opt,variables=len(es),truth='SAT' if want else 'UNSAT',**r))
            print(kind,rows[-1]['truth'],r['verdict'],round(r['seconds'],3),flush=True)
    assert hashlib.sha256(path.read_bytes()).hexdigest()==h
    out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows)
    (ROOT/'tsp_batch4_results.json').write_text(json.dumps(out,indent=2))
    print(Counter((r['truth'],r['verdict']) for r in rows),sum(r['seconds'] for r in rows),out['wall_seconds'],h)
if __name__=='__main__':main()
