import itertools as I, random, time, json, hashlib, signal
from pathlib import Path
from collections import Counter
from quartic_bridge_SAT import solve, DEGREE
from test_hamiltonian_batch1 import encode, valid, edge
ROOT=Path(__file__).parent
R=random.Random(6120514)
def optimum(n,es,w):
    d=dict(zip(es,w))
    return min(sum(d[edge(c[i],c[(i+1)%n])] for i in range(n)) for t in I.permutations(range(1,n)) for c in [(0,)+t])
def main():
    path=ROOT/'quartic_bridge_SAT.py'; h=hashlib.sha256(path.read_bytes()).hexdigest(); assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25' and DEGREE==4
    start=time.perf_counter(); rows=[]; seen={(r["vertices"],tuple(r["weights"]),r["K"]) for b in (1,2,3) for r in json.loads((ROOT/f"tsp_batch{b}_results.json").read_text())["results"]}
    for kind,n,extra,weights in [('binary_penalties',7,0,[1,2]),('weighted_penalties',7,1,[1,1,3,5]),('mixed_penalties',7,2,[1,2,5,8])]:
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
            t0=time.perf_counter()
            def alarm(*args):raise TimeoutError()
            signal.signal(signal.SIGALRM,alarm); signal.alarm(8)
            try:r=solve(len(es),eq,[(0,1)]*len(es),validator)
            except TimeoutError:r=dict(verdict="TIMEOUT",seconds=time.perf_counter()-t0)
            finally:signal.alarm(0)
            rows.append(dict(kind=kind,vertices=n,edges=es,weights=w,K=K,optimum=opt,variables=len(es),truth='SAT' if want else 'UNSAT',**r))
            (ROOT/"tsp_batch5_results.json").write_text(json.dumps(dict(engine_sha256=h,results=rows),indent=2))
            print(kind,rows[-1]['truth'],r['verdict'],round(r['seconds'],3),flush=True)
    assert hashlib.sha256(path.read_bytes()).hexdigest()==h
    out=dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows)
    (ROOT/'tsp_batch5_results.json').write_text(json.dumps(out,indent=2))
    print(Counter((r['truth'],r['verdict']) for r in rows),sum(r['seconds'] for r in rows),out['wall_seconds'],h)
if __name__=='__main__':main()
