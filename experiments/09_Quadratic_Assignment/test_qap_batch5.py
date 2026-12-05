from test_qap_batch1 import *
from collections import Counter

def main():
 path=ROOT/'quartic_bridge_SAT.py'; h=hashlib.sha256(path.read_bytes()).hexdigest(); assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25' and DEGREE==4
 R=random.Random(937125); rows=[]; start=time.perf_counter(); seen={str((r['F'],r['D'],r['K'])) for b in (1,2,3,4) for r in json.loads((ROOT/f'qap_batch{b}_results.json').read_text())['results']}
 for kind,sym,weighted,K in [('sparse_directed',False,False,0),('weighted_directed',False,True,1),('mixed_symmetric',None,True,0),('symmetric_unit',True,False,1),('diagonal_weighted',False,True,1),('dense_directed',False,False,1)]:
  for want in [True,False]:
   n=5
   for _ in range(100000):
    mats=[]
    for z in range(2):
     M=[[0 if (i==j and kind!='diagonal_weighted') or R.random()>(.55 if kind=="dense_directed" else .28 if kind=="sparse_directed" else .4) else R.randint(1,3) if weighted else 1 for j in range(n)] for i in range(n)]
     if sym or (sym is None and z==0):
      for i in range(n):
       for j in range(i): M[i][j]=M[j][i]
     mats.append(M)
    F,D=mats; key=str((F,D,K)); opt=min(cost(F,D,p) for p in I.permutations(range(n)))
    if key not in seen and all(any(map(any,M)) for M in mats) and (opt<=K)==want:break
   else:raise RuntimeError(kind)
   seen.add(key); N,eq,val=encode(F,D,K); r=solve(N,eq,[(0,1)]*N,val); rows.append(dict(kind=kind,F=F,D=D,K=K,optimum=opt,variables=N,truth='SAT' if want else 'UNSAT',**r)); print(kind,rows[-1]['truth'],r['verdict'],r['seconds'],flush=True)
   assert hashlib.sha256(path.read_bytes()).hexdigest()==h
   (ROOT/'qap_batch5_results.json').write_text(json.dumps(dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows),indent=2))
 print(Counter((r['truth'],r['verdict']) for r in rows),sum(r['seconds'] for r in rows),time.perf_counter()-start)
if __name__=='__main__':main()
