import itertools as I, random, time, json, hashlib
from pathlib import Path
from quartic_bridge_SAT import solve,binary_equations,DEGREE
ROOT=Path(__file__).parent

def cost(F,D,p):
 return sum(F[i][j]*D[p[i]][p[j]] for i in range(len(p)) for j in range(len(p)))
def encode(F,D,K):
 # Nonnegative matrices, K=0 or 1. Each positive summand is a Boolean monomial.
 # At K=1 forbid summands >1 and simultaneous pairs of unit summands.
 n=len(F); N=n*n; eq=binary_equations(N); units=[]
 for groups in ([[i*n+a for a in range(n)] for i in range(n)],[[i*n+a for i in range(n)] for a in range(n)]):
  for g in groups:
   eq.append({():2,**{(v,):1 for v in g}})
   eq.extend({(u,v):1} for u,v in I.combinations(g,2))
 for i,j,a,b in I.product(range(n),repeat=4):
  if (i==j)!=(a==b):continue
  w=F[i][j]*D[a][b]
  if not w:continue
  m=tuple(sorted({i*n+a,j*n+b}))
  if w>K:eq.append({m:1})
  else:units.append(m)
 if K==1:
  eq.extend({tuple(sorted(set(u+v))):1} for u,v in I.combinations(units,2))
 def validator(x):
  p=[[a for a in range(n) if x[i*n+a]] for i in range(n)]
  return all(len(a)==1 for a in p) and len({a[0] for a in p})==n and cost(F,D,[a[0] for a in p])<=K
 return N,eq,validator

def main():
 path=ROOT/'quartic_bridge_SAT.py';h=hashlib.sha256(path.read_bytes()).hexdigest();assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25' and DEGREE==4
 R=random.Random(991712);rows=[];seen=set();start=time.perf_counter()
 for kind,density,weighted,K in [('sparse_zero',.35,False,0),('dense_zero',.65,False,0),('sparse_unit',.35,False,1),('dense_unit',.65,False,1),('weighted_zero',.5,True,0),('weighted_unit',.5,True,1)]:
  for want in [True,False]*2:
   n=3 if len(rows)%4<2 else 4
   for _ in range(10000):
    F=[[0 if i==j or R.random()>density else R.randint(1,3) if weighted else 1 for j in range(n)] for i in range(n)]
    D=[[0 if i==j or R.random()>density else R.randint(1,3) if weighted else 1 for j in range(n)] for i in range(n)]
    key=str((F,D,K)); opt=min(cost(F,D,p) for p in I.permutations(range(n)))
    if key in seen or not any(map(any,F)) or not any(map(any,D)) or (opt<=K)!=want:continue
    break
   else:raise RuntimeError(kind)
   seen.add(key);N,eq,val=encode(F,D,K);r=solve(N,eq,[(0,1)]*N,val);rows.append(dict(kind=kind,F=F,D=D,K=K,optimum=opt,variables=N,truth='SAT' if want else 'UNSAT',**r)); print(kind,N,rows[-1]['truth'],r['verdict'],round(r['seconds'],3),flush=True)
   assert hashlib.sha256(path.read_bytes()).hexdigest()==h
   (ROOT/'qap_batch1_results.json').write_text(json.dumps(dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows),indent=2))
if __name__=='__main__':main()
