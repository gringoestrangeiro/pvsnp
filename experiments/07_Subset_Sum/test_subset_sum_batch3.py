from test_subset_sum_batch1 import ROOT,truth,solve,DEGREE
from quartic_bridge_SAT import binary_equations
import itertools as it, random,time,json,hashlib
from collections import Counter

def encode(w,t):
 n=len(w); k=n//2; offset=sum(w[k:]); d=1
 while 3**d<=max(sum(w),t+offset): d+=1
 eq=binary_equations(n); nxt=n+d
 for ids,sign,base in [(list(range(k)),1,offset),(list(range(k,n)),-1,t+offset)]:
  aux={}; group=ids[:len(ids)-3]
  for j in range(2,len(group)+1):
   for s in it.combinations(group,j):
    aux[s]=nxt; eq.append({(nxt,):2,s:1}); nxt+=1
  for digit in range(d):
   p={(n+digit,):2}
   for m in range(1<<len(ids)):
    s=tuple(ids[j] for j in range(len(ids)) if m>>j&1)
    c=sum((-1)**(len(s)-len(u))*((base+sign*sum(w[i] for i in u))//3**digit%3) for j in range(len(s)+1) for u in it.combinations(s,j))%3
    if c:
     g=tuple(i for i in s if i in group)
     mon=tuple(sorted([i for i in s if i not in g]+[aux[g]])) if len(g)>=2 else s
     p[mon]=c
   eq.append(p)
 assert max(len(m) for p in eq for m in p)<=4
 return nxt,eq,[(0,1)]*n+[(0,1,2)]*d+[(0,1)]*(nxt-n-d)

if __name__=='__main__':
 R=random.Random(91281); h=hashlib.sha256((ROOT/'quartic_bridge_SAT.py').read_bytes()).hexdigest(); assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25'; rows=[]; start=time.perf_counter()
 for n,kind in [(10,'random'),(10,'modular'),(10,'paired'),(12,'random'),(12,'modular')]:
  for wanted in [True,False]:
   for attempt in range(10000):
    w=[R.randint(2,19) for _ in range(n)] if kind=='random' else [5*R.randint(1,5) for _ in range(n)] if kind=='modular' else [a+b for a in R.sample(range(4,20),n//2) for b in (0,1)]
    t=sum(a for a in w if R.randrange(2)) if wanted else R.randrange(1,sum(w))
    if 0<t<sum(w) and truth(w,t)==wanted: break
   else: raise RuntimeError(kind)
   v,eq,dom=encode(w,t); res=solve(v,eq,dom,lambda x:sum(a*b for a,b in zip(w,x))==t)
   rows.append(dict(kind=kind,weights=w,target=t,variables=v,truth='SAT' if wanted else 'UNSAT',**res)); print(n,kind,v,rows[-1]['truth'],res['verdict'],res['seconds'],flush=True)
   assert hashlib.sha256((ROOT/'quartic_bridge_SAT.py').read_bytes()).hexdigest()==h
   (ROOT/'subset_sum_batch3_results.json').write_text(json.dumps(dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows),indent=2))
 print(Counter((r['truth'],r['verdict']) for r in rows),sum(r['seconds'] for r in rows),flush=True)
