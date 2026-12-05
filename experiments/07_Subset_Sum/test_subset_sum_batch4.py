from test_subset_sum_batch3 import encode, ROOT, truth, solve, DEGREE
import random,time,json,hashlib,multiprocessing as mp

def worker(w,t,q):
 v,e,d=encode(w,t); q.put(dict(variables=v,**solve(v,e,d,lambda x:sum(a*b for a,b in zip(w,x))==t)))
def main():
 h=hashlib.sha256((ROOT/'quartic_bridge_SAT.py').read_bytes()).hexdigest(); assert h=='1578d59de98e1a333021ae3750e4aeda86f9b4302914d97518244acabfea1e25' and DEGREE==4
 seen={(tuple(sorted(r['weights'])),r['target']) for j in range(1,4) for r in json.loads((ROOT/f'subset_sum_batch{j}_results.json').read_text())['results']}; cases=[]; R=random.Random(47713)
 for kind in ['large_coefficients','dense_near_boundary']:
  for wanted in [True,False]:
   while True:
    w=[R.randint(80,230) if kind=='large_coefficients' else R.randint(12,30) for _ in range(10)]; t=sum(a for a in w if R.randrange(2)) if wanted else R.randrange(1,sum(w)) if kind=='large_coefficients' else R.randrange(2,min(w)*2)
    key=tuple(sorted(w)),t
    if 0<t<sum(w) and key not in seen and truth(w,t)==wanted: break
   seen.add(key); cases.append((kind,w,t,8))
 R=random.Random(91281)
 for n,kind in [(10,'random'),(10,'modular'),(10,'paired'),(12,'random')]:
  for wanted in [True,False]:
   while True:
    w=[R.randint(2,19) for _ in range(n)] if kind=='random' else [5*R.randint(1,5) for _ in range(n)] if kind=='modular' else [a+b for a in R.sample(range(4,20),n//2) for b in (0,1)]
    t=sum(a for a in w if R.randrange(2)) if wanted else R.randrange(1,sum(w))
    if 0<t<sum(w) and truth(w,t)==wanted: break
   if n==12 and wanted: cases.append(('retry_batch3',w,t,15)); break
 rows=[]; start=time.perf_counter()
 for kind,w,t,limit in cases:
  q=mp.Queue(); p=mp.Process(target=worker,args=(w,t,q)); s=time.perf_counter(); p.start(); p.join(limit)
  if p.is_alive():
   p.terminate(); p.join(); r=dict(verdict='TIMEOUT',seconds=None,variables=encode(w,t)[0])
  elif p.exitcode==0: r=q.get(timeout=2)
  else: r=dict(verdict='ERROR',reason=str(p.exitcode))
  row=dict(kind=kind,weights=w,target=t,truth='SAT' if truth(w,t) else 'UNSAT',wall_seconds=time.perf_counter()-s,**r); rows.append(row); print(kind,len(w),row.get('variables'),row['truth'],row['verdict'],row.get('seconds'),flush=True)
  assert hashlib.sha256((ROOT/'quartic_bridge_SAT.py').read_bytes()).hexdigest()==h
  (ROOT/'subset_sum_batch4_results.json').write_text(json.dumps(dict(engine_sha256=h,wall_seconds=time.perf_counter()-start,results=rows),indent=2))
if __name__=='__main__':main()
