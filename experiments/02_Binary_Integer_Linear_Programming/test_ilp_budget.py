from test_ilp_extended_large import ILPClosure, encode
import random,itertools,time,collections
r=random.Random(813); start=time.monotonic(); out=collections.Counter()
for k in range(100):
 if time.monotonic()-start>18: break
 n=8+k%3; cat=['random signed','exact-two','mixed thresholds','odd parity cycle'][k%4]; cs=[]
 if cat=='odd parity cycle':
  for i in range(7):
   ids=[i,(i+1)%7]; cs.extend([(ids,[1,1],1),(ids,[-1,-1],-1)])
 else:
  for _ in range(10):
   ids=r.sample(range(n),4)
   if cat=='exact-two': cs.extend([(ids,[1]*4,2),(ids,[-1]*4,-2)])
   elif cat=='random signed': cs.append((ids,[r.choice([-3,-2,1,2,3]) for i in ids],r.randint(-1,3)))
   else: cs.append((ids,[r.choice([-1,1]) for i in ids],r.randint(-1,1)))
 sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=rhs for ids,ws,rhs in cs) for x in itertools.product((0,1),repeat=n))
 s=ILPClosure(n,encode(n,cs)); out[cat,sat,s.refuted]+=1
print(dict(out)); print('seconds',time.monotonic()-start)
