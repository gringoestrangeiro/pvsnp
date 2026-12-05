from test_ilp_extended_large import ILPClosure, encode
import random,itertools,time,collections
r=random.Random(9201); start=time.monotonic(); out=collections.Counter(); seen=set(); attempts=0
for k in range(120):
 if time.monotonic()-start>12: break
 n=8+k%3; cat=['signed exact','balanced threshold','exact cover','not-all-equal'][k%4]; cs=[]
 for _ in range(5+k%8):
  ids=sorted(r.sample(range(n),4)); w=[r.choice([-1,1]) for i in ids]; neg=w.count(-1)
  if cat=='signed exact': rhs=2-neg; cs.extend([(ids,w,rhs),(ids,[-a for a in w],-rhs)])
  elif cat=='balanced threshold': cs.append((ids,w,1-neg))
  elif cat=='exact cover': cs.extend([(ids,[1]*4,1),(ids,[-1]*4,-1)])
  else: cs.extend([(ids,w,3-neg),(ids,[-a for a in w],neg-1)])
 key=tuple(sorted((tuple(i),tuple(w),b) for i,w,b in cs));
 if key in seen: continue
 seen.add(key)
 sat=any(all(sum(w*x[i] for i,w in zip(ids,ws))<=rhs for ids,ws,rhs in cs) for x in itertools.product((0,1),repeat=n))
 s=ILPClosure(n,encode(n,cs)); out[cat,sat,s.refuted]+=1
print(dict(out)); print('seconds',time.monotonic()-start)
