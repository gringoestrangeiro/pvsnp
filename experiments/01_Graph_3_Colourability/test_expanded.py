"""Fixed degree 4 stress test with cached parent deletions. Ground truth is separate."""
import json,random,time,multiprocessing as mp
from pathlib import Path
from quartic_bridge import Closure4,canon,lin,multiply
from test_more import nx,colorable3,candidates,hajos

def tasks():
 seen=set()
 def make(name,G,limit):
  G=nx.convert_node_labels_to_integers(G,ordering='sorted');n=len(G);es=canon(n,G.edges);key=(n,tuple(es));cs=candidates(G)
  if key in seen or not cs:return
  seen.add(key);random.Random(971+n+len(es)).shuffle(cs)
  yield name,n,es,cs[:limit],colorable3(G)
 for i,G in enumerate(nx.graph_atlas_g()):
  if len(G)<5 or not nx.is_connected(G) or not candidates(G) or colorable3(G):continue
  if all(colorable3(nx.restricted_view(G,[],[e])) for e in G.edges):yield from make(f'Atlas critical {i}',G,999)
 for seed in range(100,140):
  n=8+seed%3;G=nx.gnp_random_graph(n,.52,seed=seed)
  if colorable3(G):continue
  es=list(G.edges);random.Random(seed).shuffle(es)
  for u,v in es:
   G.remove_edge(u,v)
   if colorable3(G):G.add_edge(u,v)
  G.remove_nodes_from(list(nx.isolates(G)))
  if len(G)>=5:yield from make(f'Random edge-critical {seed}',G,4)
 for seed in range(200,216):
  rng=random.Random(seed);G=nx.complete_graph(4)
  for _ in range(3):
   G=hajos(G,nx.complete_graph(4));opts=[(u,v) for u,v in nx.non_edges(G) if set(G[u])&set(G[v])]
   if opts:
    u,v=rng.choice(opts);G=nx.convert_node_labels_to_integers(nx.contracted_nodes(G,u,v,self_loops=False),ordering='sorted')
  yield from make(f'Merged Hajos {seed}',G,4)
 for seed in range(300,320):yield from make(f'Random sparse {seed}',nx.gnp_random_graph(9+seed%2,.35+.05*(seed%4),seed=seed),3)
 for n in [5,7,9]:yield from make(f'Complement cycle {n}',nx.complement(nx.cycle_graph(n)),4)
 for n in [12,14]:yield from make(f'Odd wheel {n}',nx.wheel_graph(n),2)

def run(task):
 name,n,es,cs,truth=task;start=time.monotonic();cache={};tight_cache={};results=[]
 def closure(edges):
  key=tuple(sorted(edges))
  return cache[key] if key in cache else Closure4(n,key)
 def tight(add):
  if add in tight_cache:return tight_cache[add]
  child=sorted(es+[add]);ok=all(closure([g for g in child if g!=f]).contains(lin(*f)) for f in child)
  tight_cache[add]=ok;return ok
 for x,y1,y2 in cs:
  t1=tight(tuple(sorted((x,y1))));t2=tight(tuple(sorted((x,y2))))
  r=dict(triple=[x,y1,y2],child1_tight=t1,child2_tight=t2,eligible=t1 and t2,products=[])
  if r['eligible']:
   for f in es:
    rem=tuple(g for g in es if g!=f)
    if rem not in cache:cache[rem]=Closure4(n,rem)
    S=cache[rem];L=lin(*f);p1=S.contains(multiply(lin(x,y1),L));p2=S.contains(multiply(lin(x,y2),L));l=S.contains(L)
    if not(p1 and p2 and l):S.verify_closed(rem)
    r['products'].append(dict(f=f,P1=p1,P2=p2,parent_L=l,rank=len(S.rows)))
  results.append(r)
 return dict(name=name,n=n,edges=es,ground_truth_3colorable=truth,folds=results,seconds=round(time.monotonic()-start,3))

if __name__=='__main__':
 ts=list(tasks());print('GRAPHS',len(ts),'CANDIDATES',sum(len(t[3]) for t in ts),flush=True);out=[];path=Path(__file__).with_name('expanded_colouring_results.json')
 with mp.Pool(4) as pool:
  for r in pool.imap_unordered(run,ts):
   out.append(r);path.write_text(json.dumps(out,indent=2));print(r['name'],len(r['edges']),'eligible',sum(f['eligible'] for f in r['folds']),'products',sum(len(f['products'])*2 for f in r['folds']),'seconds',r['seconds'],flush=True)
 print('DONE',flush=True)
