"""Random triangle-free 4-critical graphs <=16 vertices, existing Closure4 unchanged."""
import json,random,time,multiprocessing as mp,argparse,hashlib
from pathlib import Path
from itertools import combinations
import networkx as nx
from quartic_bridge import canon
from test_under16 import run
from test_more import colorable3
ROOT=Path(__file__).parent

def is3(adj):
 n=len(adj)
 def go(left,c0,c1,c2):
  if not left:return True
  cs=(c0,c1,c2);best=-1;vb=opts=0;z=left
  while z:
   b=z&-z;z^=b;v=b.bit_length()-1
   used=sum(1<<i for i,c in enumerate(cs) if adj[v]&c);avail=7^used
   if not avail:return False
   score=used.bit_count()*n+adj[v].bit_count()
   if score>best:best=score;vb=b;opts=avail
  for i,c in enumerate(cs):
   if opts&(1<<i):
    if go(left^vb,c0|vb if i==0 else c0,c1|vb if i==1 else c1,c2|vb if i==2 else c2):return True
    if not c:break
  return False
 return go((1<<n)-1,0,0,0)

def generate(seed):
 rng=random.Random(seed);n=14 if seed%10==0 else 15 if seed%10 in (1,2) else 16;adj=[0]*n;es=list(combinations(range(n),2));rng.shuffle(es)
 for u,v in es:
  if not adj[u]&adj[v]:adj[u]|=1<<v;adj[v]|=1<<u
 if is3(adj):return None
 es=[(u,v) for u,v in es if adj[u]&(1<<v)];rng.shuffle(es)
 for u,v in es:
  adj[u]^=1<<v;adj[v]^=1<<u
  if is3(adj):adj[u]|=1<<v;adj[v]|=1<<u
 G=nx.Graph();G.add_edges_from((u,v) for u,v in combinations(range(n),2) if adj[u]&(1<<v))
 return nx.convert_node_labels_to_integers(G,ordering='sorted')

def main():
 p=argparse.ArgumentParser();p.add_argument('--target',type=int,default=1000);p.add_argument('--attempts',type=int,default=1000000);p.add_argument('--seconds',type=float,default=12);a=p.parse_args();seen={}
 def add(G):
  k=(len(G),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G));bucket=seen.setdefault(k,[])
  if any(nx.is_isomorphic(G,H) for H in bucket):return False
  bucket.append(G);return True
 prior=0
 for fn in ['more_colouring_results.json','expanded_colouring_results.json','under16_results.json','new_families_results.json','random_triangle_free_results.json']:
  for r in json.loads((ROOT/fn).read_text()):
   G=nx.Graph();G.add_nodes_from(range(r['n']));G.add_edges_from(r.get('input_edges',r.get('edges')));prior+=add(G)
 out=ROOT/'triangle_free_1000_results.json';meta=ROOT/'triangle_free_1000_summary.json';results=json.loads(out.read_text()) if out.exists() else [];old=json.loads(meta.read_text()) if meta.exists() else {};attempted=old.get('attempted_seeds',0);non3=old.get('non3_candidates',0);duplicates=old.get('isomorphic_duplicates',0);start=time.monotonic();pending=[]
 for r in results:
  G=nx.Graph();G.add_nodes_from(range(r['n']));G.add_edges_from(r['input_edges']);assert add(G)
 def save():
  out.write_text(json.dumps(results,indent=2));meta.write_text(json.dumps(dict(target=a.target,attempted_seeds=attempted,non3_candidates=non3,isomorphic_duplicates=duplicates,prior_unique=prior,completed=len(results),elapsed_s=old.get('elapsed_s',0)+time.monotonic()-start,solver_sha256=hashlib.sha256((ROOT/'quartic_bridge.py').read_bytes()).hexdigest()),indent=2))
 with mp.Pool(4) as pool:
  for seed in range(1000000+attempted,1000000+a.attempts):
   attempted+=1;G=generate(seed)
   if G is not None:
    non3+=1
    if not add(G):duplicates+=1
    else:
     assert len(G)<=16 and sum(nx.triangles(G).values())==0 and nx.is_connected(G)
     assert not colorable3(G)
     assert all(colorable3(nx.restricted_view(G,[],[e])) for e in G.edges)
     pending.append((f'Triangle-free 4-critical seed {seed}',len(G),canon(len(G),G.edges)))
   if len(pending)>=16 or len(results)+len(pending)>=a.target or attempted%2000==0 or time.monotonic()-start>=a.seconds:
    for r in pool.imap_unordered(run,pending):
     r.update(triangle_free=True,edge_critical=True,chromatic_number=4);results.append(r)
    pending=[];save();print('PROGRESS',len(results),'refuted',sum(r['verdict']=='UNSAT' for r in results),'seeds',attempted,flush=True)
   if len(results)>=a.target or time.monotonic()-start>=a.seconds:break
  for r in pool.imap_unordered(run,pending):
   r.update(triangle_free=True,edge_critical=True,chromatic_number=4);results.append(r)
  save()
 print('DONE',meta.read_text(),flush=True)
if __name__=='__main__':main()
