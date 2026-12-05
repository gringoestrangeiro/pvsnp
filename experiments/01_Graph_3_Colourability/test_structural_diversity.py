"""Fixed degree-4 whole-graph benchmark; no outcome selection."""
import collections, hashlib, json, multiprocessing as mp, random, time
from itertools import combinations
from pathlib import Path
import networkx as nx
from quartic_bridge import canon, DEGREE
from test_under16 import run
ROOT=Path(__file__).parent
PRIOR=['more_colouring_results.json','expanded_colouring_results.json','under16_results.json','new_families_results.json','random_triangle_free_results.json','triangle_free_1000_results.json']
TARGET=20
FAMILIES=['strong_product','cartesian_product','two_lift','intersection','circular_arc','block_model','induced_queen','induced_latin_square']
def add(seen,G):
 k=(len(G),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G))
 if any(nx.is_isomorphic(G,H) for H in seen.get(k,[])):return False
 seen.setdefault(k,[]).append(G);return True
def base(n,r):
 G=nx.empty_graph(n)
 for i in range(1,n):G.add_edge(i,r.randrange(i))
 for u,v in combinations(range(n),2):
  if not G.has_edge(u,v) and r.random()<.35:G.add_edge(u,v)
 return G
def generate(f,seed):
 r=random.Random(seed);n=r.randint(10,16)
 if f in ('strong_product','cartesian_product'):
  a,b=r.choice([(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(4,4)])
  return (nx.strong_product if f=='strong_product' else nx.cartesian_product)(base(a,r),base(b,r))
 if f=='two_lift':
  m=r.randint(5,8);B=base(m,r);G=nx.empty_graph(2*m)
  for u,v in B.edges:
   swap=r.randrange(2)
   for i in range(2):G.add_edge(2*u+i,2*v+(i^swap))
  return G
 if f=='intersection':
  G=nx.empty_graph(n);pool=r.randint(8,20);p=r.uniform(.10,.29);sets=[{i for i in range(pool) if r.random()<p} for _ in range(n)]
  G.add_edges_from((u,v) for u,v in combinations(range(n),2) if sets[u]&sets[v]);return G
 if f=='circular_arc':
  G=nx.empty_graph(n);limit=r.uniform(.07,.27);arcs=[(r.random(),r.uniform(.02,limit)) for _ in range(n)]
  G.add_edges_from((u,v) for u,v in combinations(range(n),2) if (arcs[u][0]-arcs[v][0])%1<=arcs[v][1] or (arcs[v][0]-arcs[u][0])%1<=arcs[u][1]);return G
 if f=='block_model':
  k=r.choice([2,3,4]);sizes=[n//k+(i<n%k) for i in range(k)];p,q=r.uniform(.25,.7),r.uniform(.06,.3)
  return nx.stochastic_block_model(sizes,[[p if i==j else q for j in range(k)] for i in range(k)],seed=r)
 if f in ('induced_queen','induced_latin_square'):
  side=r.choice([4,5,6]);vs=r.sample([(i,j) for i in range(side) for j in range(side)],n);G=nx.Graph();G.add_nodes_from(vs)
  G.add_edges_from((a,b) for a,b in combinations(vs,2) if a[0]==b[0] or a[1]==b[1] or (abs(a[0]-b[0])==abs(a[1]-b[1]) if f=='induced_queen' else sum(a)%side==sum(b)%side));return G
 raise ValueError(f)
def inputs():
 seen={};prior=0;dup=collections.Counter();attempt=collections.Counter();tasks=[]
 for file in PRIOR:
  for row in json.loads((ROOT/file).read_text()):
   G=nx.empty_graph(row['n']);G.add_edges_from(row.get('input_edges',row.get('edges')));prior+=add(seen,G)
 for i,f in enumerate(FAMILIES):
  count=0
  for j in range(3000):
   seed=7000000+i*10000+j;attempt[f]+=1;G=nx.convert_node_labels_to_integers(generate(f,seed),ordering='sorted');assert 1<=len(G)<=16
   if not add(seen,G):dup[f]+=1;continue
   tasks.append((f'{f}:{seed}',len(G),canon(len(G),G.edges)));count+=1
   if count==TARGET:break
 return tasks,prior,dict(attempt),dict(dup)
def check(task):
 row=run(task);G=nx.empty_graph(row['n']);G.add_edges_from(row['input_edges']);row['family']=row['name'].split(':')[0];row['triangles']=sum(nx.triangles(G).values())//3;row['has_K4']=any(len(c)>=4 for c in nx.find_cliques(G));return row
if __name__=='__main__':
 start=time.monotonic();source=ROOT/'quartic_bridge.py';sha=hashlib.sha256(source.read_bytes()).hexdigest();assert DEGREE==4
 tasks,prior,attempted,duplicates=inputs();print('GENERATED',len(tasks),'prior unique',prior,'attempted',attempted,'duplicates',duplicates,flush=True)
 rows=[];result=ROOT/'structural_diversity_results.json'
 with mp.Pool(4) as pool:
  for row in pool.imap_unordered(check,tasks):
   rows.append(row);result.write_text(json.dumps(rows,indent=2))
   if len(rows)%20==0:print('PROGRESS',len(rows),'UNSAT',sum(r['ground_truth']=='UNSAT' for r in rows),'refuted',sum(r['verdict']=='UNSAT' for r in rows),flush=True)
 assert hashlib.sha256(source.read_bytes()).hexdigest()==sha
 grouped={}
 for f in FAMILIES:
  rs=[r for r in rows if r['family']==f];u=[r for r in rs if r['ground_truth']=='UNSAT'];s=[r for r in rs if r['ground_truth']=='SAT'];p=[r for r in u if r['verdict']=='UNSAT']
  grouped[f]={'graphs':len(rs),'unsat':len(u),'refuted':len(p),'sat':len(s),'false_refutations':sum(r['verdict']=='UNSAT' for r in s),'unsat_without_K4':sum(not r['has_K4'] for r in u),'mean_refutation_s':sum(r['closure_s'] for r in p)/max(1,len(p))}
 summary={'degree':DEGREE,'solver_sha256':sha,'prior_unique_graphs':prior,'new_graphs':len(rows),'attempted':attempted,'duplicates':duplicates,'wall_s':time.monotonic()-start,'families':grouped,'all_undecided_verified_closed':all(r['closure_verified'] for r in rows if r['verdict']=='UNDECIDED'),'multiplications':sum(r['multiplications'] for r in rows)}
 (ROOT/'structural_diversity_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2),flush=True)
