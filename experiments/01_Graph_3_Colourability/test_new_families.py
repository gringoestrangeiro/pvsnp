import json,random,multiprocessing as mp
from pathlib import Path
from itertools import combinations
import networkx as nx
from quartic_bridge import canon
from test_more import colorable3
from test_under16 import run, generalized_myc
ROOT=Path(__file__).parent

def inputs():
 seen={}
 def add(G):
  G=nx.convert_node_labels_to_integers(G,ordering='sorted');key=(len(G),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G))
  if any(nx.is_isomorphic(G,H) for H in seen.get(key,[])):return False
  seen.setdefault(key,[]).append(G);return True
 for file in ['more_colouring_results.json','expanded_colouring_results.json','under16_results.json']:
  for r in json.loads((ROOT/file).read_text()):
   G=nx.Graph();G.add_nodes_from(range(r['n']));G.add_edges_from(r.get('input_edges',r.get('edges')));add(G)
 def record(name,G):
  G=nx.convert_node_labels_to_integers(G,ordering='sorted')
  if len(G)<=16 and add(G):return name,len(G),canon(len(G),G.edges)
 def critical(G,rng):
  G=G.copy();es=list(G.edges);rng.shuffle(es)
  for u,v in es:
   G.remove_edge(u,v)
   if colorable3(G):G.add_edge(u,v)
  G.remove_nodes_from(list(nx.isolates(G)));return G
 named=[('Kneser KG(6,2)',nx.Graph([(a,b) for a,b in combinations(list(combinations(range(6),2)),2) if not set(a)&set(b)])),('M3(C3)',generalized_myc(3,3)),('Mycielskian of bull',nx.mycielskian(nx.bull_graph())),('Mycielskian of house',nx.mycielskian(nx.house_graph())),('Mycielskian of house-X',nx.mycielskian(nx.house_x_graph())),('Line graph K3,3',nx.line_graph(nx.complete_bipartite_graph(3,3))),('Line graph Petersen',nx.line_graph(nx.petersen_graph())),('M3(C4)',generalized_myc(4,3))]
 for name,G in named:
  r=record(name,G)
  if r:yield r
 found=0
 for seed in range(10000,12500):
  n=12+seed%5;rng=random.Random(seed);G=nx.empty_graph(n);es=list(combinations(range(n),2));rng.shuffle(es)
  for u,v in es:
   if not (set(G[u])&set(G[v])):G.add_edge(u,v)
  if colorable3(G):continue
  r=record(f'Triangle-free 4-critical {seed}',critical(G,rng))
  if r:
   yield r;found+=1
   if found>=6:break
 found=0
 for seed in range(20000,21000):
  n=12+seed%5;G=nx.gnp_random_graph(n,.28+.015*(seed%5),seed=seed)
  if colorable3(G):continue
  G=critical(G,random.Random(seed))
  if len(G)<10:continue
  r=record(f'Sparse 4-critical {seed}',G)
  if r:
   yield r;found+=1
   if found>=10:break
 for seed in range(30000,30006):
  rng=random.Random(seed);n=14+seed%3;G=nx.empty_graph(n);colors=[rng.randrange(3) for i in range(n)]
  for u,v in combinations(range(n),2):
   if colors[u]!=colors[v] and rng.random()<.65:G.add_edge(u,v)
  r=record(f'Planted SAT {seed}',G)
  if r:yield r
if __name__=='__main__':
 tasks=list(inputs());print('NEW',len(tasks),flush=True);out=[]
 with mp.Pool(4) as p:
  for r in p.imap_unordered(run,tasks):
   G=nx.Graph();G.add_nodes_from(range(r['n']));G.add_edges_from(r['input_edges']);r['triangles']=sum(nx.triangles(G).values())//3
   out.append(r);(ROOT/'new_families_results.json').write_text(json.dumps(out,indent=2));print(r['name'],r['n'],r['m'],r['ground_truth'],r['verdict'],round(r['closure_s'],4),flush=True)
 print('DONE',flush=True)
