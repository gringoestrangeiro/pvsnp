"""New non-isomorphic K4-free graphs using the unchanged degree-4 closure."""
import collections,hashlib,json,multiprocessing as mp,random,statistics,time
from itertools import combinations
from pathlib import Path
import networkx as nx
from test_structural_diversity import PRIOR,add,check
from test_more import colorable3
from quartic_bridge import canon,DEGREE
ROOT=Path(__file__).parent
FAMILIES=['ore','planar_critical','circulant','cubic_line','regular4','regular5']
def generate(f,r):
 if f=='ore':
  G=nx.complete_graph(4)
  for _ in range(r.choice([2,3,4])):
   a,b=r.choice(sorted(G.edges));G.remove_edge(a,b);new=list(range(len(G),len(G)+3));G.add_edges_from(combinations(new,2));r.shuffle(new);k=r.choice([1,2]);G.add_edges_from((a,v) for v in new[:k]);G.add_edges_from((b,v) for v in new[k:])
  return G
 if f=='planar_critical':
  n=r.randint(10,16);G=nx.empty_graph(n);pairs=list(combinations(range(n),2));r.shuffle(pairs)
  for a,b in pairs:
   G.add_edge(a,b)
   if not nx.check_planarity(G)[0]:G.remove_edge(a,b)
   if G.number_of_edges()==3*n-6:break
  if colorable3(G):return G
  es=list(G.edges);r.shuffle(es)
  for a,b in es:
   G.remove_edge(a,b)
   if colorable3(G):G.add_edge(a,b)
  G.remove_nodes_from(list(nx.isolates(G)));assert all(colorable3(nx.restricted_view(G,[],[e])) for e in G.edges);return G
 if f=='circulant':
  n=r.randint(8,16);return nx.circulant_graph(n,r.sample(range(1,n//2+1),r.randint(2,min(4,n//2))))
 if f=='cubic_line':return nx.line_graph(nx.random_regular_graph(3,r.choice([6,8,10]),seed=r))
 if f.startswith('regular'):return nx.random_regular_graph(int(f[-1]),r.choice([10,12,14,16]),seed=r)
 raise ValueError(f)
if __name__=='__main__':
 start=time.monotonic();seen={};prior=0;source=ROOT/'quartic_bridge.py';sha=hashlib.sha256(source.read_bytes()).hexdigest();assert DEGREE==4
 for fn in PRIOR+['structural_diversity_results.json','diversity_no_k4_results.json']:
  for row in json.loads((ROOT/fn).read_text()):
   G=nx.empty_graph(row['n']);G.add_edges_from(row.get('input_edges',row.get('edges')));prior+=add(seen,G)
 tasks=[];stats={}
 for i,f in enumerate(FAMILIES):
  counts=collections.Counter();limit=100 if f=='planar_critical' else 700
  for j in range(limit):
   seed=9100000+i*10000+j;counts['attempted']+=1;G=nx.convert_node_labels_to_integers(generate(f,random.Random(seed)),ordering='sorted');assert len(G)<=16
   if any(len(c)>=4 for c in nx.find_cliques(G)):counts['K4_excluded']+=1;continue
   sat=colorable3(G);key='SAT' if sat else 'UNSAT';target=5 if sat else 20
   if counts[key]>=target:continue
   if not add(seen,G):counts['duplicates']+=1;continue
   tasks.append((f'{f}:{seed}',len(G),canon(len(G),G.edges)));counts[key]+=1
   if counts['UNSAT']>=20 and (counts['SAT']>=5 or f in ['ore','planar_critical']):break
  stats[f]=dict(counts);print('GENERATED',f,dict(counts),flush=True)
 rows=[]
 with mp.Pool(4) as pool:
  for row in pool.imap_unordered(check,tasks):
   assert not row['has_K4'];rows.append(row)
   if len(rows)%20==0:print('TESTED',len(rows),'UNSAT refuted',sum(r['verdict']=='UNSAT' for r in rows),flush=True)
 assert hashlib.sha256(source.read_bytes()).hexdigest()==sha
 (ROOT/'ore_planar_circulant_results.json').write_text(json.dumps(rows,indent=2))
 grouped={}
 for f in FAMILIES:
  rs=[r for r in rows if r['family']==f];u=[r for r in rs if r['ground_truth']=='UNSAT'];s=[r for r in rs if r['ground_truth']=='SAT'];p=[r for r in u if r['verdict']=='UNSAT'];grouped[f]=dict(tested=len(rs),unsat=len(u),refuted=len(p),sat=len(s),false_refutations=sum(r['verdict']=='UNSAT' for r in s),undecided_unsat=len(u)-len(p))
 p=[r for r in rows if r['ground_truth']==r['verdict']=='UNSAT'];summary=dict(prior_unique=prior,new_graphs=len(rows),families=grouped,generation=stats,refuted=len(p),unsat=sum(r['ground_truth']=='UNSAT' for r in rows),sat=sum(r['ground_truth']=='SAT' for r in rows),false_refutations=sum(r['ground_truth']=='SAT' and r['verdict']=='UNSAT' for r in rows),multiplications=sum(r['multiplications'] for r in rows),median_refutation_s=statistics.median(r['closure_s'] for r in p) if p else None,max_n=max(r['n'] for r in rows),wall_s=time.monotonic()-start,degree=DEGREE,solver_sha256=sha,all_undecided_verified_closed=all(r['closure_verified'] for r in rows if r['verdict']=='UNDECIDED'))
 (ROOT/'ore_planar_circulant_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2),flush=True)
