import collections,hashlib,json,multiprocessing as mp,random,statistics,time,math
from itertools import combinations
from pathlib import Path
import networkx as nx
from test_structural_diversity import PRIOR,add,check
from test_more import colorable3
from quartic_bridge import canon,DEGREE
ROOT=Path(__file__).parent
FAMILIES=['nae_sat_gadgets','odd_cycle_network','mobius_ladder_chords','mixed_degree_configuration','triangle_overlap_network','lexicographic_product_induced','random_graph_contraction','complement_of_interval']
def generate(f,r):
 n=r.randint(12,16);G=nx.empty_graph(n)
 if f=='nae_sat_gadgets':
  k=r.choice([2,3,4]);G=nx.complete_graph(3);G.add_nodes_from(range(3,3+k));G.add_edges_from((0,i) for i in range(3,3+k));lits=[1,2]+list(range(3,3+k))
  for i in range(3,3+k):
   if len(G)+3<=16 and r.random()<.4:
    v=len(G);G.add_edges_from([(0,v),(i,v)]);lits.append(v)
  while len(G)+3<=16:
   vs=[r.choice(lits) for _ in range(3)] if r.random()<.3 else r.sample(lits,3)
   a=len(G);G.add_edges_from(combinations(range(a,a+3),2));G.add_edges_from(zip(range(a,a+3),vs))
 elif f=='odd_cycle_network':
  sizes=r.choice([(3,5,7),(5,5,5),(3,3,3,5),(7,7),(5,9),(3,5,5)])
  G=nx.disjoint_union_all([nx.cycle_graph(i) for i in sizes]);groups=[];a=0
  for s in sizes:groups.append(list(range(a,a+s)));a+=s
  pairs=[(u,v) for A,B in combinations(groups,2) for u in A for v in B];G.add_edges_from(r.sample(pairs,min(len(pairs),r.randint(12,24))))
 elif f=='mobius_ladder_chords':
  n=r.choice([10,12,14,16]);G=nx.cycle_graph(n);G.add_edges_from((i,i+n//2) for i in range(n//2));G.add_edges_from(r.sample(list(nx.non_edges(G)),r.randint(4,12)))
 elif f=='mixed_degree_configuration':
  ds=[r.choice([3,4,5,6]) for _ in range(n)];ds[-1]+=sum(ds)%2
  if nx.is_graphical(ds):
   G=nx.havel_hakimi_graph(ds)
   try:nx.double_edge_swap(G,nswap=3*n,max_tries=100*n,seed=r)
   except nx.NetworkXAlgorithmError:pass
 elif f=='triangle_overlap_network':
  ts=list(combinations(range(n),3));r.shuffle(ts)
  for t in ts[:r.randint(10,19)]:G.add_edges_from(combinations(t,2))
 elif f=='lexicographic_product_induced':
  a=r.randint(5,8);b=r.choice([2,3,4]);A=nx.gnp_random_graph(a,r.uniform(.25,.5),seed=r);B=nx.gnp_random_graph(b,r.uniform(.2,.6),seed=r);H=nx.lexicographic_product(A,B);G=H.subgraph(r.sample(list(H),min(n,len(H)))).copy()
 elif f=='random_graph_contraction':
  H=nx.gnp_random_graph(n+5,r.uniform(.12,.25),seed=r)
  for _ in range(5):
   if not H.number_of_edges():break
   u,v=r.choice(list(H.edges));H=nx.contracted_nodes(H,u,v,self_loops=False)
  G=H
 elif f=='complement_of_interval':
  intervals=[(a,a+r.uniform(.15,.65)) for a in [r.random() for _ in range(n)]];G.add_edges_from((i,j) for i,j in combinations(range(n),2) if intervals[i][1]<intervals[j][0] or intervals[j][1]<intervals[i][0])
 return nx.convert_node_labels_to_integers(G,ordering='sorted')
if __name__=='__main__':
 start=time.monotonic();seen={};prior=0;source=ROOT/'quartic_bridge.py';sha=hashlib.sha256(source.read_bytes()).hexdigest();assert DEGREE==4
 for fn in PRIOR+['structural_diversity_results.json','diversity_no_k4_results.json','ore_planar_circulant_results.json','geometric_networks_results.json','combinatorial_families_results.json']:
  for row in json.loads((ROOT/fn).read_text()):
   G=nx.empty_graph(row['n']);G.add_edges_from(row.get('input_edges',row.get('edges')));prior+=add(seen,G)
 tasks=[];stats={}
 for i,f in enumerate(FAMILIES):
  counts=collections.Counter()
  for j in range(750):
   seed=15000000+i*10000+j;counts['attempted']+=1;G=generate(f,random.Random(seed));assert len(G)<=16
   if any(len(c)>=4 for c in nx.find_cliques(G)):counts['K4_excluded']+=1;continue
   sat=colorable3(G);key='SAT' if sat else 'UNSAT';target=5 if sat else 20
   if counts[key]>=target:continue
   if not add(seen,G):counts['duplicates']+=1;continue
   tasks.append((f'{f}:{seed}',len(G),canon(len(G),G.edges)));counts[key]+=1
   if counts['UNSAT']>=20 and counts['SAT']>=5:break
  stats[f]=dict(counts);print('GENERATED',f,dict(counts),flush=True)
 rows=[]
 with mp.Pool(4) as pool:
  for row in pool.imap_unordered(check,tasks):
   assert not row['has_K4'];rows.append(row)
   if len(rows)%20==0:print('TESTED',len(rows),'UNSAT refuted',sum(r['verdict']=='UNSAT' for r in rows),flush=True)
 assert hashlib.sha256(source.read_bytes()).hexdigest()==sha
 (ROOT/'constraint_networks_results.json').write_text(json.dumps(rows,indent=2))
 grouped={}
 for f in FAMILIES:
  rs=[r for r in rows if r['family']==f];u=[r for r in rs if r['ground_truth']=='UNSAT'];s=[r for r in rs if r['ground_truth']=='SAT'];p=[r for r in u if r['verdict']=='UNSAT'];grouped[f]=dict(tested=len(rs),unsat=len(u),refuted=len(p),sat=len(s),false_refutations=sum(r['verdict']=='UNSAT' for r in s),undecided_unsat=len(u)-len(p))
 p=[r for r in rows if r['ground_truth']==r['verdict']=='UNSAT'];summary=dict(prior_unique=prior,new_graphs=len(rows),families=grouped,generation=stats,refuted=len(p),unsat=sum(r['ground_truth']=='UNSAT' for r in rows),sat=sum(r['ground_truth']=='SAT' for r in rows),false_refutations=sum(r['ground_truth']=='SAT' and r['verdict']=='UNSAT' for r in rows),multiplications=sum(r['multiplications'] for r in rows),median_refutation_s=statistics.median(r['closure_s'] for r in p) if p else None,max_n=max(r['n'] for r in rows),wall_s=time.monotonic()-start,degree=DEGREE,solver_sha256=sha,all_undecided_verified_closed=all(r['closure_verified'] for r in rows if r['verdict']=='UNDECIDED'))
 (ROOT/'constraint_networks_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2),flush=True)
