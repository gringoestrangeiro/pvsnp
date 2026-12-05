import collections,hashlib,json,multiprocessing as mp,random,statistics,time,math
from itertools import combinations
from pathlib import Path
import networkx as nx
from test_structural_diversity import PRIOR,add,check
from test_more import colorable3
from quartic_bridge import canon,DEGREE
ROOT=Path(__file__).parent
FAMILIES=['johnson_induced','kneser_induced','hamming_distance','bipartite_quotient','planted_frustration','dihedral_cayley_induced','square_induced','chordal_deletion','graph_amalgamation','generalized_petersen_induced']
def generate(f,r):
 from itertools import product
 n=r.randint(12,16);G=nx.empty_graph(n)
 if f in ['johnson_induced','kneser_induced']:
  k=r.choice([2,3]);m=r.randint(2*k+3,2*k+4);vs=list(map(set,r.sample(list(combinations(range(m),k)),n)));G.add_edges_from((i,j) for i,j in combinations(range(n),2) if len(vs[i]&vs[j])==(k-1 if f=='johnson_induced' else 0))
 elif f=='hamming_distance':
  q,d=r.choice([(2,5),(2,6),(3,3),(3,4)]);vs=r.sample(list(product(range(q),repeat=d)),n);ds=r.sample(range(1,d+1),r.choice([1,2]));G.add_edges_from((i,j) for i,j in combinations(range(n),2) if sum(a!=b for a,b in zip(vs[i],vs[j])) in ds)
 elif f=='bipartite_quotient':
  a,b=r.randint(9,12),r.randint(9,12);H=nx.bipartite.random_graph(a,b,r.uniform(.24,.55),seed=r);vs=list(H);r.shuffle(vs);labels=list(range(n))+[r.randrange(n) for _ in range(a+b-n)];mp=dict(zip(vs,labels));G.add_edges_from((mp[u],mp[v]) for u,v in H.edges if mp[u]!=mp[v])
 elif f=='planted_frustration':
  labels=[i%3 for i in range(n)];r.shuffle(labels);G.add_edges_from((i,j) for i,j in combinations(range(n),2) if labels[i]!=labels[j] and r.random()<.42);pairs=[(i,j) for i,j in combinations(range(n),2) if labels[i]==labels[j]];G.add_edges_from(r.sample(pairs,r.randint(1,5)))
 elif f=='dihedral_cayley_induced':
  m=r.randint(7,12);H=nx.empty_graph(2*m);ss=r.sample([(i,j) for i in range(m) for j in range(2) if (i,j)!=(0,0)],r.randint(2,5))
  for a in range(m):
   for b in range(2):
    for c,d in ss:H.add_edge(2*a+b,2*((a+(-1)**b*c)%m)+(b^d))
  G=H.subgraph(r.sample(list(H),min(n,len(H)))).copy()
 elif f=='square_induced':
  H=nx.power(nx.gnp_random_graph(r.randint(18,25),r.uniform(.08,.17),seed=r),2);G=H.subgraph(r.sample(list(H),n)).copy()
 elif f=='chordal_deletion':
  G=nx.complete_graph(4);ts=list(combinations(range(4),3))
  for v in range(4,n):
   t=r.choice(ts);G.add_edges_from((v,u) for u in t);ts.extend(tuple(sorted((v,a,b))) for a,b in combinations(t,2))
  G.remove_edges_from(r.sample(list(G.edges),r.randint(5,14)))
 elif f=='graph_amalgamation':
  k=r.choice([2,3,4]);a=r.randint(7,9);b=n-a+k;A=nx.gnp_random_graph(a,r.uniform(.35,.55),seed=r);B=nx.gnp_random_graph(b,r.uniform(.35,.55),seed=r);G.add_edges_from(A.edges);mapping=list(range(k))+list(range(a,n));r.shuffle(mapping);G.add_edges_from((mapping[u],mapping[v]) for u,v in B.edges)
 elif f=='generalized_petersen_induced':
  m=r.randint(7,10);k=r.randint(2,(m-1)//2);H=nx.empty_graph(2*m);H.add_edges_from((i,(i+1)%m) for i in range(m));H.add_edges_from((i,i+m) for i in range(m));H.add_edges_from((i+m,(i+k)%m+m) for i in range(m));G=H.subgraph(r.sample(list(H),min(n,len(H)))).copy()
 return nx.convert_node_labels_to_integers(G,ordering='sorted')
if __name__=='__main__':
 start=time.monotonic();seen={};prior=0;source=ROOT/'quartic_bridge.py';sha=hashlib.sha256(source.read_bytes()).hexdigest();assert DEGREE==4
 for fn in PRIOR+['structural_diversity_results.json','diversity_no_k4_results.json','ore_planar_circulant_results.json','geometric_networks_results.json']:
  for row in json.loads((ROOT/fn).read_text()):
   G=nx.empty_graph(row['n']);G.add_edges_from(row.get('input_edges',row.get('edges')));prior+=add(seen,G)
 tasks=[];stats={}
 for i,f in enumerate(FAMILIES):
  counts=collections.Counter()
  for j in range(1000):
   seed=12000000+i*10000+j;counts['attempted']+=1;G=generate(f,random.Random(seed));assert len(G)<=16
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
 (ROOT/'combinatorial_families_results.json').write_text(json.dumps(rows,indent=2))
 grouped={}
 for f in FAMILIES:
  rs=[r for r in rows if r['family']==f];u=[r for r in rs if r['ground_truth']=='UNSAT'];s=[r for r in rs if r['ground_truth']=='SAT'];p=[r for r in u if r['verdict']=='UNSAT'];grouped[f]=dict(tested=len(rs),unsat=len(u),refuted=len(p),sat=len(s),false_refutations=sum(r['verdict']=='UNSAT' for r in s),undecided_unsat=len(u)-len(p))
 p=[r for r in rows if r['ground_truth']==r['verdict']=='UNSAT'];summary=dict(prior_unique=prior,new_graphs=len(rows),families=grouped,generation=stats,refuted=len(p),unsat=sum(r['ground_truth']=='UNSAT' for r in rows),sat=sum(r['ground_truth']=='SAT' for r in rows),false_refutations=sum(r['ground_truth']=='SAT' and r['verdict']=='UNSAT' for r in rows),multiplications=sum(r['multiplications'] for r in rows),median_refutation_s=statistics.median(r['closure_s'] for r in p) if p else None,max_n=max(r['n'] for r in rows),wall_s=time.monotonic()-start,degree=DEGREE,solver_sha256=sha,all_undecided_verified_closed=all(r['closure_verified'] for r in rows if r['verdict']=='UNDECIDED'))
 (ROOT/'combinatorial_families_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2),flush=True)
