import collections,hashlib,json,multiprocessing as mp,random,statistics,time,math
from itertools import combinations
from pathlib import Path
import networkx as nx
from test_structural_diversity import PRIOR,add,check
from test_more import colorable3
from quartic_bridge import canon,DEGREE
ROOT=Path(__file__).parent
FAMILIES=['unit_disk','circle_chords','segment_intersection','preferential_attachment','small_world','hypergraph_shadow','toroidal_triangular','random_dot_product']
def generate(f,r):
 n=r.randint(12,16);G=nx.empty_graph(n)
 if f=='unit_disk':
  ps=[(r.random(),r.random()) for _ in range(n)];rad=r.uniform(.26,.47);G.add_edges_from((i,j) for i,j in combinations(range(n),2) if math.dist(ps[i],ps[j])<=rad)
 elif f=='circle_chords':
  p=list(range(2*n));r.shuffle(p);ch=[sorted(p[2*i:2*i+2]) for i in range(n)];G.add_edges_from((i,j) for i,j in combinations(range(n),2) if (ch[i][0]<ch[j][0]<ch[i][1]) != (ch[i][0]<ch[j][1]<ch[i][1]))
 elif f=='segment_intersection':
  seg=[((r.random(),r.random()),(r.random(),r.random())) for _ in range(n)]
  def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
  def cross(a,b,c,d):return orient(a,b,c)*orient(a,b,d)<0 and orient(c,d,a)*orient(c,d,b)<0
  G.add_edges_from((i,j) for i,j in combinations(range(n),2) if cross(*seg[i],*seg[j]))
 elif f=='preferential_attachment':G=nx.powerlaw_cluster_graph(n,r.choice([2,3,4]),r.uniform(0,.35),seed=r)
 elif f=='small_world':G=nx.watts_strogatz_graph(n,r.choice([4,6]),r.uniform(.12,.95),seed=r)
 elif f=='hypergraph_shadow':
  triples=list(combinations(range(n),3));r.shuffle(triples)
  for t in triples[:r.randint(n//2,n+2)]:G.add_edges_from(combinations(t,2))
 elif f=='toroidal_triangular':
  a,b=r.choice([(4,4),(3,5),(4,5),(5,5),(4,6)]);H=nx.Graph();H.add_nodes_from((i,j) for i in range(a) for j in range(b));H.add_edges_from(((i,j),((i+u)%a,(j+v)%b)) for i,j in H for u,v in [(1,0),(0,1),(1,1)]);G=H.subgraph(r.sample(list(H),min(n,len(H)))).copy()
 elif f=='random_dot_product':
  vec=[[r.random()*.65 for _ in range(3)] for i in range(n)];G.add_edges_from((i,j) for i,j in combinations(range(n),2) if r.random()<sum(x*y for x,y in zip(vec[i],vec[j])))
 return nx.convert_node_labels_to_integers(G,ordering='sorted')
if __name__=='__main__':
 start=time.monotonic();seen={};prior=0;source=ROOT/'quartic_bridge.py';sha=hashlib.sha256(source.read_bytes()).hexdigest();assert DEGREE==4
 for fn in PRIOR+['structural_diversity_results.json','diversity_no_k4_results.json','ore_planar_circulant_results.json']:
  for row in json.loads((ROOT/fn).read_text()):
   G=nx.empty_graph(row['n']);G.add_edges_from(row.get('input_edges',row.get('edges')));prior+=add(seen,G)
 tasks=[];stats={}
 for i,f in enumerate(FAMILIES):
  counts=collections.Counter()
  for j in range(2500):
   seed=10100000+i*10000+j;counts['attempted']+=1;G=generate(f,random.Random(seed));assert len(G)<=16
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
 (ROOT/'geometric_networks_results.json').write_text(json.dumps(rows,indent=2))
 grouped={}
 for f in FAMILIES:
  rs=[r for r in rows if r['family']==f];u=[r for r in rs if r['ground_truth']=='UNSAT'];s=[r for r in rs if r['ground_truth']=='SAT'];p=[r for r in u if r['verdict']=='UNSAT'];grouped[f]=dict(tested=len(rs),unsat=len(u),refuted=len(p),sat=len(s),false_refutations=sum(r['verdict']=='UNSAT' for r in s),undecided_unsat=len(u)-len(p))
 p=[r for r in rows if r['ground_truth']==r['verdict']=='UNSAT'];summary=dict(prior_unique=prior,new_graphs=len(rows),families=grouped,generation=stats,refuted=len(p),unsat=sum(r['ground_truth']=='UNSAT' for r in rows),sat=sum(r['ground_truth']=='SAT' for r in rows),false_refutations=sum(r['ground_truth']=='SAT' and r['verdict']=='UNSAT' for r in rows),multiplications=sum(r['multiplications'] for r in rows),median_refutation_s=statistics.median(r['closure_s'] for r in p) if p else None,max_n=max(r['n'] for r in rows),wall_s=time.monotonic()-start,degree=DEGREE,solver_sha256=sha,all_undecided_verified_closed=all(r['closure_verified'] for r in rows if r['verdict']=='UNDECIDED'))
 (ROOT/'geometric_networks_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2),flush=True)
