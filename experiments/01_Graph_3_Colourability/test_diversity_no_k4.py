"""Target independently confirmed UNSAT graphs without K4, no solver-based filtering."""
import collections,hashlib,json,multiprocessing as mp,time
from pathlib import Path
import networkx as nx
from test_structural_diversity import PRIOR,add,generate,check
from test_more import colorable3
from quartic_bridge import canon,DEGREE
ROOT=Path(__file__).parent
FAMILIES=['two_lift','intersection','circular_arc','block_model','induced_queen','induced_latin_square']
if __name__=='__main__':
 start=time.monotonic();seen={};prior=0;sha=hashlib.sha256((ROOT/'quartic_bridge.py').read_bytes()).hexdigest();assert DEGREE==4
 for fn in PRIOR+['structural_diversity_results.json']:
  for row in json.loads((ROOT/fn).read_text()):
   G=nx.empty_graph(row['n']);G.add_edges_from(row.get('input_edges',row.get('edges')));prior+=add(seen,G)
 tasks=[];stats={}
 for i,f in enumerate(FAMILIES):
  count=0;attempt=0;dup=0
  for j in range(3000):
   attempt+=1;seed=8100000+10000*i+j;G=nx.convert_node_labels_to_integers(generate(f,seed),ordering='sorted')
   if any(len(c)>=4 for c in nx.find_cliques(G)) or colorable3(G):continue
   if not add(seen,G):dup+=1;continue
   count+=1;tasks.append((f'{f}:{seed}',len(G),canon(len(G),G.edges)))
   if count==10:break
  stats[f]={'attempted':attempt,'selected':count,'duplicates':dup};print(f,stats[f],flush=True)
 rows=[]
 with mp.Pool(4) as pool:
  for r in pool.imap_unordered(check,tasks):
   assert not r['has_K4'] and r['ground_truth']=='UNSAT';rows.append(r)
   (ROOT/'diversity_no_k4_results.json').write_text(json.dumps(rows,indent=2))
 assert hashlib.sha256((ROOT/'quartic_bridge.py').read_bytes()).hexdigest()==sha
 summary={'prior_unique':prior,'new':len(rows),'refuted':sum(r['verdict']=='UNSAT' for r in rows),'stats':stats,'families':{f:dict(tested=sum(r['family']==f for r in rows),refuted=sum(r['family']==f and r['verdict']=='UNSAT' for r in rows)) for f in FAMILIES},'wall_s':time.monotonic()-start,'solver_sha256':sha,'degree':DEGREE,'multiplications':sum(r['multiplications'] for r in rows)}
 (ROOT/'diversity_no_k4_summary.json').write_text(json.dumps(summary,indent=2));print(json.dumps(summary,indent=2),flush=True)
