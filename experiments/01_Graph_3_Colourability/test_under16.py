"""Deterministic whole-graph benchmarks <=16 vertices, exact GF(3) degree 4.
Backtracking is independent ground truth only. No round/rank cutoff in Closure4.
"""
import json,time,multiprocessing as mp
from pathlib import Path
from itertools import combinations
import networkx as nx
from quartic_bridge import Closure4,canon
from test_more import colorable3,hajos

def generalized_myc(m,layers):
    G=nx.Graph();G.add_nodes_from(range(m*layers+1));a=m*layers
    for i in range(m):
        j=(i+1)%m;G.add_edge(i,j)
        for k in range(layers-1):
            G.add_edge(k*m+i,(k+1)*m+j);G.add_edge(k*m+j,(k+1)*m+i)
        G.add_edge((layers-1)*m+i,a)
    return G

def inputs():
    out=[('M3(C5)',generalized_myc(5,3)),('M4(C3)',generalized_myc(3,4)),('M5(C3)',generalized_myc(3,5)),('Mycielskian C7',nx.mycielskian(nx.cycle_graph(7))),('Mycielskian K3',nx.mycielskian(nx.complete_graph(3))),('Chvatal',nx.chvatal_graph()),('Heawood',nx.heawood_graph()),('Dodecahedron induced subgraph',nx.dodecahedral_graph().subgraph(range(16)).copy())]
    G=nx.complete_graph(4)
    for i in range(1,5):
        G=hajos(G,nx.complete_graph(4))
        if i>=2:out.append((f'Hajos chain {i+1} K4',G))
    vs=[i for i in range(32) if i.bit_count()%2==0];G=nx.Graph();G.add_nodes_from(vs);G.add_edges_from((u,v) for u,v in combinations(vs,2) if (u^v).bit_count()==4);out.append(('Clebsch',G))
    G=nx.Graph();G.add_nodes_from(range(16));G.add_edges_from((4*i+j,4*((i+a)%4)+(j+b)%4) for i in range(4) for j in range(4) for a,b in [(1,0),(0,1),(1,1)]);out.append(('Shrikhande',G))
    for n in (12,14,16):
        for i,p in enumerate((.20,.24,.28,.32,.36,.40,.44,.48)):
            out.append((f'Random G({n},{p:.2f}) seed {900+n*10+i}',nx.gnp_random_graph(n,p,seed=900+n*10+i)))
    for name,G in out:
        G=nx.convert_node_labels_to_integers(G,ordering='sorted');assert len(G)<=16
        yield (name,len(G),canon(len(G),G.edges))

def run(task):
    name,n,es=task;G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(es)
    st=time.perf_counter();truth=colorable3(G);truth_time=time.perf_counter()-st
    st=time.perf_counter();C=Closure4(n,es);elapsed=time.perf_counter()-st
    st=time.perf_counter();verified=None if C.refuted else C.verify_closed(es);audit_time=time.perf_counter()-st
    return dict(name=name,n=n,m=len(es),input_edges=es,degree=4,ground_truth='SAT' if truth else 'UNSAT',verdict='UNSAT' if C.refuted else 'UNDECIDED',closure_verified=verified,rank=len(C.rows),columns=len(C.mons),multiplications=C.multiplications,queue_empty=not C.queue,closure_s=elapsed,ground_truth_s=truth_time,audit_s=audit_time)

if __name__=='__main__':
    tasks=list(inputs());results=[];path=Path(__file__).with_name('under16_results.json')
    with mp.Pool(4) as pool:
        for r in pool.imap_unordered(run,tasks):
            results.append(r);path.write_text(json.dumps(results,indent=2));print(r['name'],r['n'],r['m'],r['ground_truth'],r['verdict'],round(r['closure_s'],4),r['closure_verified'],flush=True)
    print('DONE',len(results),flush=True)
