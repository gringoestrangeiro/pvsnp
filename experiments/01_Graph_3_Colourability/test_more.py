"""Benchmark unmodified quartic_bridge.py on deterministic graph instances."""
import json,time,multiprocessing as mp
from pathlib import Path
import networkx as nx
from quartic_bridge import bridge_products,canon

def colorable3(G):
    colors={}
    def visit():
        if len(colors)==len(G):return True
        v=max((v for v in G if v not in colors),key=lambda v:(len({colors[w] for w in G[v] if w in colors}),G.degree(v),-v))
        used={colors[w] for w in G[v] if w in colors}
        for c in range(3):
            if c not in used:
                colors[v]=c
                if visit():return True
                del colors[v]
        return False
    return visit()

def candidates(G):
    return sorted((x,u,v) for u,v in canon(len(G),G.edges) for x in G if x not in (u,v) and not G.has_edge(x,u) and not G.has_edge(x,v))

def hajos(A,B):
    n=len(A);A=A.copy();B=nx.relabel_nodes(B,{i:i+n for i in B});a,b=sorted(A.edges)[0];c,d=sorted(B.edges)[0];A.remove_edge(a,b);B.remove_edge(c,d);C=nx.compose(A,B);C.add_edge(b,d);C=nx.contracted_nodes(C,a,c,self_loops=False);return nx.convert_node_labels_to_integers(C,ordering='sorted')

def run(task):
    name,n,es,t,truth=task;start=time.monotonic();r=bridge_products(n,es,*t);r.update(name=name,ground_truth_3colorable=truth,elapsed_s=round(time.monotonic()-start,3),input_edges=es);return r

def tasks():
    graphs=[('Odd wheel W6',nx.wheel_graph(6)),('Odd wheel W8',nx.wheel_graph(8)),('Odd wheel W10',nx.wheel_graph(10)),('Complement C7',nx.complement(nx.cycle_graph(7))),('Moser spindle (Hajos K4+K4)',hajos(nx.complete_graph(4),nx.complete_graph(4))),('Hajos chain (3 K4)',hajos(hajos(nx.complete_graph(4),nx.complete_graph(4)),nx.complete_graph(4))),('Chvatal',nx.chvatal_graph()),('Grotzsch',nx.mycielskian(nx.cycle_graph(5))),('Petersen (control)',nx.petersen_graph()),('C7 (control)',nx.cycle_graph(7)),('K3,3 (control)',nx.complete_bipartite_graph(3,3))]
    i=0
    for G in nx.graph_atlas_g():
        if len(G)!=7 or not nx.is_connected(G) or min(dict(G.degree()).values())<3 or not candidates(G):continue
        if colorable3(G):continue
        if not all(colorable3(nx.restricted_view(G,[],[e])) for e in G.edges):continue
        i+=1;graphs.append((f'Atlas 4-critical #{i}',G))
        if i==6:break
    for seed in range(41,45):graphs.append((f'Random G(8,0.55), seed {seed}',nx.gnp_random_graph(8,0.55,seed=seed)))
    for name,G in graphs:
        G=nx.convert_node_labels_to_integers(G,ordering='sorted');cs=candidates(G)
        if not cs:continue
        truth=colorable3(G);es=canon(len(G),G.edges)
        selected=[cs[0]] if len(G)>10 else sorted({cs[0],cs[-1]})
        for t in selected:yield name,len(G),es,t,truth

if __name__=='__main__':
    path=Path(__file__).with_name('more_colouring_results.json');results=[];ts=list(tasks());print('TASKS',len(ts),flush=True)
    with mp.Pool(4) as pool:
        for r in pool.imap_unordered(run,ts):
            results.append(r);path.write_text(json.dumps(results,indent=2));print(r['name'],r['triple'],'eligible',r['eligible'],'P1',r['P1_pass'],'P2',r['P2_pass'],'of',r['edges'],'seconds',r['elapsed_s'],flush=True)
    print('DONE',flush=True)
