# Section 7: vertex sets of the dodecahedron graph that carry a subgraph with all degrees at least 2 (the induced graph then has it too)
# usage: python small_subgraphs.py [control]    control: two edges ab, cd of the graph are replaced by ad, cb
import itertools, sys, networkx as nx
G = nx.dodecahedral_graph()
if 'control' in sys.argv:
    a, b = 0, 1; c, d = next((c, d) for c, d in G.edges if not {c, d} & {a, b} and not G.has_edge(a, d) and not G.has_edge(c, b))
    G.remove_edges_from([(a, b), (c, d)]); G.add_edges_from([(a, d), (c, b)]); print('control: two edges exchanged')
A = [sum(1 << w for w in G[v]) for v in range(20)]
for n in range(3, 9):
    good = []
    for I in itertools.combinations(range(20), n):
        m = sum(1 << v for v in I)
        if all(bin(A[v] & m).count('1') >= 2 for v in I): good.append(I)
    print(n, 'vertices:', len(good), 'edges', sorted({G.subgraph(I).number_of_edges() for I in good}))
