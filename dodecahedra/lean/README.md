# Lean files: tilings of space by dodecahedra with few shapes

These files prove, in Lean 4, the finite and combinatorial parts of
Sections 2, 6, 7, 8 and 9 of the paper. The geometry of the paper (convex polytopes, tilings, power diagrams,
Delaney symbols, Theorems A, B(a), C) is not formalized.

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Each file starts with `import Mathlib`,
imports nothing else and compiles on its own (`lake env lean <file>` in a project with these versions). No
file contains `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `opaque`.
Every file ends with `#print axioms` for the theorems of the tables below; the compiler
names at most `propext`, `Classical.choice`, `Quot.sound` there.

Finite checks are done by the kernel (`decide +kernel`, which adds no axiom). A step that is not proved is a
named hypothesis of the theorem and is listed in the column "Weaker than the paper".

Controls: four altered copies were compiled (the icosahedron with "five vertices
removed", one changed entry in the adjacency table of Γ, one pentagon removed from the list of the 42 sets,
54 in place of 55 in Theorem 7.5). Each fails to compile.

## Files

| File | Paper | Compile time |
|---|---|---|
| `Dodecahedron.lean` | Section 7 (Corollary 7.2, Remark 7.6), Section 9 ("Section 7") | 370 s |
| `Icosahedron.lean` | Section 2 (5-connected), Theorem 6.2 ("Box"), with (F2) as hypothesis | 49 s |
| `Cell600.lean` | Section 2 (the graph Γ, parts of (F1), (F2)), Theorem 6.2 ("Box") for Γ, no hypothesis | 59 s |
| `Counting.lean` | Theorem 7.5, equation (3), Remark 7.6, Lemma 8.2 (last step), numbers of Sections 3, 4 | 37 s |
| `Link.lean` | Lemma 7.1 | 29 s |

The times include about 25 s for loading Mathlib. `Dodecahedron.lean` needs up to 5.4 GB of memory, most of it Mathlib.

`Icosahedron.lean` and `Cell600.lean` both contain the definitions `HasBox`, `HasSquare` and the theorem
`no_box`, with the same text, because each file is self-contained. `Dodecahedron.lean` and
`Icosahedron.lean` share the helpers for bit masks.

The literal tables (`table`, `faces`, `masks` in `Dodecahedron.lean`; `edges`, `nbTable` in
`Icosahedron.lean`; `evenPerms`, `vertsLit`, `nb` in `Cell600.lean`) were written by scripts. Nothing is taken from them on
trust: the theorems below are statements on the graphs defined in the files, and the tables `masks`,
`nbTable`, `vertsLit`, `nb` are only certificates that the kernel checks (`small_sets`, `nb_sound`,
`verts_eq`, `table_lit`).

## How the objects of the paper are written

- The graph of the dodecahedron: `Dodecahedron.graph : SimpleGraph (Fin 20)`, given by the three neighbours of
  each vertex (`table`); the 12 pentagons are the lists `faces`. That this is the graph of the dodecahedron
  rests on `graph_regular`, `graph_card_edges`, `faces_spec`, `faces_at_vertex`, `faces_at_edge` (3-regular,
  30 edges, 12 induced circuits of length 5, three at each vertex and two at each edge) and on the fact, not
  in Lean, that such a map on a closed surface (Euler characteristic 20 - 30 + 12 = 2) is the dodecahedron.
- The graph of the icosahedron: `Icosahedron.graph : SimpleGraph (Fin 12)`, given by its 30 edges. Identified
  by `graph_regular` (5-regular) and `link_degree` (the neighbours of each vertex induce a circuit of length
  5), with the same kind of fact outside Lean.
- The graph Γ of the 600-cell: `Cell600.Γ : SimpleGraph (Fin 120)`. The vertices are the list `verts`, built
  as in Section 2 of the paper: `type1` (the 8 vectors (±1,0,0,0) permuted), `type2` (the 16 vectors
  (±1,±1,±1,±1)/2), `type3` (the 96 vectors from (±φ,±1,±φ⁻¹,0)/2 by the even permutations `evenPerms`;
  `evenPerms_spec` proves that these are 12 different permutations with an even number of inversions). A
  coordinate (a + b√5)/4 is the pair of integers (a, b); `mul_spec` proves that `mul` is the product of such
  numbers, in units of 1/16. Two vertices are adjacent if `dot` of them is (4, 4), that is, if the inner
  product is (4 + 4√5)/16 = φ/2. Not in Lean: that a + b√5 determines the integers a and b (√5 is
  irrational), which is what makes the comparison of pairs the comparison of real numbers.
- A set of edges of the dodecahedron (the heavy edges of a tile): a graph `H : SimpleGraph (Fin 20)` with
  `H ≤ graph`. `H.degree v` is the number of edges of `H` at `v`; `verts H` is the set of vertices that lie
  on an edge of `H`; `H = ⊥` means that `H` has no edge.
- "S induces a subgraph with all degrees at least 2": `MinDeg2 S`, every `v ∈ S` has at least two neighbours
  in `S`. The empty set has this property, so `small_sets` asks for a nonempty set.
- A periodic tiling in `Counting.lean`: three finite types `T`, `V`, `E` (tiles, vertices and edges modulo
  the lattice) and two relations `vin v t`, `ein e t` (the vertex, the edge lies in the tile). `tilesAt v` is
  f(v), `deg e` is the number of tiles at `e`, `heavy t` is the number of edges of `t` that lie in at least
  four tiles. N, V, E of the paper are `Fintype.card T`, `Fintype.card V`, `Fintype.card E`. Euler's relation
  V - E + 6N - N = 0 is written without subtraction: V + 6N = E + N.
- The link of a vertex in `Link.lean`: a finite set `Tri` of triangles, each a set of three link vertices.
  `deg x` is the number of triangles that contain `x`. In the paper a link vertex is an edge of the tiling at
  the vertex, and its degree is the number of tiles at this edge; "heavy" is "degree at least 4", "not heavy"
  is "degree 3".

## Dodecahedron.lean

| Lean name | Paper | Meaning | Weaker than the paper |
|---|---|---|---|
| `graph_regular` | Section 7 | every vertex of `graph` has three neighbours | no |
| `graph_card_edges` | Section 7 | `graph` has 30 edges | no |
| `faces_spec` | Section 7 | each of the 12 lists in `faces` has five different vertices, and two of its vertices are adjacent in `graph` exactly if they are consecutive on the list (an induced circuit of length 5) | no |
| `faces_at_vertex` | Section 7 | every vertex lies on exactly three faces | no |
| `faces_at_edge` | Section 7 | every edge lies on exactly two faces | no |
| `small_sets` | Section 9, paragraph "Section 7"; Remark 7.6 | a set S of vertices is nonempty, has at most eight elements and satisfies `MinDeg2` if and only if it is the vertex set of a pentagon (`IsPentagon`) or of two pentagons with exactly two common vertices, that is, a common edge (`IsPentagonPair`) | no; it is the statement of Section 9 with "nonempty" added (the empty set also induces a graph with all degrees at least 2). All 2^20 vertex sets are checked, not only those with at most eight vertices |
| `card_pentagonSets` | Section 9 | there are 12 vertex sets of pentagons | no |
| `card_pairSets` | Section 9 | there are 30 vertex sets of pairs of pentagons with a common edge | no |
| `mem_pentagonSets` | Section 9 | `S ∈ pentagonSets` if and only if `IsPentagon S` | (links the two tables to `small_sets`) |
| `mem_pairSets` | Section 9 | `S ∈ pairSets` if and only if `IsPentagonPair S` | (links the two tables to `small_sets`) |
| `cycle_length` | proof of Corollary 7.2: "the circuits in the graph of the dodecahedron have length at least 5, with equality only for the boundaries of the pentagons" | every closed walk that is a cycle (`SimpleGraph.Walk.IsCycle`) has length at least 5, and if the length is 5 its vertex set is that of a pentagon | no (by `faces_spec` a circuit on the vertices of a pentagon is its boundary) |
| `heavy_edges` | Corollary 7.2 | if `H ≤ graph` and no vertex lies on exactly one edge of `H`, then `H` has no edge, or it has at least five edges, and if exactly five, they are the five edges of one face | the hypothesis "no vertex lies on exactly one heavy edge" is Lemma 7.1; it is a hypothesis here (Lemma 7.1 itself is in `Link.lean`, in combinatorial form). The first sentence of Corollary 7.2 (degrees 2 or 3) is this hypothesis. Otherwise the statement of the paper |
| `heavy_edges'` | Corollary 7.2 | the same with the hypothesis "the number of edges of `H` at each vertex is 0, 2 or 3" | as before |
| `eight_vertices` | Remark 7.6: "such a subgraph of the dodecahedron graph has at least eight vertices" | if `H ≤ graph` has an edge, no vertex lies on exactly one edge of `H`, and `H` is not the set of edges of a face, then at least eight vertices lie on edges of `H` | no |
| `pentagon_example` | Corollary 7.2 | the five edges of a face satisfy the hypotheses of `heavy_edges` and are five edges: the hypotheses can hold, and the case of equality occurs | (an example) |

## Icosahedron.lean

| Lean name | Paper | Meaning | Weaker than the paper |
|---|---|---|---|
| `graph_regular` | Section 2 | every vertex of `graph` has five neighbours | no |
| `graph_card_edges` | Section 2 | `graph` has 30 edges | no |
| `link_degree` | Section 2 | if p and v are adjacent, they have exactly two common neighbours (the neighbours of p induce a circuit of length 5) | no |
| `common_neighbours` | proof of Theorem 6.2, "Box": "Two vertices of the icosahedron graph that are not adjacent have no common neighbour or exactly two, and in the second case these two are adjacent" | for different non-adjacent u, v the set `common u v` has 0 elements, or it has 2 elements and these are adjacent | no |
| `common_adj` | the same | two different common neighbours of two different non-adjacent vertices are adjacent | follows from `common_neighbours` |
| `five_connected` | Section 2, after (F3): "The graph of the icosahedron is 5-connected: it stays connected if at most four vertices are removed"; used in Step 1 of Theorem 6.2 and in Theorem 4.3(b) | for every set S of at least eight vertices the induced graph on S is connected (`SimpleGraph.Connected`) | no |
| `five_connected'` | the same | for every set X of at most four vertices the induced graph on the complement of X is connected | no |
| `not_six_connected` | Section 2 | the five neighbours of a vertex separate it from the other vertices: 4 cannot be replaced by 5 | (a control) |
| `no_box` | Theorem 6.2, paragraph "Box" | let G be any graph such that (`hico`) among the neighbours of a vertex, two different common neighbours of two different non-adjacent vertices are adjacent, and (`hfive`) the common neighbours of two adjacent vertices contain no circuit of length 4. Then there are no p, q, a, b, c, d with p ≠ q, a ≠ c, b ≠ d, p and q adjacent to each of a, b, c, d, and a b c d a circuit (`HasBox`) | the two properties of Γ are hypotheses in this file; they are proved for Γ in `Cell600.lean`. The statement is only the paragraph "Box": that the six cells of the faces of a box have these adjacencies and are different is Steps 1 to 3 and Definition 6.1, not in Lean. The Lean statement needs only three of the fifteen inequalities between the six cells |
| `no_box_F2` | Theorem 6.2, paragraph "Box" | the same conclusion for any graph G in which, for every p, the graph induced on the neighbours of p is isomorphic to `Icosahedron.graph`, and for adjacent a, c the graph induced on their common neighbours is isomorphic to the circuit `SimpleGraph.cycleGraph 5` | (F2) is the hypothesis, in the words of the paper; the first half of (F2) is not proved for Γ in Lean (see `Cell600.lean`) |
| `no_box_hypotheses_hold` | Theorem 6.2 | the hypotheses `hico` and `hfive` of `no_box` hold in the graph of the icosahedron itself | (an example that the hypotheses are consistent; the example that matters is Γ in `Cell600.lean`) |

## Cell600.lean

| Lean name | Paper | Meaning | Weaker than the paper |
|---|---|---|---|
| `mul_spec` | Section 2 | the product of (a + b√5)/4 and (c + d√5)/4 is (e + f√5)/16 with (e, f) = `mul (a, b) (c, d)`, in the real numbers | (justifies the integer arithmetic) |
| `evenPerms_spec` | Section 2 | `evenPerms` has 12 different entries, each a permutation of 0, 1, 2, 3 with an even number of inversions | no |
| `card_verts` | Section 2: "The 120 vertices of the 600-cell" | `verts` has 120 different entries, each of norm 1 | no |
| `Γ_regular` | (F2) | every vertex of Γ has exactly 12 neighbours | no |
| `triangle_two` | (F1): "Every triangle lies in exactly two 4-cliques" | three pairwise adjacent vertices have exactly two common neighbours | no |
| `no_five_clique` | (F1): "none of five" | two common neighbours of the vertices of a triangle are not adjacent | no. Not proved: the number 600 of the cliques of four vertices |
| `common_circuit` | (F2): "The common neighbours of two adjacent cells induce a circuit of length 5" | two adjacent vertices have exactly five common neighbours, and each of these is adjacent to exactly two of the five | the graph induced on the five is 2-regular; that a 2-regular graph on five vertices is a circuit of length 5 is not a Lean statement (the consequence used by the paper is `no_square`) |
| `link_degree` | (F2): "The 12 neighbours of a cell induce the graph of the icosahedron" | each of the 12 neighbours of a vertex is adjacent to exactly five of them | much weaker: the isomorphism with the graph of the icosahedron is not proved. The property of the icosahedron that the paper uses is `link_property` |
| `no_square` | (F2), as used in Theorem 6.2, "Box" | the common neighbours of two adjacent vertices of Γ contain no circuit of length 4 | no |
| `link_property` | (F2), as used in Theorem 6.2, "Box" | among the neighbours of a vertex of Γ, two different common neighbours of two different non-adjacent vertices are adjacent | no |
| `no_box` | Theorem 6.2, paragraph "Box" | the same theorem as `Icosahedron.no_box` | see there |
| `Γ_no_box` | Theorem 6.2, paragraph "Box" | Γ has no six vertices p, q, a, b, c, d with p ≠ q, a ≠ c, b ≠ d, with p and q adjacent to each of a, b, c, d and with a b c d a circuit | no hypothesis. It is the paragraph "Box" only: Definition 6.1, Steps 1 to 3 and the cases "Tetrahedron" and "Prism" are not in Lean |

## Counting.lean

| Lean name | Paper | Meaning | Weaker than the paper |
|---|---|---|---|
| `vertex_bound` | Theorem 7.5, first inequality | if every tile has 20 vertices and every vertex lies in at least four tiles, then V ≤ 5N, and V = 5N only if every vertex lies in exactly four tiles | not strict. The hypotheses (20 vertices, f(v) ≥ 4, the passage to the quotient by the lattice) are the geometric input |
| `vertex_bound_strict` | Theorem 7.5: V/N < 5 | the same with V < 5N, if not every vertex lies in exactly four tiles | Böröczky's lemma is the hypothesis `hBoroczky` |
| `excess` | equation (3) | if every tile has 30 edges, every edge lies in at least three tiles and V + 6N = E + N, then the sum of deg(e) - 3 plus 3V is 15N | Euler's relation on the 3-torus is a hypothesis |
| `heavy_bound` | Theorem 7.5, second inequality | under the hypotheses of `excess`, if every tile has at least five heavy edges, then 12V ≤ 55N, and 12V = 55N only if every tile has exactly five heavy edges and every heavy edge lies in exactly four tiles | not strict. "A tile with a heavy edge has at least five" is Corollary 7.2 (`Dodecahedron.heavy_edges`), here the hypothesis `h5` |
| `heavy_bound_strict` | Theorem 7.5: V/N < 55/12 | the same with 12V < 55N | the conclusion of Lemmas 7.3 and 7.4 (it is impossible that every tile has exactly five heavy edges and all heavy edges lie in four tiles) is the hypothesis `hLemmas`; these two lemmas are not in Lean |
| `sum_inv_le_25_6` | Remark 7.6: V/N ≤ 15/4 + 5/12 = 25/6 | if g ≥ 4 on a set of 20 elements and g ≥ 12 on at least five of them, the sum of 1/g is at most 25/6 | only the estimate; that V/N is the sum of 1/f(v) over the vertices of a tile, and that f(v) ≥ 12 at five vertices, are not in Lean |
| `sum_inv_le_13_3` | Remark 7.6: V/N ≤ 12/4 + 8/6 = 13/3 | if g ≥ 4 on a set of 20 elements and g ≥ 6 on at least eight of them, the sum of 1/g is at most 13/3 | only the estimate (the eight vertices are `Dodecahedron.eight_vertices`) |
| `euler_orbit` | Lemma 8.2, "This is (5)" | if the sum over x in Y of n (1/(2 m(x)) - 1/4 + 1/(2ν)) is 2, then the sum over x in Y of (1/ν + 1/m(x) - 1/2) is 4/n | only this step; Euler's formula for the link and the list of the orders n are not in Lean |
| `paper_arithmetic` | text after Theorem 4.3, Sections 3, 4, 7 | 559 - 1134 + 6·115 - 115 = 0; 1088 + 45 + 1 = 1134; 3·1088 + 4·45 + 6·1 = 30·115 and 45·1 + 1·3 = 15·115 - 3·559 (equation (3) for the printed numbers of edges); 6·12 + 6·9 + 6·5 + 6·5 = 4·45 + 6·1 (the heavy edges of rows 0 to 3 counted with their tiles); 2·4 + 13·3 + 5·2 = 57; 2+2+3+3+3+13·6+12+12 = 115; (116+4)/2 = 60; 15/4 + 5/12 = 25/6; 12/4 + 8/6 = 13/3 | arithmetic only; the numbers themselves come from the programs |
| `paper_numbers` | Theorem 7.5 | the numbers of the 120-cell (N = 120, V = 600, E = 1200) satisfy the numerical hypotheses of `vertex_bound` and `excess` with V = 5N; the numbers of the tiling of Theorem 4.3 satisfy V < 5N and not 12V ≤ 55N | (shows that the hypotheses are not contradictory and that the hypothesis `h5` of `heavy_bound` cannot be dropped) |

## Link.lean

| Lean name | Paper | Meaning | Weaker than the paper |
|---|---|---|---|
| `link_tetrahedron` | Lemma 7.1 and its proof | let `Tri` be a finite set of triangles (sets of three vertices) such that every edge of a triangle lies in exactly two triangles (`hedge`) and any nonempty set of triangles that is closed under passing to a triangle with a common edge is all of `Tri` (`hconn`). If a, b, c are different, {a, b, c} is a triangle and a, b have degree 3, then `Tri` consists of the four triangles on a, b, c, d for some further vertex d, `Tri` has four elements, c has degree 3 and no vertex has degree more than 3 | the link is a combinatorial surface here: a triangle is its set of corners, so two triangles with the same corners are not distinguished (in the paper the link is a triangulated sphere whose graph has no multiple edges and whose degrees are at least 3; then different triangles have different corner sets). That the link of a vertex of the tiling has the properties `hedge` and `hconn` is not in Lean. The property "the triangles at a vertex form one circuit" is not needed |
| `third_degree` | Lemma 7.1, first sentence | under the same hypotheses c has degree 3: if two of the three edges of the tile at the vertex are not heavy, the third is not heavy. With degrees at least 3 this is "the number of heavy edges is not 1" | the count "0, 2 or 3" is stated as this implication |
| `four_tiles` | Lemma 7.1, second sentence | under the same hypotheses there are four triangles (f(v) = 4) and no vertex has degree more than 3 (no edge at v is heavy) | as for `link_tetrahedron` |
| `tetrahedron_example` | Lemma 7.1 | the four faces of a tetrahedron satisfy the hypotheses of `link_tetrahedron`, and all degrees are 3 | (an example) |

## What is not in Lean

Lemma 2.1, Proposition 3.1, Lemma 4.1 to Theorem 4.3 (except the numbers), Section 5, Definition 6.1 and
Steps 1 to 3 and the cases "Tetrahedron" and "Prism" of Theorem 6.2, Lemmas 7.3 and 7.4, Böröczky's lemma,
the passage from a periodic tiling to the finite counts of Theorem 7.5, all of Section 8 except the last
step of Lemma 8.2, the first sentence of (F2) as an isomorphism, the number 600 in (F1), and (F3).
