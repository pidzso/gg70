import Mathlib

/-!
# The graph of the dodecahedron (Sections 7 and 9 of the paper)

The graph of the dodecahedron is given by an explicit table of the three neighbours of each of
its 20 vertices `0, ..., 19`, and its 12 pentagons by an explicit list `faces`.

Main results (see `README.md` for the exact relation to the paper):

* `graph_regular`, `graph_card_edges`, `faces_spec`, `faces_at_vertex`, `faces_at_edge`:
  the graph is 3-regular with 30 edges, the 12 listed faces are induced circuits of length 5,
  three at each vertex and two at each edge.
* `small_sets`: a set `S` of at most eight vertices is nonempty and induces a subgraph with all
  degrees at least 2 if and only if it is the vertex set of a pentagon or of two pentagons with a
  common edge (Section 9, "Section 7"); `card_pentagonSets`, `card_pairSets`: there are 12 and 30
  such sets.
* `cycle_length`: every circuit has length at least 5, and a circuit of length 5 runs through the
  vertices of a pentagon (used in the proof of Corollary 7.2).
* `heavy_edges`: Corollary 7.2 as a statement on sets of edges.
* `eight_vertices`: the statement on subgraphs used in Remark 7.6.

The check of all `2^20` vertex sets is done by the kernel (`decide +kernel`) on bit masks,
in 64 ranges of `2^14` masks.
-/

namespace Dodecahedron

/-! ## Bit masks -/

/-- `allRange k b p` checks `p m` for all `m` with `b ≤ m < b + 2^k`. -/
def allRange : Nat → Nat → (Nat → Bool) → Bool
  | 0, b, p => p b
  | k + 1, b, p => allRange k b p && allRange k (b + 2 ^ k) p

theorem allRange_spec : ∀ (k b : Nat) (p : Nat → Bool), allRange k b p = true →
    ∀ m, b ≤ m → m < b + 2 ^ k → p m = true := by
  intro k
  induction k with
  | zero =>
    intro b p h m h1 h2
    have hm : m = b := by
      simp only [pow_zero] at h2
      omega
    rw [hm]
    exact h
  | succ k ih =>
    intro b p h m h1 h2
    simp only [allRange, Bool.and_eq_true] at h
    have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    by_cases hm : m < b + 2 ^ k
    · exact ih b p h.1 m h1 hm
    · exact ih (b + 2 ^ k) p h.2 m (by omega) (by omega)

/-- The number with the bits `f 0, ..., f (n-1)`. -/
def build : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (build n (fun i => f (i + 1)))

theorem testBit_build : ∀ (n : Nat) (f : Nat → Bool) (i : Nat),
    (build n f).testBit i = (decide (i < n) && f i) := by
  intro n
  induction n with
  | zero => intro f i; simp [build]
  | succ n ih =>
    intro f i
    cases i with
    | zero => simp [build]
    | succ i => simp [build, Nat.testBit_bit_succ, ih]

theorem build_lt (n : Nat) (f : Nat → Bool) : build n f < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_build]
  have h : ¬ i < n := by omega
  simp [h]

/-- The vertex set with bit mask `m`. -/
def decode (m : Nat) : Finset (Fin 20) := Finset.univ.filter (fun v => m.testBit v.val = true)

/-- The bits of the mask of a vertex set. -/
def maskFun (S : Finset (Fin 20)) (i : Nat) : Bool :=
  decide (∃ h : i < 20, (⟨i, h⟩ : Fin 20) ∈ S)

theorem maskFun_val (S : Finset (Fin 20)) (v : Fin 20) : maskFun S v.val = decide (v ∈ S) := by
  have key : (∃ h : v.val < 20, (⟨v.val, h⟩ : Fin 20) ∈ S) ↔ v ∈ S :=
    ⟨fun ⟨_, hm⟩ => hm, fun h => ⟨v.isLt, h⟩⟩
  unfold maskFun
  exact decide_eq_decide.mpr key

/-- The bit mask of a vertex set. -/
def mask (S : Finset (Fin 20)) : Nat := build 20 (maskFun S)

theorem mask_lt (S : Finset (Fin 20)) : mask S < 2 ^ 20 := build_lt 20 _

theorem testBit_mask (S : Finset (Fin 20)) (v : Fin 20) :
    (mask S).testBit v.val = decide (v ∈ S) := by
  unfold mask
  rw [testBit_build, maskFun_val]
  simp [v.isLt]

theorem decode_mask (S : Finset (Fin 20)) : decode (mask S) = S := by
  ext v
  simp [decode, testBit_mask]

theorem decode_zero : decode 0 = ∅ := by
  ext v
  simp [decode]

/-! ## The graph -/

/-- Rows `(v, a, b, c)`: the vertex `v` has the neighbours `a, b, c`. -/
def table : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 10, 19), (1, 0, 2, 8), (2, 1, 3, 6), (3, 2, 4, 19), (4, 3, 5, 17), (5, 4, 6, 15),
   (6, 2, 5, 7), (7, 6, 8, 14), (8, 1, 7, 9), (9, 8, 10, 13), (10, 0, 9, 11), (11, 10, 12, 18),
   (12, 11, 13, 16), (13, 9, 12, 14), (14, 7, 13, 15), (15, 5, 14, 16), (16, 12, 15, 17),
   (17, 4, 16, 18), (18, 11, 17, 19), (19, 0, 3, 18)]

/-- Adjacency of the vertices with the numbers `v` and `w`. -/
def adjB (v w : Nat) : Bool :=
  table.any (fun r => r.1 == v && (r.2.1 == w || r.2.2.1 == w || r.2.2.2 == w))

theorem adjB_symm : ∀ v w : Fin 20, adjB v.val w.val = true → adjB w.val v.val = true := by
  decide +kernel

theorem adjB_irrefl : ∀ v : Fin 20, ¬ adjB v.val v.val = true := by
  decide +kernel

/-- The graph of the dodecahedron. -/
def graph : SimpleGraph (Fin 20) where
  Adj v w := adjB v.val w.val = true
  symm := ⟨fun v w h => adjB_symm v w h⟩
  loopless := ⟨fun v h => adjB_irrefl v h⟩

instance : DecidableRel graph.Adj :=
  fun v w => inferInstanceAs (Decidable (adjB v.val w.val = true))

/-- Every vertex has three neighbours. -/
theorem graph_regular : ∀ v : Fin 20, graph.degree v = 3 := by
  decide +kernel

/-- There are 30 edges. -/
theorem graph_card_edges : graph.edgeFinset.card = 30 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  simp only [graph_regular, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- The 12 pentagons, each as the list of its vertices in cyclic order. -/
def faces : List (List (Fin 20)) :=
  [[0, 1, 2, 3, 19], [0, 1, 8, 9, 10], [0, 10, 11, 18, 19], [1, 2, 6, 7, 8], [2, 3, 4, 5, 6],
   [3, 4, 17, 18, 19], [4, 5, 15, 16, 17], [5, 6, 7, 14, 15], [7, 8, 9, 13, 14],
   [9, 10, 11, 12, 13], [11, 12, 16, 17, 18], [12, 13, 14, 15, 16]]

/-- `v` and `w` are consecutive in the cyclic list `P`. -/
def cycAdj (P : List (Fin 20)) (v w : Fin 20) : Bool :=
  (P.zip (P.rotate 1)).any (fun e => (e.1 == v && e.2 == w) || (e.1 == w && e.2 == v))

theorem faces_length : faces.length = 12 := by decide

/-- Each face has five different vertices, and two of its vertices are adjacent in the graph
if and only if they are consecutive on the face: the face induces a circuit of length 5. -/
theorem faces_spec : ∀ P ∈ faces, P.length = 5 ∧ P.Nodup ∧
    ∀ v w : Fin 20, cycAdj P v w = true ↔ (v ∈ P ∧ w ∈ P ∧ graph.Adj v w) := by
  decide +kernel

/-- Each vertex of a face has exactly two neighbours on the face. -/
theorem faces_two : ∀ P ∈ faces, ∀ v ∈ P,
    (Finset.univ.filter (fun w => cycAdj P v w = true)).card = 2 := by
  decide +kernel

/-- Three faces at every vertex. -/
theorem faces_at_vertex : ∀ v : Fin 20, (faces.filter (fun P => decide (v ∈ P))).length = 3 := by
  decide +kernel

/-- Two faces at every edge. -/
theorem faces_at_edge : ∀ v w : Fin 20, graph.Adj v w →
    (faces.filter (fun P => cycAdj P v w)).length = 2 := by
  decide +kernel

/-! ## Sets of at most eight vertices with all degrees at least 2 -/

/-- All degrees of the subgraph induced by `S` are at least 2. -/
def MinDeg2 (S : Finset (Fin 20)) : Prop :=
  ∀ v ∈ S, 2 ≤ (S.filter (fun w => graph.Adj v w)).card

instance : DecidablePred MinDeg2 := fun S => by unfold MinDeg2; infer_instance

/-- `S` is the vertex set of a pentagon. -/
def IsPentagon (S : Finset (Fin 20)) : Prop := ∃ P ∈ faces, S = P.toFinset

/-- `S` is the vertex set of two pentagons with a common edge. -/
def IsPentagonPair (S : Finset (Fin 20)) : Prop :=
  ∃ P ∈ faces, ∃ Q ∈ faces, (P.toFinset ∩ Q.toFinset).card = 2 ∧ S = P.toFinset ∪ Q.toFinset

instance : DecidablePred IsPentagon := fun S => by unfold IsPentagon; infer_instance

instance : DecidablePred IsPentagonPair := fun S => by unfold IsPentagonPair; infer_instance

def atl2 (a b c : Bool) : Bool := (a && (b || c)) || (b && c)

/-- The condition of `MinDeg2` at the vertex of the row `r`, for the set with mask `m`. -/
def rowOK (m : Nat) (r : Nat × Nat × Nat × Nat) : Bool :=
  !m.testBit r.1 || atl2 (m.testBit r.2.1) (m.testBit r.2.2.1) (m.testBit r.2.2.2)

def good (m : Nat) : Bool := table.all (rowOK m)

/-- The masks of the 42 sets. -/
def masks : List Nat :=
  [124, 454, 510, 1795, 1991, 15872, 16131, 25472, 25542, 26499, 32640, 49376, 49404, 49638,
   58336, 126976, 127200, 127872, 130560, 229424, 229500, 246000, 258096, 464896, 474624, 497712,
   522240, 524303, 524415, 524751, 526095, 789505, 789519, 790275, 802305, 917528, 917535,
   917628, 920601, 989208, 990209, 1015864]

/-- The 20 vertices. -/
def idx : List (Fin 20) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

theorem idx_nodup : idx.Nodup := by decide +kernel

/-- The number of elements of the set with mask `m`. -/
def pop (m : Nat) : Nat := (idx.filter (fun v => m.testBit v.val)).length

theorem pop_le_card (m : Nat) : pop m ≤ (decode m).card := by
  have hnd : (idx.filter (fun v => m.testBit v.val)).Nodup := idx_nodup.filter _
  have hsub : (idx.filter (fun v => m.testBit v.val)).toFinset ⊆ decode m := by
    intro v hv
    rw [List.mem_toFinset, List.mem_filter] at hv
    unfold decode
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hv.2⟩
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at h
  exact h

/-- A mask is fine if its set violates `MinDeg2`, is empty, is one of the 42, or has at least
nine elements. -/
def chk (m : Nat) : Bool :=
  !good m || (m == 0 || (masks.contains m || Nat.ble 9 (pop m)))

theorem chk_00 : allRange 14 (0 * 16384) chk = true := by decide +kernel
theorem chk_01 : allRange 14 (1 * 16384) chk = true := by decide +kernel
theorem chk_02 : allRange 14 (2 * 16384) chk = true := by decide +kernel
theorem chk_03 : allRange 14 (3 * 16384) chk = true := by decide +kernel
theorem chk_04 : allRange 14 (4 * 16384) chk = true := by decide +kernel
theorem chk_05 : allRange 14 (5 * 16384) chk = true := by decide +kernel
theorem chk_06 : allRange 14 (6 * 16384) chk = true := by decide +kernel
theorem chk_07 : allRange 14 (7 * 16384) chk = true := by decide +kernel
theorem chk_08 : allRange 14 (8 * 16384) chk = true := by decide +kernel
theorem chk_09 : allRange 14 (9 * 16384) chk = true := by decide +kernel
theorem chk_10 : allRange 14 (10 * 16384) chk = true := by decide +kernel
theorem chk_11 : allRange 14 (11 * 16384) chk = true := by decide +kernel
theorem chk_12 : allRange 14 (12 * 16384) chk = true := by decide +kernel
theorem chk_13 : allRange 14 (13 * 16384) chk = true := by decide +kernel
theorem chk_14 : allRange 14 (14 * 16384) chk = true := by decide +kernel
theorem chk_15 : allRange 14 (15 * 16384) chk = true := by decide +kernel
theorem chk_16 : allRange 14 (16 * 16384) chk = true := by decide +kernel
theorem chk_17 : allRange 14 (17 * 16384) chk = true := by decide +kernel
theorem chk_18 : allRange 14 (18 * 16384) chk = true := by decide +kernel
theorem chk_19 : allRange 14 (19 * 16384) chk = true := by decide +kernel
theorem chk_20 : allRange 14 (20 * 16384) chk = true := by decide +kernel
theorem chk_21 : allRange 14 (21 * 16384) chk = true := by decide +kernel
theorem chk_22 : allRange 14 (22 * 16384) chk = true := by decide +kernel
theorem chk_23 : allRange 14 (23 * 16384) chk = true := by decide +kernel
theorem chk_24 : allRange 14 (24 * 16384) chk = true := by decide +kernel
theorem chk_25 : allRange 14 (25 * 16384) chk = true := by decide +kernel
theorem chk_26 : allRange 14 (26 * 16384) chk = true := by decide +kernel
theorem chk_27 : allRange 14 (27 * 16384) chk = true := by decide +kernel
theorem chk_28 : allRange 14 (28 * 16384) chk = true := by decide +kernel
theorem chk_29 : allRange 14 (29 * 16384) chk = true := by decide +kernel
theorem chk_30 : allRange 14 (30 * 16384) chk = true := by decide +kernel
theorem chk_31 : allRange 14 (31 * 16384) chk = true := by decide +kernel
theorem chk_32 : allRange 14 (32 * 16384) chk = true := by decide +kernel
theorem chk_33 : allRange 14 (33 * 16384) chk = true := by decide +kernel
theorem chk_34 : allRange 14 (34 * 16384) chk = true := by decide +kernel
theorem chk_35 : allRange 14 (35 * 16384) chk = true := by decide +kernel
theorem chk_36 : allRange 14 (36 * 16384) chk = true := by decide +kernel
theorem chk_37 : allRange 14 (37 * 16384) chk = true := by decide +kernel
theorem chk_38 : allRange 14 (38 * 16384) chk = true := by decide +kernel
theorem chk_39 : allRange 14 (39 * 16384) chk = true := by decide +kernel
theorem chk_40 : allRange 14 (40 * 16384) chk = true := by decide +kernel
theorem chk_41 : allRange 14 (41 * 16384) chk = true := by decide +kernel
theorem chk_42 : allRange 14 (42 * 16384) chk = true := by decide +kernel
theorem chk_43 : allRange 14 (43 * 16384) chk = true := by decide +kernel
theorem chk_44 : allRange 14 (44 * 16384) chk = true := by decide +kernel
theorem chk_45 : allRange 14 (45 * 16384) chk = true := by decide +kernel
theorem chk_46 : allRange 14 (46 * 16384) chk = true := by decide +kernel
theorem chk_47 : allRange 14 (47 * 16384) chk = true := by decide +kernel
theorem chk_48 : allRange 14 (48 * 16384) chk = true := by decide +kernel
theorem chk_49 : allRange 14 (49 * 16384) chk = true := by decide +kernel
theorem chk_50 : allRange 14 (50 * 16384) chk = true := by decide +kernel
theorem chk_51 : allRange 14 (51 * 16384) chk = true := by decide +kernel
theorem chk_52 : allRange 14 (52 * 16384) chk = true := by decide +kernel
theorem chk_53 : allRange 14 (53 * 16384) chk = true := by decide +kernel
theorem chk_54 : allRange 14 (54 * 16384) chk = true := by decide +kernel
theorem chk_55 : allRange 14 (55 * 16384) chk = true := by decide +kernel
theorem chk_56 : allRange 14 (56 * 16384) chk = true := by decide +kernel
theorem chk_57 : allRange 14 (57 * 16384) chk = true := by decide +kernel
theorem chk_58 : allRange 14 (58 * 16384) chk = true := by decide +kernel
theorem chk_59 : allRange 14 (59 * 16384) chk = true := by decide +kernel
theorem chk_60 : allRange 14 (60 * 16384) chk = true := by decide +kernel
theorem chk_61 : allRange 14 (61 * 16384) chk = true := by decide +kernel
theorem chk_62 : allRange 14 (62 * 16384) chk = true := by decide +kernel
theorem chk_63 : allRange 14 (63 * 16384) chk = true := by decide +kernel

theorem chk_all (m : Nat) (h : m < 2 ^ 20) : chk m = true := by
  have h64 : m / 16384 < 64 := by omega
  have hlo : m / 16384 * 16384 ≤ m := Nat.div_mul_le_self m 16384
  have hhi : m < m / 16384 * 16384 + 16384 := by omega
  generalize m / 16384 = j at h64 hlo hhi
  interval_cases j
  · exact allRange_spec 14 _ chk chk_00 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_01 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_02 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_03 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_04 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_05 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_06 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_07 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_08 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_09 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_10 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_11 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_12 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_13 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_14 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_15 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_16 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_17 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_18 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_19 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_20 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_21 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_22 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_23 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_24 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_25 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_26 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_27 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_28 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_29 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_30 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_31 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_32 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_33 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_34 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_35 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_36 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_37 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_38 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_39 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_40 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_41 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_42 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_43 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_44 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_45 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_46 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_47 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_48 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_49 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_50 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_51 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_52 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_53 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_54 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_55 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_56 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_57 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_58 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_59 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_60 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_61 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_62 m (by omega) (by omega)
  · exact allRange_spec 14 _ chk chk_63 m (by omega) (by omega)

theorem row_lt : ∀ r ∈ table, r.1 < 20 ∧ r.2.1 < 20 ∧ r.2.2.1 < 20 ∧ r.2.2.2 < 20 := by
  decide +kernel

theorem row_complete : ∀ r ∈ table, ∀ w : Fin 20, adjB r.1 w.val = true →
    w.val = r.2.1 ∨ w.val = r.2.2.1 ∨ w.val = r.2.2.2 := by
  decide +kernel

theorem atl2_of_card {S : Finset (Fin 20)} {v a b c : Fin 20}
    (hrow : ∀ w, graph.Adj v w → w = a ∨ w = b ∨ w = c)
    (h : 2 ≤ (S.filter (fun w => graph.Adj v w)).card) :
    atl2 (decide (a ∈ S)) (decide (b ∈ S)) (decide (c ∈ S)) = true := by
  by_contra hcon
  have hle : (S.filter (fun w => graph.Adj v w)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rcases hrow x hx.2 with h1 | h1 | h1 <;> rcases hrow y hy.2 with h2 | h2 | h2 <;>
      first
        | exact h1.trans h2.symm
        | (exfalso; apply hcon; have e1 := hx.1; have e2 := hy.1; rw [h1] at e1; rw [h2] at e2;
           simp [atl2, e1, e2])
  omega

theorem good_mask (S : Finset (Fin 20)) (hdeg : MinDeg2 S) : good (mask S) = true := by
  rw [good, List.all_eq_true]
  intro r hr
  obtain ⟨h1, h2, h3, h4⟩ := row_lt r hr
  have hc := row_complete r hr
  have e1 : (mask S).testBit r.1 = decide ((⟨r.1, h1⟩ : Fin 20) ∈ S) := testBit_mask S ⟨r.1, h1⟩
  have e2 : (mask S).testBit r.2.1 = decide ((⟨r.2.1, h2⟩ : Fin 20) ∈ S) :=
    testBit_mask S ⟨r.2.1, h2⟩
  have e3 : (mask S).testBit r.2.2.1 = decide ((⟨r.2.2.1, h3⟩ : Fin 20) ∈ S) :=
    testBit_mask S ⟨r.2.2.1, h3⟩
  have e4 : (mask S).testBit r.2.2.2 = decide ((⟨r.2.2.2, h4⟩ : Fin 20) ∈ S) :=
    testBit_mask S ⟨r.2.2.2, h4⟩
  unfold rowOK
  rw [e1, e2, e3, e4]
  by_cases hv : (⟨r.1, h1⟩ : Fin 20) ∈ S
  · have hrow : ∀ w : Fin 20, graph.Adj ⟨r.1, h1⟩ w →
        w = ⟨r.2.1, h2⟩ ∨ w = ⟨r.2.2.1, h3⟩ ∨ w = ⟨r.2.2.2, h4⟩ := by
      intro w hw
      rcases hc w hw with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have h := atl2_of_card hrow (hdeg _ hv)
    rw [h]
    simp
  · simp [hv]

/-- The result of the check of all masks, for vertex sets. -/
theorem small_sets_aux (S : Finset (Fin 20)) (hne : S.Nonempty) (hcard : S.card ≤ 8)
    (hdeg : MinDeg2 S) : ∃ c ∈ masks, S = decode c := by
  have hchk := chk_all _ (mask_lt S)
  unfold chk at hchk
  rw [good_mask S hdeg] at hchk
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hchk
  have hdec := decode_mask S
  rcases hchk with h0 | hm | hbig
  · exfalso
    have h0' : mask S = 0 := by simpa using h0
    rw [h0', decode_zero] at hdec
    rw [← hdec] at hne
    exact Finset.not_nonempty_empty hne
  · have hm' : mask S ∈ masks := List.contains_iff_mem.mp hm
    exact ⟨_, hm', hdec.symm⟩
  · exfalso
    have hbig' : 9 ≤ pop (mask S) := Nat.le_of_ble_eq_true hbig
    have hle := pop_le_card (mask S)
    rw [hdec] at hle
    omega

theorem masks_decode : ∀ c ∈ masks, IsPentagon (decode c) ∨ IsPentagonPair (decode c) := by
  decide +kernel

theorem pentagon_facts : ∀ P ∈ faces, P.toFinset.card = 5 ∧ MinDeg2 P.toFinset := by
  decide +kernel

theorem pair_facts : ∀ P ∈ faces, ∀ Q ∈ faces, (P.toFinset ∩ Q.toFinset).card = 2 →
    (P.toFinset ∪ Q.toFinset).card = 8 ∧ MinDeg2 (P.toFinset ∪ Q.toFinset) := by
  decide +kernel

/-- **Section 9, "Section 7".** A set of at most eight vertices of the graph of the dodecahedron
is nonempty and induces a subgraph with all degrees at least 2 if and only if it is the vertex set
of a pentagon or of two pentagons with a common edge. -/
theorem small_sets (S : Finset (Fin 20)) :
    (S.Nonempty ∧ S.card ≤ 8 ∧ MinDeg2 S) ↔ (IsPentagon S ∨ IsPentagonPair S) := by
  constructor
  · rintro ⟨hne, hcard, hdeg⟩
    obtain ⟨c, hc, rfl⟩ := small_sets_aux S hne hcard hdeg
    exact masks_decode c hc
  · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, Q, hQ, h2, rfl⟩)
    · obtain ⟨h5, hd⟩ := pentagon_facts P hP
      exact ⟨Finset.card_pos.mp (by omega), by omega, hd⟩
    · obtain ⟨h8, hd⟩ := pair_facts P hP Q hQ h2
      exact ⟨Finset.card_pos.mp (by omega), by omega, hd⟩

theorem IsPentagon.card {S : Finset (Fin 20)} (h : IsPentagon S) : S.card = 5 := by
  obtain ⟨P, hP, rfl⟩ := h
  exact (pentagon_facts P hP).1

theorem IsPentagonPair.card {S : Finset (Fin 20)} (h : IsPentagonPair S) : S.card = 8 := by
  obtain ⟨P, hP, Q, hQ, h2, rfl⟩ := h
  exact (pair_facts P hP Q hQ h2).1

/-- The vertex sets of the pentagons. -/
def pentagonSets : Finset (Finset (Fin 20)) := (faces.map List.toFinset).toFinset

/-- The vertex sets of the pairs of pentagons with a common edge. -/
def pairSets : Finset (Finset (Fin 20)) :=
  (((faces.flatMap (fun P => faces.map (fun Q => (P, Q)))).filter
    (fun PQ => decide ((PQ.1.toFinset ∩ PQ.2.toFinset).card = 2))).map
    (fun PQ => PQ.1.toFinset ∪ PQ.2.toFinset)).toFinset

theorem mem_pentagonSets (S : Finset (Fin 20)) : S ∈ pentagonSets ↔ IsPentagon S := by
  unfold pentagonSets IsPentagon
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, rfl⟩
  · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, rfl⟩

theorem mem_pairSets (S : Finset (Fin 20)) : S ∈ pairSets ↔ IsPentagonPair S := by
  unfold pairSets IsPentagonPair
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨P, Q⟩, hPQ, rfl⟩
    rw [List.mem_filter, List.mem_flatMap] at hPQ
    obtain ⟨⟨P', hP', hmem⟩, h2⟩ := hPQ
    rw [List.mem_map] at hmem
    obtain ⟨Q', hQ', heq⟩ := hmem
    have hPe : P' = P := congrArg Prod.fst heq
    have hQe : Q' = Q := congrArg Prod.snd heq
    subst hPe hQe
    exact ⟨P', hP', Q', hQ', of_decide_eq_true h2, rfl⟩
  · rintro ⟨P, hP, Q, hQ, h2, rfl⟩
    refine ⟨(P, Q), ?_, rfl⟩
    rw [List.mem_filter, List.mem_flatMap]
    exact ⟨⟨P, hP, List.mem_map.mpr ⟨Q, hQ, rfl⟩⟩, decide_eq_true h2⟩

/-- There are 12 vertex sets of pentagons. -/
theorem card_pentagonSets : pentagonSets.card = 12 := by decide +kernel

/-- There are 30 vertex sets of pairs of pentagons with a common edge. -/
theorem card_pairSets : pairSets.card = 30 := by decide +kernel

/-! ## Circuits -/

/-- **Proof of Corollary 7.2.** The circuits in the graph of the dodecahedron have length at
least 5, and a circuit of length 5 runs through the vertices of a pentagon. -/
theorem cycle_length (u : Fin 20) (c : graph.Walk u u) (hc : c.IsCycle) :
    5 ≤ c.length ∧ (c.length = 5 → IsPentagon c.support.toFinset) := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hu : u ∈ c.support.tail := c.end_mem_tail_support hc.not_nil
  have hset : c.support.toFinset = c.support.tail.toFinset := by
    ext w
    rw [List.mem_toFinset, List.mem_toFinset]
    constructor
    · intro hw
      rcases (c.mem_support_iff).mp hw with h | h
      · rw [h]
        exact hu
      · exact h
    · exact List.mem_of_mem_tail
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]
    omega
  have hcard : c.support.toFinset.card = c.length := by
    rw [hset, List.toFinset_card_of_nodup hnd, hlen]
  have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  have hdeg : MinDeg2 c.support.toFinset := by
    intro v hv
    have hv' : v ∈ c.support := List.mem_toFinset.mp hv
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hv'
    have hsub : c.toSubgraph.neighborSet v ⊆
        ((c.support.toFinset.filter (fun w => graph.Adj v w) : Finset (Fin 20)) : Set (Fin 20)) := by
      intro w hw
      have hadj : c.toSubgraph.Adj v w := hw
      rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
      exact ⟨(c.mem_verts_toSubgraph).mp hadj.snd_mem, hadj.adj_sub⟩
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, h2] at hle
    exact hle
  by_cases h8 : c.support.toFinset.card ≤ 8
  · rcases (small_sets _).mp ⟨hne, h8, hdeg⟩ with hp | hp
    · have := hp.card
      exact ⟨by omega, fun _ => hp⟩
    · have := hp.card
      exact ⟨by omega, fun h5 => by omega⟩
  · exact ⟨by omega, fun h5 => by omega⟩

/-! ## Corollary 7.2 and Remark 7.6 -/

section Heavy

variable (H : SimpleGraph (Fin 20)) [DecidableRel H.Adj]

/-- The vertices that lie on an edge of `H`. -/
def verts : Finset (Fin 20) := Finset.univ.filter (fun v => 0 < H.degree v)

theorem mem_verts_of_adj {v w : Fin 20} (h : H.Adj v w) : v ∈ verts H := by
  unfold verts
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, (H.degree_pos_iff_exists_adj v).mpr ⟨w, h⟩⟩

theorem verts_minDeg2 (hH : H ≤ graph) (hdeg : ∀ v, H.degree v ≠ 1) : MinDeg2 (verts H) := by
  intro v hv
  have hpos : 0 < H.degree v := (Finset.mem_filter.mp hv).2
  have h1 := hdeg v
  have hsub : H.neighborFinset v ⊆ (verts H).filter (fun w => graph.Adj v w) := by
    intro w hw
    have hadj : H.Adj v w := (H.mem_neighborFinset v w).mp hw
    rw [Finset.mem_filter]
    exact ⟨mem_verts_of_adj H hadj.symm, hH hadj⟩
  have hle := Finset.card_le_card hsub
  rw [H.card_neighborFinset_eq_degree] at hle
  omega

theorem card_verts_le (hdeg : ∀ v, H.degree v ≠ 1) : (verts H).card ≤ H.edgeFinset.card := by
  have h1 : (verts H).card • 2 ≤ ∑ v ∈ verts H, H.degree v := by
    apply Finset.card_nsmul_le_sum
    intro v hv
    have hpos : 0 < H.degree v := (Finset.mem_filter.mp hv).2
    have := hdeg v
    omega
  have h2 : ∑ v ∈ verts H, H.degree v ≤ ∑ v, H.degree v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 := H.sum_degrees_eq_twice_card_edges
  rw [smul_eq_mul] at h1
  omega

theorem eq_bot_of_verts_empty (h : verts H = ∅) : H = ⊥ := by
  ext v w
  constructor
  · intro hadj
    have := mem_verts_of_adj H hadj
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  · intro hbot
    exact absurd hbot (by simp)

/-- If the vertices on the edges of `H` are those of the pentagon `P`, then the edges of `H` are
the five edges of `P`. -/
theorem eq_pentagon (hH : H ≤ graph) (hdeg : ∀ v, H.degree v ≠ 1) (P : List (Fin 20))
    (hP : P ∈ faces) (hS : verts H = P.toFinset) : ∀ v w, H.Adj v w ↔ cycAdj P v w = true := by
  have hspec := (faces_spec P hP).2.2
  have hfwd : ∀ v w, H.Adj v w → cycAdj P v w = true := by
    intro v w hadj
    rw [hspec]
    have hv := mem_verts_of_adj H hadj
    have hw := mem_verts_of_adj H hadj.symm
    rw [hS, List.mem_toFinset] at hv hw
    exact ⟨hv, hw, hH hadj⟩
  intro v w
  refine ⟨hfwd v w, fun hcyc => ?_⟩
  have hvP : v ∈ P := ((hspec v w).mp hcyc).1
  have hv : v ∈ verts H := by rw [hS, List.mem_toFinset]; exact hvP
  have hpos : 0 < H.degree v := (Finset.mem_filter.mp hv).2
  have h1 := hdeg v
  have hsub : H.neighborFinset v ⊆ Finset.univ.filter (fun x => cycAdj P v x = true) := by
    intro x hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hfwd v x ((H.mem_neighborFinset v x).mp hx)⟩
  have h2 := faces_two P hP v hvP
  have heq : H.neighborFinset v = Finset.univ.filter (fun x => cycAdj P v x = true) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [h2, H.card_neighborFinset_eq_degree]
    omega
  have hw : w ∈ H.neighborFinset v := by
    rw [heq, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcyc⟩
  exact (H.mem_neighborFinset v w).mp hw

/-- **Corollary 7.2**, with the statement of Lemma 7.1 as the hypothesis `hdeg`.
Let `H` be a set of edges of the graph of the dodecahedron (the heavy edges of a tile) such that
no vertex lies on exactly one edge of `H`. Then `H` is empty or has at least five edges, and if it
has exactly five, they are the edges of one pentagon. -/
theorem heavy_edges (hH : H ≤ graph) (hdeg : ∀ v, H.degree v ≠ 1) :
    H = ⊥ ∨ (5 ≤ H.edgeFinset.card ∧
      (H.edgeFinset.card = 5 → ∃ P ∈ faces, ∀ v w, H.Adj v w ↔ cycAdj P v w = true)) := by
  by_cases hemp : verts H = ∅
  · exact Or.inl (eq_bot_of_verts_empty H hemp)
  · right
    have hne : (verts H).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hmd := verts_minDeg2 H hH hdeg
    have hle := card_verts_le H hdeg
    by_cases h8 : (verts H).card ≤ 8
    · rcases (small_sets _).mp ⟨hne, h8, hmd⟩ with hp | hp
      · have h5 := hp.card
        obtain ⟨P, hP, hS⟩ := hp
        exact ⟨by omega, fun _ => ⟨P, hP, eq_pentagon H hH hdeg P hP hS⟩⟩
      · have := hp.card
        exact ⟨by omega, fun h5 => by omega⟩
    · exact ⟨by omega, fun h5 => by omega⟩

/-- **Corollary 7.2** with the hypothesis in the words of Lemma 7.1: the number of edges of `H` at
each vertex is 0, 2 or 3. -/
theorem heavy_edges' (hH : H ≤ graph)
    (hdeg : ∀ v, H.degree v = 0 ∨ H.degree v = 2 ∨ H.degree v = 3) :
    H = ⊥ ∨ (5 ≤ H.edgeFinset.card ∧
      (H.edgeFinset.card = 5 → ∃ P ∈ faces, ∀ v w, H.Adj v w ↔ cycAdj P v w = true)) :=
  heavy_edges H hH (fun v => by rcases hdeg v with h | h | h <;> omega)

/-- **Remark 7.6.** A nonempty set `H` of edges of the graph of the dodecahedron in which no vertex
lies on exactly one edge, and which is not the set of edges of a pentagon, has at least eight
vertices. -/
theorem eight_vertices (hH : H ≤ graph) (hdeg : ∀ v, H.degree v ≠ 1) (hne : H ≠ ⊥)
    (hnp : ¬ ∃ P ∈ faces, ∀ v w, H.Adj v w ↔ cycAdj P v w = true) : 8 ≤ (verts H).card := by
  by_contra hlt
  have hemp : verts H ≠ ∅ := fun h => hne (eq_bot_of_verts_empty H h)
  have hnon : (verts H).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
  have hmd := verts_minDeg2 H hH hdeg
  rcases (small_sets _).mp ⟨hnon, by omega, hmd⟩ with hp | hp
  · obtain ⟨P, hP, hS⟩ := hp
    exact hnp ⟨P, hP, eq_pentagon H hH hdeg P hP hS⟩
  · have := hp.card
    omega

end Heavy

/-! ## The edges of a pentagon as an example -/

theorem cycAdj_comm (P : List (Fin 20)) (v w : Fin 20) : cycAdj P v w = cycAdj P w v := by
  unfold cycAdj
  congr 1
  funext e
  rw [Bool.or_comm]

/-- The graph whose edges are the five edges of the face `P`. -/
def faceGraph (P : List (Fin 20)) : SimpleGraph (Fin 20) where
  Adj v w := cycAdj P v w = true ∧ v ≠ w
  symm := ⟨fun v w h => ⟨(cycAdj_comm P w v).trans h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (P : List (Fin 20)) : DecidableRel (faceGraph P).Adj :=
  fun v w => inferInstanceAs (Decidable (cycAdj P v w = true ∧ v ≠ w))

theorem faceGraph_degrees : ∀ P ∈ faces, (∀ v : Fin 20, (faceGraph P).degree v ≠ 1) ∧
    ∑ v : Fin 20, (faceGraph P).degree v = 10 := by
  decide +kernel

/-- The hypotheses of `heavy_edges` hold for the five edges of a pentagon, which is the case of
equality there. -/
theorem pentagon_example : ∀ P ∈ faces, faceGraph P ≤ graph ∧
    (∀ v : Fin 20, (faceGraph P).degree v ≠ 1) ∧ (faceGraph P).edgeFinset.card = 5 := by
  intro P hP
  obtain ⟨h1, h10⟩ := faceGraph_degrees P hP
  refine ⟨fun v w h => (((faces_spec P hP).2.2 v w).mp h.1).2.2, h1, ?_⟩
  have h := (faceGraph P).sum_degrees_eq_twice_card_edges
  omega

end Dodecahedron

#print axioms Dodecahedron.graph_regular
#print axioms Dodecahedron.graph_card_edges
#print axioms Dodecahedron.faces_spec
#print axioms Dodecahedron.faces_at_vertex
#print axioms Dodecahedron.faces_at_edge
#print axioms Dodecahedron.small_sets
#print axioms Dodecahedron.card_pentagonSets
#print axioms Dodecahedron.card_pairSets
#print axioms Dodecahedron.mem_pentagonSets
#print axioms Dodecahedron.mem_pairSets
#print axioms Dodecahedron.cycle_length
#print axioms Dodecahedron.heavy_edges
#print axioms Dodecahedron.heavy_edges'
#print axioms Dodecahedron.eight_vertices
#print axioms Dodecahedron.pentagon_example
