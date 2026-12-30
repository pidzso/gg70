import Mathlib

/-!
# The graph of the icosahedron and the box case of Theorem 6.2

The graph of the icosahedron is given by an explicit list of its 30 edges on the vertices
`0, ..., 11`.

Main results (see `README.md` for the exact relation to the paper):

* `graph_regular`, `graph_card_edges`: five neighbours at each vertex, 30 edges.
* `common_neighbours`: two different vertices that are not adjacent have no common neighbour or
  exactly two, and in the second case these two are adjacent (proof of Theorem 6.2, "Box").
* `five_connected`: the graph stays connected if at most four vertices are removed
  (Section 2 after (F3); Step 1 of Theorem 6.2; Theorem 4.3(b)).
* `no_box`: the paragraph "Box" of the proof of Theorem 6.2 for an arbitrary graph with two
  properties of the graph of the 600-cell, and `no_box_F2`: the same with the two statements of
  (F2) as hypotheses.
-/

namespace Icosahedron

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
def decode (m : Nat) : Finset (Fin 12) := Finset.univ.filter (fun v => m.testBit v.val = true)

/-- The bits of the mask of a vertex set. -/
def maskFun (S : Finset (Fin 12)) (i : Nat) : Bool :=
  decide (∃ h : i < 12, (⟨i, h⟩ : Fin 12) ∈ S)

theorem maskFun_val (S : Finset (Fin 12)) (v : Fin 12) : maskFun S v.val = decide (v ∈ S) := by
  have key : (∃ h : v.val < 12, (⟨v.val, h⟩ : Fin 12) ∈ S) ↔ v ∈ S :=
    ⟨fun ⟨_, hm⟩ => hm, fun h => ⟨v.isLt, h⟩⟩
  unfold maskFun
  exact decide_eq_decide.mpr key

/-- The bit mask of a vertex set. -/
def mask (S : Finset (Fin 12)) : Nat := build 12 (maskFun S)

theorem mask_lt (S : Finset (Fin 12)) : mask S < 2 ^ 12 := build_lt 12 _

theorem testBit_mask (S : Finset (Fin 12)) (v : Fin 12) :
    (mask S).testBit v.val = decide (v ∈ S) := by
  unfold mask
  rw [testBit_build, maskFun_val]
  simp [v.isLt]

theorem decode_mask (S : Finset (Fin 12)) : decode (mask S) = S := by
  ext v
  simp [decode, testBit_mask]

theorem lt_of_testBit {m i : Nat} (hm : m < 2 ^ 12) (h : m.testBit i = true) : i < 12 := by
  by_contra hi
  have h2 : m < 2 ^ i := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow h2] at h
  exact Bool.false_ne_true h

/-! ## The graph -/

/-- The 30 edges. -/
def edges : List (Nat × Nat) :=
  [(0, 1), (0, 5), (0, 7), (0, 8), (0, 11), (1, 2), (1, 5), (1, 6), (1, 8), (2, 3), (2, 6),
   (2, 8), (2, 9), (3, 4), (3, 6), (3, 9), (3, 10), (4, 5), (4, 6), (4, 10), (4, 11), (5, 6),
   (5, 11), (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (9, 10), (10, 11)]

/-- Adjacency of the vertices with the numbers `v` and `w`. -/
def adjB (v w : Nat) : Bool :=
  edges.any (fun e => (e.1 == v && e.2 == w) || (e.1 == w && e.2 == v))

theorem adjB_comm (v w : Nat) : adjB v w = adjB w v := by
  unfold adjB
  congr 1
  funext e
  rw [Bool.or_comm]

theorem adjB_irrefl : ∀ v : Fin 12, ¬ adjB v.val v.val = true := by
  decide +kernel

/-- The graph of the icosahedron. -/
def graph : SimpleGraph (Fin 12) where
  Adj v w := adjB v.val w.val = true
  symm := ⟨fun v w h => (adjB_comm w.val v.val).trans h⟩
  loopless := ⟨fun v h => adjB_irrefl v h⟩

instance : DecidableRel graph.Adj :=
  fun v w => inferInstanceAs (Decidable (adjB v.val w.val = true))

/-- Every vertex has five neighbours. -/
theorem graph_regular : ∀ v : Fin 12, graph.degree v = 5 := by
  decide +kernel

/-- There are 30 edges. -/
theorem graph_card_edges : graph.edgeFinset.card = 30 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  simp only [graph_regular, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- The neighbours of a vertex induce a circuit of length 5: each of them is adjacent to exactly
two others. Twenty triangles. (Not used below; it identifies the graph.) -/
theorem link_degree : ∀ p v : Fin 12, graph.Adj p v →
    (Finset.univ.filter (fun w => graph.Adj p w ∧ graph.Adj v w)).card = 2 := by
  decide +kernel

/-- The common neighbours of `u` and `v`. -/
def common (u v : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter (fun w => graph.Adj u w ∧ graph.Adj v w)

/-- **Proof of Theorem 6.2, "Box".** Two vertices of the graph of the icosahedron that are not
adjacent have no common neighbour or exactly two, and in the second case these two are
adjacent. -/
theorem common_neighbours : ∀ u v : Fin 12, u ≠ v → ¬ graph.Adj u v →
    (common u v).card = 0 ∨
    ((common u v).card = 2 ∧ ∀ x ∈ common u v, ∀ y ∈ common u v, x ≠ y → graph.Adj x y) := by
  decide +kernel

/-- The same statement without cardinalities, in the form used in `no_box_F2`. -/
theorem common_adj (u v x y : Fin 12) (huv : u ≠ v) (hn : ¬ graph.Adj u v)
    (hux : graph.Adj u x) (hvx : graph.Adj v x) (huy : graph.Adj u y) (hvy : graph.Adj v y)
    (hxy : x ≠ y) : graph.Adj x y := by
  have hx : x ∈ common u v := by
    unfold common
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hux, hvx⟩
  have hy : y ∈ common u v := by
    unfold common
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, huy, hvy⟩
  rcases common_neighbours u v huv hn with h0 | ⟨_, h2⟩
  · rw [Finset.card_eq_zero] at h0
    rw [h0] at hx
    exact absurd hx (Finset.notMem_empty _)
  · exact h2 x hx y hy hxy

/-! ## 5-connectedness -/

/-- Rows `(v, a)`: `a` is the bit mask of the set of neighbours of `v`. -/
def nbTable : List (Nat × Nat) :=
  [(0, 2466), (1, 357), (2, 842), (3, 1620), (4, 3176), (5, 2131), (6, 62), (7, 3841), (8, 647),
   (9, 1420), (10, 2712), (11, 1201)]

theorem nb_sound : ∀ row ∈ nbTable, ∀ i : Fin 12, row.2.testBit i.val = true →
    adjB row.1 i.val = true := by
  decide +kernel

/-- One step of the search: to the set `r` add the neighbours of its elements that lie in `m`. -/
def expand (m r : Nat) : Nat :=
  nbTable.foldl (fun acc row => cond (r.testBit row.1) (acc ||| (row.2 &&& m)) acc) r

def iter : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | n + 1, m, r => iter n m (expand m r)

/-- The set with mask `m` is reached from one of its elements. -/
def connB (m : Nat) : Bool :=
  (List.range 12).any (fun s => m.testBit s && (iter 12 m (2 ^ s) == m))

/-- A mask is fine if its set has fewer than eight elements or is connected. -/
def chk (m : Nat) : Bool := Nat.blt (decode m).card 8 || connB m

theorem chk_all : allRange 12 0 chk = true := by decide +kernel

/-- A step inside the set with mask `m`. -/
def RS (m a b : Nat) : Prop := adjB a b = true ∧ m.testBit a = true ∧ m.testBit b = true

theorem RS.symm {m a b : Nat} (h : RS m a b) : RS m b a :=
  And.intro ((adjB_comm b a).trans h.1) (And.intro h.2.2 h.2.1)

theorem chain_symm {m a b : Nat} (h : Relation.ReflTransGen (RS m) a b) :
    Relation.ReflTransGen (RS m) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Every element of `r` lies in `m` and is joined to `s` inside `m`. -/
def Inv (m s r : Nat) : Prop :=
  ∀ i, r.testBit i = true → m.testBit i = true ∧ Relation.ReflTransGen (RS m) s i

theorem expand_inv {m s r : Nat} (hm : m < 2 ^ 12) (h : Inv m s r) : Inv m s (expand m r) := by
  have key : ∀ l : List (Nat × Nat), (∀ row ∈ l, row ∈ nbTable) → ∀ acc, Inv m s acc →
      Inv m s (l.foldl (fun acc row => cond (r.testBit row.1) (acc ||| (row.2 &&& m)) acc) acc) := by
    intro l
    induction l with
    | nil => intro _ acc hacc; exact hacc
    | cons row l ih =>
      intro hl acc hacc
      rw [List.foldl_cons]
      apply ih (fun x hx => hl x (List.mem_cons.mpr (Or.inr hx)))
      have hrow : row ∈ nbTable := hl row (List.mem_cons.mpr (Or.inl rfl))
      show Inv m s (cond (r.testBit row.1) (acc ||| (row.2 &&& m)) acc)
      cases hb : r.testBit row.1 with
      | false => exact hacc
      | true =>
        intro i hi0
        have hi : (acc ||| (row.2 &&& m)).testBit i = true := hi0
        rw [Nat.testBit_or, Nat.testBit_and] at hi
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hi
        rcases hi with hi | ⟨hA, hmi⟩
        · exact hacc i hi
        · have hv := h row.1 hb
          have hi12 : i < 12 := lt_of_testBit hm hmi
          have hadj : adjB row.1 i = true := nb_sound row hrow ⟨i, hi12⟩ hA
          have hstep : RS m row.1 i := And.intro hadj (And.intro hv.1 hmi)
          exact And.intro hmi (hv.2.tail hstep)
  exact key nbTable (fun _ h => h) r h

theorem iter_inv {m s : Nat} (hm : m < 2 ^ 12) : ∀ (n r : Nat), Inv m s r → Inv m s (iter n m r) := by
  intro n
  induction n with
  | zero => intro r h; exact h
  | succ n ih => intro r h; exact ih _ (expand_inv hm h)

/-- If the check succeeds for `m`, then any two elements of `m` are joined inside `m`. -/
theorem connB_sound {m : Nat} (hm : m < 2 ^ 12) (h : connB m = true) :
    ∃ s, m.testBit s = true ∧ ∀ i, m.testBit i = true → Relation.ReflTransGen (RS m) s i := by
  unfold connB at h
  rw [List.any_eq_true] at h
  obtain ⟨s, _, hs⟩ := h
  rw [Bool.and_eq_true] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have hs2' : iter 12 m (2 ^ s) = m := by simpa using hs2
  refine ⟨s, hs1, fun i hi => ?_⟩
  have h0 : Inv m s (2 ^ s) := by
    intro i hi
    rw [Nat.testBit_two_pow] at hi
    have e : s = i := of_decide_eq_true hi
    rw [← e]
    exact ⟨hs1, Relation.ReflTransGen.refl⟩
  have h1 := iter_inv hm 12 _ h0
  rw [hs2'] at h1
  exact (h1 i hi).2

/-- A chain inside the set `S` gives a walk in the induced graph. -/
theorem reachable_of_chain (S : Finset (Fin 12)) {a b : Nat}
    (h : Relation.ReflTransGen (RS (mask S)) a b) :
    ∀ (ha : a < 12) (haS : (⟨a, ha⟩ : Fin 12) ∈ S), ∃ (hb : b < 12) (hbS : (⟨b, hb⟩ : Fin 12) ∈ S),
      (graph.induce {v | v ∈ S}).Reachable ⟨⟨a, ha⟩, haS⟩ ⟨⟨b, hb⟩, hbS⟩ := by
  induction h with
  | refl => intro ha haS; exact ⟨ha, haS, SimpleGraph.Reachable.refl _⟩
  | @tail b' c' _ hbc ih =>
    intro ha haS
    obtain ⟨hb, hbS, hreach⟩ := ih ha haS
    have hc : c' < 12 := lt_of_testBit (mask_lt S) hbc.2.2
    have hcS : (⟨c', hc⟩ : Fin 12) ∈ S := by
      have h1 : (mask S).testBit c' = decide ((⟨c', hc⟩ : Fin 12) ∈ S) := testBit_mask S ⟨c', hc⟩
      exact of_decide_eq_true (h1.symm.trans hbc.2.2)
    have hadj : (graph.induce {v | v ∈ S}).Adj ⟨⟨b', hb⟩, hbS⟩ ⟨⟨c', hc⟩, hcS⟩ := hbc.1
    exact ⟨hc, hcS, hreach.trans hadj.reachable⟩

/-- **Section 2, after (F3).** The graph of the icosahedron stays connected if at most four
vertices are removed. Here `S` is the set of the remaining vertices. -/
theorem five_connected (S : Finset (Fin 12)) (hS : 8 ≤ S.card) :
    (graph.induce {v | v ∈ S}).Connected := by
  have hm := mask_lt S
  have hchk := allRange_spec 12 0 chk chk_all (mask S) (Nat.zero_le _) (by omega)
  unfold chk at hchk
  rw [decode_mask, Bool.or_eq_true] at hchk
  have hconn : connB (mask S) = true := by
    rcases hchk with h | h
    · exfalso
      have := Nat.le_of_ble_eq_true h
      omega
    · exact h
  obtain ⟨s, hs, hall⟩ := connB_sound hm hconn
  have hs12 : s < 12 := lt_of_testBit hm hs
  have hsS : (⟨s, hs12⟩ : Fin 12) ∈ S := by
    have h1 : (mask S).testBit s = decide ((⟨s, hs12⟩ : Fin 12) ∈ S) := testBit_mask S ⟨s, hs12⟩
    exact of_decide_eq_true (h1.symm.trans hs)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨⟨s, hs12⟩, hsS⟩, ?_⟩
  rintro ⟨w, hw⟩
  have hwS : w ∈ S := hw
  have hwbit : (mask S).testBit w.val = true := by
    rw [testBit_mask]
    exact decide_eq_true hwS
  obtain ⟨_, _, hreach⟩ := reachable_of_chain S (hall w.val hwbit) hs12 hsS
  exact hreach

/-- The same statement for the set `X` of removed vertices. -/
theorem five_connected' (X : Finset (Fin 12)) (hX : X.card ≤ 4) :
    (graph.induce {v | v ∉ X}).Connected := by
  have h := five_connected Xᶜ (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  have e : {v : Fin 12 | v ∉ X} = {v | v ∈ Xᶜ} := by
    ext v
    simp
  rw [e]
  exact h

/-- The bound is sharp: the five neighbours of the vertex 0 separate it from the rest. -/
theorem not_six_connected : ∃ X : Finset (Fin 12), X.card = 5 ∧
    ∃ u v : Fin 12, u ∉ X ∧ v ∉ X ∧ u ≠ v ∧ ∀ w : Fin 12, graph.Adj u w → w ∈ X :=
  ⟨{1, 5, 7, 8, 11}, by decide +kernel⟩

/-! ## The box case of Theorem 6.2 -/

section Box

variable {V : Type*} (G : SimpleGraph V)

/-- There are six cells `p, q, a, b, c, d` as in the paragraph "Box" of the proof of Theorem 6.2:
`p` and `q` (the cells of two opposite faces) are adjacent to each of `a, b, c, d` (the cells of
the other four faces), and `a b c d` is a circuit. Only `p ≠ q`, `a ≠ c`, `b ≠ d` are required;
the other twelve inequalities between the six cells follow from the adjacencies. -/
def HasBox : Prop :=
  ∃ p q a b c d : V, p ≠ q ∧ a ≠ c ∧ b ≠ d ∧
    G.Adj p a ∧ G.Adj p b ∧ G.Adj p c ∧ G.Adj p d ∧
    G.Adj q a ∧ G.Adj q b ∧ G.Adj q c ∧ G.Adj q d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- The common neighbours of `a` and `c` contain a circuit `w x y z` of length 4. -/
def HasSquare (a c : V) : Prop :=
  ∃ w x y z : V, (G.Adj a w ∧ G.Adj c w ∧ G.Adj a x ∧ G.Adj c x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj a z ∧ G.Adj c z) ∧
    w ≠ y ∧ x ≠ z ∧ G.Adj w x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w

/-- **Theorem 6.2, paragraph "Box".** Let `G` be a graph such that
(`hico`) among the neighbours of a vertex `p`, two different common neighbours `x, y` of two
different non-adjacent vertices `u, v` are adjacent, and
(`hfive`) the common neighbours of two adjacent vertices contain no circuit of length 4.
Then `G` has no six vertices as in `HasBox`. -/
theorem no_box
    (hico : ∀ p u v x y : V, G.Adj p u → G.Adj p v → G.Adj p x → G.Adj p y → u ≠ v → ¬ G.Adj u v →
      G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → x ≠ y → G.Adj x y)
    (hfive : ∀ a c : V, G.Adj a c → ¬ HasSquare G a c) : ¬ HasBox G := by
  rintro ⟨p, q, a, b, c, d, hpq, hac, hbd, hpa, hpb, hpc, hpd, hqa, hqb, hqc, hqd,
    hab, hbc, hcd, hda⟩
  by_cases h : G.Adj a c
  · exact hfive a c h ⟨p, b, q, d,
      ⟨hpa.symm, hpc.symm, hab, hbc.symm, hqa.symm, hqc.symm, hda.symm, hcd⟩,
      hpq, hbd, hpb, hqb.symm, hqd, hpd.symm⟩
  · have hbd' : G.Adj b d :=
      hico p a c b d hpa hpc hpb hpd hac h hab hbc.symm hda.symm hcd hbd
    exact hfive b d hbd' ⟨p, a, q, c,
      ⟨hpb.symm, hpd.symm, hab.symm, hda, hqb.symm, hqd.symm, hbc, hcd.symm⟩,
      hpq, hac, hpa, hqa.symm, hqc, hpc.symm⟩

theorem c5_no_square : ∀ w x y z : Fin 5, w ≠ y → x ≠ z →
    (SimpleGraph.cycleGraph 5).Adj w x → (SimpleGraph.cycleGraph 5).Adj x y →
    (SimpleGraph.cycleGraph 5).Adj y z → (SimpleGraph.cycleGraph 5).Adj z w → False := by
  decide +kernel

/-- **Theorem 6.2, paragraph "Box", with (F2) as hypothesis.** Let `G` be a graph in which the
neighbours of every vertex induce the graph of the icosahedron and the common neighbours of two
adjacent vertices induce a circuit of length 5. Then `G` has no six vertices as in `HasBox`. -/
theorem no_box_F2
    (hF2a : ∀ p : V, Nonempty (G.induce (G.neighborSet p) ≃g graph))
    (hF2b : ∀ a c : V, G.Adj a c →
      Nonempty (G.induce (G.neighborSet a ∩ G.neighborSet c) ≃g SimpleGraph.cycleGraph 5)) :
    ¬ HasBox G := by
  apply no_box G
  · intro p u v x y hpu hpv hpx hpy huv hnuv hux hvx huy hvy hxy
    obtain ⟨φ⟩ := hF2a p
    let u' : G.neighborSet p := ⟨u, hpu⟩
    let v' : G.neighborSet p := ⟨v, hpv⟩
    let x' : G.neighborSet p := ⟨x, hpx⟩
    let y' : G.neighborSet p := ⟨y, hpy⟩
    have key : graph.Adj (φ x') (φ y') :=
      common_adj (φ u') (φ v') (φ x') (φ y')
        (fun h => huv (congrArg Subtype.val (φ.injective h)))
        (fun h => hnuv (φ.map_adj_iff.mp h))
        (φ.map_adj_iff.mpr hux) (φ.map_adj_iff.mpr hvx)
        (φ.map_adj_iff.mpr huy) (φ.map_adj_iff.mpr hvy)
        (fun h => hxy (congrArg Subtype.val (φ.injective h)))
    exact φ.map_adj_iff.mp key
  · rintro a c hac ⟨w, x, y, z, ⟨haw, hcw, hax, hcx, hay, hcy, haz, hcz⟩, hwy, hxz,
      hwx, hxy, hyz, hzw⟩
    obtain ⟨ψ⟩ := hF2b a c hac
    let w' : (G.neighborSet a ∩ G.neighborSet c : Set V) := ⟨w, haw, hcw⟩
    let x' : (G.neighborSet a ∩ G.neighborSet c : Set V) := ⟨x, hax, hcx⟩
    let y' : (G.neighborSet a ∩ G.neighborSet c : Set V) := ⟨y, hay, hcy⟩
    let z' : (G.neighborSet a ∩ G.neighborSet c : Set V) := ⟨z, haz, hcz⟩
    exact c5_no_square (ψ w') (ψ x') (ψ y') (ψ z')
      (fun h => hwy (congrArg Subtype.val (ψ.injective h)))
      (fun h => hxz (congrArg Subtype.val (ψ.injective h)))
      (ψ.map_adj_iff.mpr hwx) (ψ.map_adj_iff.mpr hxy)
      (ψ.map_adj_iff.mpr hyz) (ψ.map_adj_iff.mpr hzw)

end Box

/-- The hypotheses `hico` and `hfive` of `no_box` can hold together: they hold in the graph of the
icosahedron itself (where the common neighbours of two adjacent vertices are two vertices). -/
theorem no_box_hypotheses_hold :
    (∀ p u v x y : Fin 12, graph.Adj p u → graph.Adj p v → graph.Adj p x → graph.Adj p y → u ≠ v →
      ¬ graph.Adj u v → graph.Adj u x → graph.Adj v x → graph.Adj u y → graph.Adj v y → x ≠ y →
      graph.Adj x y) ∧
    (∀ a c : Fin 12, graph.Adj a c → ¬ HasSquare graph a c) := by
  constructor
  · intro p u v x y _ _ _ _ huv hn hux hvx huy hvy hxy
    exact common_adj u v x y huv hn hux hvx huy hvy hxy
  · rintro a c hac ⟨w, x, y, z, ⟨haw, hcw, hax, hcx, hay, hcy, haz, hcz⟩, hwy, hxz,
      hwx, hxy, hyz, hzw⟩
    have h2 := link_degree a c hac
    have hsub : ({w, x, y} : Finset (Fin 12)) ⊆
        Finset.univ.filter (fun t => graph.Adj a t ∧ graph.Adj c t) := by
      intro t ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨haw, hcw⟩
      · exact ⟨hax, hcx⟩
      · exact ⟨hay, hcy⟩
    have hw' : w ∉ ({x, y} : Finset (Fin 12)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hwx.ne h
      · exact hwy h
    have hx' : x ∉ ({y} : Finset (Fin 12)) := by
      simp only [Finset.mem_singleton]
      exact hxy.ne
    have h3 : ({w, x, y} : Finset (Fin 12)).card = 3 := by
      rw [Finset.card_insert_of_notMem hw', Finset.card_insert_of_notMem hx',
        Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega

end Icosahedron

#print axioms Icosahedron.graph_regular
#print axioms Icosahedron.graph_card_edges
#print axioms Icosahedron.link_degree
#print axioms Icosahedron.common_neighbours
#print axioms Icosahedron.common_adj
#print axioms Icosahedron.five_connected
#print axioms Icosahedron.five_connected'
#print axioms Icosahedron.not_six_connected
#print axioms Icosahedron.no_box
#print axioms Icosahedron.no_box_F2
#print axioms Icosahedron.no_box_hypotheses_hold
