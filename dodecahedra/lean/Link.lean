import Mathlib

/-!
# Lemma 7.1 in combinatorial form

The link of a vertex of the tiling is a triangulated sphere. Here it is a finite set `Tri` of
triangles, each a set of three link vertices, with two properties of a triangulated closed
connected surface:

* (`hedge`) every edge of a triangle lies in exactly two triangles;
* (`hconn`) the triangles are connected through common edges.

The degree `deg x` of a link vertex is the number of triangles that contain it. (In the paper the
link vertex `x` is an edge of the tiling and `deg x` the number of tiles at this edge; an edge is
heavy if this number is at least 4.)

Main result `link_tetrahedron`: if two corners `a`, `b` of a triangle `abc` have degree 3, then
there are exactly four triangles, namely the four faces of a tetrahedron `abcd`, the corner `c`
has degree 3, and no link vertex has degree more than 3.
-/

namespace Link

open Finset

theorem ne_of_mem_of_notMem {V : Type*} {s t : Finset V} {x : V} (hx : x ∈ s) (hn : x ∉ t) :
    s ≠ t :=
  fun h => hn (h ▸ hx)

variable {V : Type*} [DecidableEq V]

theorem notMem3 {x p q r : V} (h1 : x ≠ p) (h2 : x ≠ q) (h3 : x ≠ r) :
    x ∉ ({p, q, r} : Finset V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h)
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem mem3_1 (p q r : V) : p ∈ ({p, q, r} : Finset V) := by simp
theorem mem3_2 (p q r : V) : q ∈ ({p, q, r} : Finset V) := by simp
theorem mem3_3 (p q r : V) : r ∈ ({p, q, r} : Finset V) := by simp

theorem eq_of_mem3 {x p q r : V} (h : x ∈ ({p, q, r} : Finset V)) : x = p ∨ x = q ∨ x = r := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

/-- A set of three elements that contains `a` and `b` is `{a, b, d}`. -/
theorem third {s : Finset V} {a b : V} (hs : s.card = 3) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : ∃ d, d ≠ a ∧ d ≠ b ∧ s = {a, b, d} := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h1 : ((s.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hs]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
  have hdm : d ∈ (s.erase a).erase b := by
    rw [hd]
    exact Finset.mem_singleton_self d
  rw [Finset.mem_erase, Finset.mem_erase] at hdm
  refine ⟨d, hdm.2.1, hdm.1, ?_⟩
  have e1 : insert b ((s.erase a).erase b) = s.erase a := Finset.insert_erase hb'
  have e2 : insert a (s.erase a) = s := Finset.insert_erase ha
  rw [hd] at e1
  rw [← e1] at e2
  exact e2.symm

section

variable (Tri : Finset (Finset V))

/-- The number of triangles that contain `x`. -/
def deg (x : V) : ℕ := (Tri.filter (fun s => x ∈ s)).card

variable {Tri}

/-- The second triangle at the edge `ab` of the triangle `abc`. -/
theorem other (hcard : ∀ t ∈ Tri, t.card = 3)
    (hedge : ∀ t ∈ Tri, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      (Tri.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2)
    {a b c : V} (hab : a ≠ b) (ht : ({a, b, c} : Finset V) ∈ Tri) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ({a, b, d} : Finset V) ∈ Tri := by
  have hF := hedge _ ht a (mem3_1 a b c) b (mem3_2 a b c) hab
  have h1 : 1 < (Tri.filter (fun s => a ∈ s ∧ b ∈ s)).card := by omega
  obtain ⟨s, hsF, hne⟩ := Finset.exists_mem_ne h1 ({a, b, c} : Finset V)
  obtain ⟨hsT, has, hbs⟩ := Finset.mem_filter.mp hsF
  obtain ⟨d, hda, hdb, hsd⟩ := third (hcard s hsT) has hbs hab
  refine ⟨d, hda, hdb, ?_, hsd ▸ hsT⟩
  intro hdc
  rw [hdc] at hsd
  exact hne hsd

/-- The triangles at a corner `a` of degree 3 of the triangle `abc`. -/
theorem star (hcard : ∀ t ∈ Tri, t.card = 3)
    (hedge : ∀ t ∈ Tri, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      (Tri.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ({a, b, c} : Finset V) ∈ Tri) (ha : deg Tri a = 3) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ({a, b, d} : Finset V) ∈ Tri ∧ ({a, c, d} : Finset V) ∈ Tri ∧
      ∀ s ∈ Tri, a ∈ s → s = {a, b, c} ∨ s = {a, b, d} ∨ s = {a, c, d} := by
  obtain ⟨d, hda, hdb, hdc, hd⟩ := other hcard hedge hab ht
  have ht' : ({a, c, b} : Finset V) ∈ Tri := by
    have e : ({a, c, b} : Finset V) = {a, b, c} := by
      rw [Finset.pair_comm c b]
    rw [e]
    exact ht
  obtain ⟨e, hea, hec, heb, he⟩ := other hcard hedge hac ht'
  have n12 : ({a, b, c} : Finset V) ≠ {a, b, d} :=
    ne_of_mem_of_notMem (mem3_3 a b c) (notMem3 hac.symm hbc.symm hdc.symm)
  have n13 : ({a, b, c} : Finset V) ≠ {a, c, e} :=
    ne_of_mem_of_notMem (mem3_2 a b c) (notMem3 hab.symm hbc heb.symm)
  have n23 : ({a, b, d} : Finset V) ≠ {a, c, e} :=
    ne_of_mem_of_notMem (mem3_2 a b d) (notMem3 hab.symm hbc heb.symm)
  have hsub : ({{a, b, c}, {a, b, d}, {a, c, e}} : Finset (Finset V)) ⊆
      Tri.filter (fun s => a ∈ s) := by
    intro s hs
    rcases eq_of_mem3 hs with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ht, mem3_1 _ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hd, mem3_1 _ _ _⟩
    · exact Finset.mem_filter.mpr ⟨he, mem3_1 _ _ _⟩
  have hc3 : ({{a, b, c}, {a, b, d}, {a, c, e}} : Finset (Finset V)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩
  have hA : ({{a, b, c}, {a, b, d}, {a, c, e}} : Finset (Finset V)) =
      Tri.filter (fun s => a ∈ s) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (ha.trans hc3.symm))
  have hall : ∀ s ∈ Tri, a ∈ s → s = {a, b, c} ∨ s = {a, b, d} ∨ s = {a, c, e} := by
    intro s hs has
    have : s ∈ Tri.filter (fun s => a ∈ s) := Finset.mem_filter.mpr ⟨hs, has⟩
    rw [← hA] at this
    exact eq_of_mem3 this
  -- the second triangle at the edge `ad` is `ace`, so `e = d`
  have hF := hedge _ hd a (mem3_1 a b d) d (mem3_3 a b d) hda.symm
  have h1 : 1 < (Tri.filter (fun s => a ∈ s ∧ d ∈ s)).card := by omega
  obtain ⟨s, hsF, hne⟩ := Finset.exists_mem_ne h1 ({a, b, d} : Finset V)
  obtain ⟨hsT, has, hds⟩ := Finset.mem_filter.mp hsF
  have hde : d = e := by
    rcases hall s hsT has with rfl | rfl | rfl
    · exact absurd hds (notMem3 hda hdb hdc)
    · exact absurd rfl hne
    · rcases eq_of_mem3 hds with h | h | h
      · exact absurd h hda
      · exact absurd h hdc
      · exact h
  subst hde
  exact ⟨d, hda, hdb, hdc, hd, he, hall⟩

/-- **Lemma 7.1.** Let `Tri` be a set of triangles in which every edge of a triangle lies in
exactly two triangles and which is connected through common edges. If the corners `a` and `b` of a
triangle `abc` have degree 3, then there are exactly four triangles, the faces of a tetrahedron
`abcd`; the corner `c` has degree 3, and no vertex has degree more than 3. -/
theorem link_tetrahedron (hcard : ∀ t ∈ Tri, t.card = 3)
    (hedge : ∀ t ∈ Tri, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      (Tri.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2)
    (hconn : ∀ A : Finset (Finset V), A ⊆ Tri → A.Nonempty →
      (∀ s ∈ A, ∀ t ∈ Tri, (s ∩ t).card = 2 → t ∈ A) → A = Tri)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ({a, b, c} : Finset V) ∈ Tri) (ha : deg Tri a = 3) (hb : deg Tri b = 3) :
    (∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      Tri = {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}}) ∧
    Tri.card = 4 ∧ deg Tri c = 3 ∧ ∀ x, deg Tri x ≤ 3 := by
  obtain ⟨d, hda, hdb, hdc, habd, hacd, hstarA⟩ := star hcard hedge hab hac hbc ht ha
  have e1 : ({b, a, c} : Finset V) = {a, b, c} := Finset.insert_comm b a {c}
  have ht' : ({b, a, c} : Finset V) ∈ Tri := by rw [e1]; exact ht
  obtain ⟨d', hd'b, hd'a, hd'c, hbad', hbcd', hstarB⟩ :=
    star hcard hedge hab.symm hbc hac ht' hb
  have hdd : d' = d := by
    rcases hstarA _ hbad' (mem3_2 b a d') with h | h | h
    · have hm : d' ∈ ({a, b, c} : Finset V) := by rw [← h]; exact mem3_3 b a d'
      rcases eq_of_mem3 hm with h | h | h
      · exact absurd h hd'a
      · exact absurd h hd'b
      · exact absurd h hd'c
    · have hm : d' ∈ ({a, b, d} : Finset V) := by rw [← h]; exact mem3_3 b a d'
      rcases eq_of_mem3 hm with h | h | h
      · exact absurd h hd'a
      · exact absurd h hd'b
      · exact h
    · have hm : b ∈ ({a, c, d} : Finset V) := by rw [← h]; exact mem3_1 b a d'
      exact absurd hm (notMem3 hab.symm hbc hdb.symm)
  subst hdd
  have e2 : ({b, a, d'} : Finset V) = {a, b, d'} := Finset.insert_comm b a {d'}
  -- the four triangles
  have n12 : ({a, b, c} : Finset V) ≠ {a, b, d'} :=
    ne_of_mem_of_notMem (mem3_3 a b c) (notMem3 hac.symm hbc.symm hdc.symm)
  have n13 : ({a, b, c} : Finset V) ≠ {a, c, d'} :=
    ne_of_mem_of_notMem (mem3_2 a b c) (notMem3 hab.symm hbc hdb.symm)
  have n14 : ({a, b, c} : Finset V) ≠ {b, c, d'} :=
    ne_of_mem_of_notMem (mem3_1 a b c) (notMem3 hab hac hda.symm)
  have n23 : ({a, b, d'} : Finset V) ≠ {a, c, d'} :=
    ne_of_mem_of_notMem (mem3_2 a b d') (notMem3 hab.symm hbc hdb.symm)
  have n24 : ({a, b, d'} : Finset V) ≠ {b, c, d'} :=
    ne_of_mem_of_notMem (mem3_1 a b d') (notMem3 hab hac hda.symm)
  have n34 : ({a, c, d'} : Finset V) ≠ {b, c, d'} :=
    ne_of_mem_of_notMem (mem3_1 a c d') (notMem3 hab hac hda.symm)
  have hmemA : ∀ t : Finset V,
      t ∈ ({{a, b, c}, {a, b, d'}, {a, c, d'}, {b, c, d'}} : Finset (Finset V)) ↔
      (t = {a, b, c} ∨ t = {a, b, d'} ∨ t = {a, c, d'} ∨ t = {b, c, d'}) := by
    intro t
    simp only [Finset.mem_insert, Finset.mem_singleton]
  -- every triangle that contains `a`, or `b`, or `c` and `d`, is one of the four
  have La : ∀ t ∈ Tri, a ∈ t →
      (t = {a, b, c} ∨ t = {a, b, d'} ∨ t = {a, c, d'} ∨ t = {b, c, d'}) := by
    intro t htT hat
    rcases hstarA t htT hat with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have Lb : ∀ t ∈ Tri, b ∈ t →
      (t = {a, b, c} ∨ t = {a, b, d'} ∨ t = {a, c, d'} ∨ t = {b, c, d'}) := by
    intro t htT hbt
    rcases hstarB t htT hbt with h | h | h
    · exact Or.inl (h.trans e1)
    · exact Or.inr (Or.inl (h.trans e2))
    · exact Or.inr (Or.inr (Or.inr h))
  have Lcd : ∀ t ∈ Tri, c ∈ t → d' ∈ t →
      (t = {a, b, c} ∨ t = {a, b, d'} ∨ t = {a, c, d'} ∨ t = {b, c, d'}) := by
    intro t htT hct hdt
    have hF := hedge _ hacd c (mem3_2 a c d') d' (mem3_3 a c d') hdc.symm
    have hsub : ({{a, c, d'}, {b, c, d'}} : Finset (Finset V)) ⊆
        Tri.filter (fun s => c ∈ s ∧ d' ∈ s) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hacd, mem3_2 _ _ _, mem3_3 _ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hbcd', mem3_2 _ _ _, mem3_3 _ _ _⟩
    have hc2 : ({{a, c, d'}, {b, c, d'}} : Finset (Finset V)).card = 2 :=
      Finset.card_pair n34
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hF.trans hc2.symm))
    have : t ∈ Tri.filter (fun s => c ∈ s ∧ d' ∈ s) := Finset.mem_filter.mpr ⟨htT, hct, hdt⟩
    rw [← hEq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  -- every vertex of one of the four triangles is `a`, `b`, `c` or `d`
  have hU : ∀ s : Finset V, (s = {a, b, c} ∨ s = {a, b, d'} ∨ s = {a, c, d'} ∨ s = {b, c, d'}) →
      ∀ x ∈ s, x = a ∨ x = b ∨ x = c ∨ x = d' := by
    intro s hs x hx
    rcases hs with rfl | rfl | rfl | rfl <;> rcases eq_of_mem3 hx with h | h | h <;> simp [h]
  have hTri : ({{a, b, c}, {a, b, d'}, {a, c, d'}, {b, c, d'}} : Finset (Finset V)) = Tri := by
    apply hconn
    · intro s hs
      rcases (hmemA s).mp hs with rfl | rfl | rfl | rfl
      · exact ht
      · exact habd
      · exact hacd
      · exact hbcd'
    · exact ⟨{a, b, c}, (hmemA _).mpr (Or.inl rfl)⟩
    · intro s hs t htT h2
      rw [hmemA]
      obtain ⟨x, y, hxy, hst⟩ := Finset.card_eq_two.mp h2
      have hx : x ∈ s ∩ t := by rw [hst]; simp
      have hy : y ∈ s ∩ t := by rw [hst]; simp
      rw [Finset.mem_inter] at hx hy
      have hxU := hU s ((hmemA s).mp hs) x hx.1
      have hyU := hU s ((hmemA s).mp hs) y hy.1
      by_cases hat : a ∈ t
      · exact La t htT hat
      · by_cases hbt : b ∈ t
        · exact Lb t htT hbt
        · have hxa : x ≠ a := fun h => hat (by rw [← h]; exact hx.2)
          have hxb : x ≠ b := fun h => hbt (by rw [← h]; exact hx.2)
          have hya : y ≠ a := fun h => hat (by rw [← h]; exact hy.2)
          have hyb : y ≠ b := fun h => hbt (by rw [← h]; exact hy.2)
          have hct : c ∈ t := by
            rcases hxU with h | h | h | h
            · exact absurd h hxa
            · exact absurd h hxb
            · rw [← h]; exact hx.2
            · rcases hyU with h' | h' | h' | h'
              · exact absurd h' hya
              · exact absurd h' hyb
              · rw [← h']; exact hy.2
              · exact absurd (h.trans h'.symm) hxy
          have hdt : d' ∈ t := by
            rcases hxU with h | h | h | h
            · exact absurd h hxa
            · exact absurd h hxb
            · rcases hyU with h' | h' | h' | h'
              · exact absurd h' hya
              · exact absurd h' hyb
              · exact absurd (h.trans h'.symm) hxy
              · rw [← h']; exact hy.2
            · rw [← h]; exact hx.2
          exact Lcd t htT hct hdt
  have hcard4 : Tri.card = 4 := by
    have hnm : ({a, b, c} : Finset V) ∉
        ({{a, b, d'}, {a, c, d'}, {b, c, d'}} : Finset (Finset V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact n12 h
      · exact n13 h
      · exact n14 h
    have h3 : ({{a, b, d'}, {a, c, d'}, {b, c, d'}} : Finset (Finset V)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, n23, n24, n34, rfl⟩
    rw [← hTri, Finset.card_insert_of_notMem hnm, h3]
  have hc3 : deg Tri c = 3 := by
    have hfil : Tri.filter (fun s => c ∈ s) = {{a, b, c}, {a, c, d'}, {b, c, d'}} := by
      ext s
      rw [Finset.mem_filter]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hcs⟩
        rw [← hTri, hmemA] at hs
        rcases hs with h | h | h | h
        · exact Or.inl h
        · have hm : c ∈ ({a, b, d'} : Finset V) := by rw [← h]; exact hcs
          exact absurd hm (notMem3 hac.symm hbc.symm hdc.symm)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | rfl)
        · exact ⟨ht, mem3_3 _ _ _⟩
        · exact ⟨hacd, mem3_2 _ _ _⟩
        · exact ⟨hbcd', mem3_2 _ _ _⟩
    unfold deg
    rw [hfil]
    exact Finset.card_eq_three.mpr ⟨_, _, _, n13, n14, n34, rfl⟩
  refine ⟨⟨d', hda, hdb, hdc, hTri.symm⟩, hcard4, hc3, fun x => ?_⟩
  by_cases hxa : x = a
  · exact le_of_eq (by rw [hxa]; exact ha)
  · by_cases hxb : x = b
    · exact le_of_eq (by rw [hxb]; exact hb)
    · by_cases hxc : x = c
      · exact le_of_eq (by rw [hxc]; exact hc3)
      · have hlt : (Tri.filter (fun s => x ∈ s)).card < Tri.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨{a, b, c}, ht, fun h => notMem3 hxa hxb hxc (Finset.mem_filter.mp h).2⟩
        unfold deg
        omega

/-- **Lemma 7.1, first sentence**, in the form: if two of the three edges of the tile at the
vertex are not heavy (degree 3), then the third is not heavy. -/
theorem third_degree (hcard : ∀ t ∈ Tri, t.card = 3)
    (hedge : ∀ t ∈ Tri, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      (Tri.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2)
    (hconn : ∀ A : Finset (Finset V), A ⊆ Tri → A.Nonempty →
      (∀ s ∈ A, ∀ t ∈ Tri, (s ∩ t).card = 2 → t ∈ A) → A = Tri)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ({a, b, c} : Finset V) ∈ Tri) (ha : deg Tri a = 3) (hb : deg Tri b = 3) :
    deg Tri c = 3 :=
  (link_tetrahedron hcard hedge hconn hab hac hbc ht ha hb).2.2.1

/-- **Lemma 7.1, second sentence**: if none of the three edges of the tile at the vertex is heavy,
then four tiles meet at the vertex (`f(v) = 4`) and no edge at the vertex is heavy. -/
theorem four_tiles (hcard : ∀ t ∈ Tri, t.card = 3)
    (hedge : ∀ t ∈ Tri, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      (Tri.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2)
    (hconn : ∀ A : Finset (Finset V), A ⊆ Tri → A.Nonempty →
      (∀ s ∈ A, ∀ t ∈ Tri, (s ∩ t).card = 2 → t ∈ A) → A = Tri)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ({a, b, c} : Finset V) ∈ Tri) (ha : deg Tri a = 3) (hb : deg Tri b = 3) :
    Tri.card = 4 ∧ ∀ x, deg Tri x ≤ 3 :=
  ⟨(link_tetrahedron hcard hedge hconn hab hac hbc ht ha hb).2.1,
   (link_tetrahedron hcard hedge hconn hab hac hbc ht ha hb).2.2.2⟩

end

/-! ## The boundary of the tetrahedron as an example -/

/-- The four faces of a tetrahedron with the vertices `0, 1, 2, 3`. -/
def tetra : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3

theorem tetra_card : ∀ t ∈ tetra, t.card = 3 := by decide +kernel

theorem tetra_edge : ∀ t ∈ tetra, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
    (tetra.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2 := by
  decide +kernel

theorem tetra_share : ∀ s ∈ tetra, ∀ t ∈ tetra, s ≠ t → (s ∩ t).card = 2 := by decide +kernel

theorem tetra_conn (A : Finset (Finset (Fin 4))) (hA : A ⊆ tetra) (hne : A.Nonempty)
    (hcl : ∀ s ∈ A, ∀ t ∈ tetra, (s ∩ t).card = 2 → t ∈ A) : A = tetra := by
  obtain ⟨s, hs⟩ := hne
  apply Finset.Subset.antisymm hA
  intro t ht
  by_cases hst : s = t
  · rw [← hst]
    exact hs
  · exact hcl s hs t ht (tetra_share s (hA hs) t ht hst)

theorem tetra_deg : ∀ x : Fin 4, (tetra.filter (fun s => x ∈ s)).card = 3 := by decide +kernel

/-- The hypotheses of `link_tetrahedron` hold for the boundary of the tetrahedron, where all
degrees are 3. -/
theorem tetrahedron_example :
    (∀ t ∈ tetra, t.card = 3) ∧
    (∀ t ∈ tetra, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (tetra.filter (fun s => x ∈ s ∧ y ∈ s)).card = 2) ∧
    (∀ A : Finset (Finset (Fin 4)), A ⊆ tetra → A.Nonempty →
      (∀ s ∈ A, ∀ t ∈ tetra, (s ∩ t).card = 2 → t ∈ A) → A = tetra) ∧
    (∀ x : Fin 4, deg tetra x = 3) :=
  ⟨tetra_card, tetra_edge, tetra_conn, tetra_deg⟩

end Link

#print axioms Link.link_tetrahedron
#print axioms Link.third_degree
#print axioms Link.four_tiles
#print axioms Link.tetrahedron_example
