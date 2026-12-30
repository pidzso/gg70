import Mathlib

/-!
# The counting in Theorem 7.5, Remark 7.6 and Lemma 8.2

A periodic tiling is replaced by its finite quotient: finite types `T`, `V`, `E` of tiles,
vertices and edges modulo the lattice of translations, with the two incidence relations
"the vertex lies in the tile" and "the edge lies in the tile". The geometry enters only through
hypotheses that are numbers.

Main results (see `README.md` for the exact relation to the paper):

* `vertex_bound`: `V ≤ 5 N`, with equality only if every vertex lies in four tiles.
* `excess`: equation (3).
* `heavy_bound`: if every tile has at least five heavy edges, then `12 V ≤ 55 N`, with equality
  only if every tile has exactly five heavy edges and every heavy edge lies in four tiles.
* `vertex_bound_strict`, `heavy_bound_strict`: the strict inequalities of Theorem 7.5, with the
  geometric parts of the proof as named hypotheses.
* `sum_inv_le_25_6`, `sum_inv_le_13_3`: the two estimates of Remark 7.6.
* `euler_orbit`: the passage from Euler's formula to equation (5) in Lemma 8.2.
* `paper_arithmetic`: some numbers of Sections 3, 4 and 7.
-/

namespace Counting

open Finset

theorem double_count {α β : Type*} [Fintype α] [Fintype β] (r : α → β → Prop) [DecidableRel r] :
    ∑ a, (univ.filter (fun b => r a b)).card = ∑ b, (univ.filter (fun a => r a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem card_filter_and_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (q : Prop) [Decidable q] :
    (univ.filter (fun a => p a ∧ q)).card = if q then (univ.filter p).card else 0 := by
  by_cases hq : q
  · simp [hq]
  · simp [hq]

section Tiling

variable {T V E : Type*} [Fintype T] [Fintype V] [Fintype E]
variable (vin : V → T → Prop) (ein : E → T → Prop) [DecidableRel vin] [DecidableRel ein]

/-- `f(v)`: the number of tiles that contain the vertex `v`. -/
def tilesAt (v : V) : ℕ := (univ.filter (fun t => vin v t)).card

/-- `deg(e)`: the number of tiles that contain the edge `e`. -/
def deg (e : E) : ℕ := (univ.filter (fun t => ein e t)).card

/-- The number of heavy edges of the tile `t`: edges of `t` that lie in at least four tiles. -/
def heavy (t : T) : ℕ := (univ.filter (fun e => ein e t ∧ 4 ≤ deg ein e)).card

theorem sum_tilesAt (h20 : ∀ t, (univ.filter (fun v => vin v t)).card = 20) :
    ∑ v, tilesAt vin v = 20 * Fintype.card T := by
  unfold tilesAt
  rw [double_count]
  simp only [h20, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

theorem sum_deg (h30 : ∀ t, (univ.filter (fun e => ein e t)).card = 30) :
    ∑ e, deg ein e = 30 * Fintype.card T := by
  unfold deg
  rw [double_count]
  simp only [h30, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- **Theorem 7.5, first part, without the strictness.** If every tile has 20 vertices and every
vertex lies in at least four tiles, then `V ≤ 5 N`, and equality holds only if every vertex lies
in exactly four tiles. -/
theorem vertex_bound (h20 : ∀ t, (univ.filter (fun v => vin v t)).card = 20)
    (h4 : ∀ v, 4 ≤ tilesAt vin v) :
    Fintype.card V ≤ 5 * Fintype.card T ∧
    (Fintype.card V = 5 * Fintype.card T → ∀ v, tilesAt vin v = 4) := by
  have hsum := sum_tilesAt vin h20
  have hle : ∑ _v : V, 4 ≤ ∑ v, tilesAt vin v := Finset.sum_le_sum (fun v _ => h4 v)
  have hconst : ∑ _v : V, 4 = Fintype.card V * 4 := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine ⟨by omega, fun heq v => ?_⟩
  have e : ∑ _v : V, 4 = ∑ v, tilesAt vin v := by omega
  exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => h4 v)).mp e v (Finset.mem_univ v)).symm

/-- **Theorem 7.5, first part**, with Böröczky's lemma (no tiling in which every vertex lies in
four tiles) as the hypothesis `hBoroczky`. -/
theorem vertex_bound_strict (h20 : ∀ t, (univ.filter (fun v => vin v t)).card = 20)
    (h4 : ∀ v, 4 ≤ tilesAt vin v) (hBoroczky : ¬ ∀ v, tilesAt vin v = 4) :
    Fintype.card V < 5 * Fintype.card T := by
  obtain ⟨hle, heq⟩ := vertex_bound vin h20 h4
  rcases Nat.lt_or_ge (Fintype.card V) (5 * Fintype.card T) with h | h
  · exact h
  · exact absurd (heq (by omega)) hBoroczky

/-- **Equation (3).** If every tile has 30 edges, every edge lies in at least three tiles and
Euler's relation `V - E + 6 N - N = 0` holds, then `∑ (deg e - 3) = 15 N - 3 V`. -/
theorem excess (h30 : ∀ t, (univ.filter (fun e => ein e t)).card = 30)
    (h3 : ∀ e, 3 ≤ deg ein e)
    (hEuler : Fintype.card V + 6 * Fintype.card T = Fintype.card E + Fintype.card T) :
    ∑ e, (deg ein e - 3) + 3 * Fintype.card V = 15 * Fintype.card T := by
  have hdeg := sum_deg ein h30
  have h1 : ∑ e, (deg ein e - 3 + 3) = ∑ e, deg ein e :=
    Finset.sum_congr rfl (fun e _ => by have := h3 e; omega)
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  omega

/-- **Theorem 7.5, second part, without the strictness.** Suppose that every tile has 30 edges,
every edge lies in at least three tiles, Euler's relation `V - E + 6 N - N = 0` holds, and every
tile has at least five heavy edges. Then `12 V ≤ 55 N`, and equality holds only if every tile has
exactly five heavy edges and every heavy edge lies in exactly four tiles. -/
theorem heavy_bound (h30 : ∀ t, (univ.filter (fun e => ein e t)).card = 30)
    (h3 : ∀ e, 3 ≤ deg ein e)
    (hEuler : Fintype.card V + 6 * Fintype.card T = Fintype.card E + Fintype.card T)
    (h5 : ∀ t, 5 ≤ heavy ein t) :
    12 * Fintype.card V ≤ 55 * Fintype.card T ∧
    (12 * Fintype.card V = 55 * Fintype.card T →
      (∀ t, heavy ein t = 5) ∧ ∀ e, 4 ≤ deg ein e → deg ein e = 4) := by
  have hdeg := sum_deg ein h30
  have hw : ∑ t, heavy ein t = ∑ e, (if 4 ≤ deg ein e then deg ein e else 0) := by
    unfold heavy
    rw [← double_count (fun e t => ein e t ∧ 4 ≤ deg ein e)]
    apply Finset.sum_congr rfl
    intro e _
    exact card_filter_and_const (fun t => ein e t) (4 ≤ deg ein e)
  have hpt : ∀ e, (if 4 ≤ deg ein e then deg ein e else 0) + 12 ≤ 4 * deg ein e := by
    intro e
    have := h3 e
    split_ifs <;> omega
  have hsum1 : ∑ e, ((if 4 ≤ deg ein e then deg ein e else 0) + 12) ≤ ∑ e, 4 * deg ein e :=
    Finset.sum_le_sum (fun e _ => hpt e)
  have hl : ∑ e, ((if 4 ≤ deg ein e then deg ein e else 0) + 12) =
      ∑ e, (if 4 ≤ deg ein e then deg ein e else 0) + Fintype.card E * 12 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hr : ∑ e, 4 * deg ein e = 4 * (30 * Fintype.card T) := by
    rw [← Finset.mul_sum, hdeg]
  have hsum2 : Fintype.card T * 5 ≤ ∑ t, heavy ein t := by
    have h := Finset.card_nsmul_le_sum univ (heavy ein) 5 (fun t _ => h5 t)
    rw [Finset.card_univ, smul_eq_mul] at h
    exact h
  refine ⟨by omega, fun heq => ⟨fun t => ?_, fun e he => ?_⟩⟩
  · have e2 : ∑ _t : T, 5 = ∑ t, heavy ein t := by
      have hc : ∑ _t : T, 5 = Fintype.card T * 5 := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      omega
    exact ((Finset.sum_eq_sum_iff_of_le (fun t _ => h5 t)).mp e2 t (Finset.mem_univ t)).symm
  · have e1 : ∑ e, ((if 4 ≤ deg ein e then deg ein e else 0) + 12) = ∑ e, 4 * deg ein e := by
      omega
    have h := (Finset.sum_eq_sum_iff_of_le (fun e _ => hpt e)).mp e1 e (Finset.mem_univ e)
    have h' : (if 4 ≤ deg ein e then deg ein e else 0) = deg ein e := by simp [he]
    rw [h'] at h
    omega

/-- **Theorem 7.5, second part**, with the conclusion of Lemmas 7.3 and 7.4 (it is impossible that
every tile has exactly five heavy edges and all heavy edges lie in four tiles) as the hypothesis
`hLemmas`, and with Corollary 7.2 (a tile with a heavy edge has at least five) as `h5`. -/
theorem heavy_bound_strict (h30 : ∀ t, (univ.filter (fun e => ein e t)).card = 30)
    (h3 : ∀ e, 3 ≤ deg ein e)
    (hEuler : Fintype.card V + 6 * Fintype.card T = Fintype.card E + Fintype.card T)
    (h5 : ∀ t, 5 ≤ heavy ein t)
    (hLemmas : ¬ ((∀ t, heavy ein t = 5) ∧ ∀ e, 4 ≤ deg ein e → deg ein e = 4)) :
    12 * Fintype.card V < 55 * Fintype.card T := by
  obtain ⟨hle, heq⟩ := heavy_bound ein h30 h3 hEuler h5
  rcases Nat.lt_or_ge (12 * Fintype.card V) (55 * Fintype.card T) with h | h
  · exact h
  · exact absurd (heq (by omega)) hLemmas

end Tiling

/-! ## Remark 7.6 -/

/-- Let `s` be a set of 20 vertices with `g ≥ 4` on `s` and `g ≥ b` on the subset `A`. Then the sum
of `1/g` over `s` is at most `(20 - |A|)/4 + |A|/b`. -/
theorem sum_inv_le {ι : Type*} [DecidableEq ι] (s A : Finset ι) (g : ι → ℕ) (b : ℕ)
    (hs : s.card = 20) (hA : A ⊆ s) (h4 : ∀ i ∈ s, 4 ≤ g i) (hb : 0 < b)
    (hAb : ∀ i ∈ A, b ≤ g i) :
    ∑ i ∈ s, (1 : ℚ) / (g i) ≤ (20 - (A.card : ℚ)) / 4 + (A.card : ℚ) / b := by
  have hcard : ((s \ A).card : ℚ) = 20 - (A.card : ℚ) := by
    have h := Finset.card_sdiff_add_card_eq_card hA
    rw [hs] at h
    have h' : ((s \ A).card : ℚ) + (A.card : ℚ) = 20 := by exact_mod_cast h
    linarith
  have h1 : ∑ i ∈ s \ A, (1 : ℚ) / (g i) ≤ ∑ _i ∈ s \ A, (1 : ℚ) / 4 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi4 : (4 : ℚ) ≤ (g i : ℚ) := by exact_mod_cast h4 i (Finset.mem_sdiff.mp hi).1
    exact one_div_le_one_div_of_le (by norm_num) hi4
  have h2 : ∑ i ∈ A, (1 : ℚ) / (g i) ≤ ∑ _i ∈ A, (1 : ℚ) / b := by
    apply Finset.sum_le_sum
    intro i hi
    have hib : (b : ℚ) ≤ (g i : ℚ) := by exact_mod_cast hAb i hi
    have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    exact one_div_le_one_div_of_le hb' hib
  rw [← Finset.sum_sdiff hA]
  rw [Finset.sum_const, nsmul_eq_mul] at h1 h2
  rw [hcard] at h1
  have e1 : (20 - (A.card : ℚ)) * (1 / 4) = (20 - (A.card : ℚ)) / 4 := by ring
  have e2 : (A.card : ℚ) * (1 / (b : ℚ)) = (A.card : ℚ) / b := by ring
  linarith

/-- **Remark 7.6, first case.** If `f(v) ≥ 4` at the 20 vertices of a tile and `f(v) ≥ 12` at five
of them, then the sum of `1/f(v)` is at most `15/4 + 5/12 = 25/6`. -/
theorem sum_inv_le_25_6 {ι : Type*} [DecidableEq ι] (s A : Finset ι) (g : ι → ℕ)
    (hs : s.card = 20) (hA : A ⊆ s) (h4 : ∀ i ∈ s, 4 ≤ g i) (hA5 : 5 ≤ A.card)
    (hAb : ∀ i ∈ A, 12 ≤ g i) : ∑ i ∈ s, (1 : ℚ) / (g i) ≤ 25 / 6 := by
  have h := sum_inv_le s A g 12 hs hA h4 (by norm_num) hAb
  have h5 : (5 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hA5
  have e : (20 - (A.card : ℚ)) / 4 + (A.card : ℚ) / ((12 : ℕ) : ℚ) = 5 - (A.card : ℚ) / 6 := by
    push_cast
    ring
  have h' := le_of_le_of_eq h e
  linarith

/-- **Remark 7.6, second case.** If `f(v) ≥ 4` at the 20 vertices of a tile and `f(v) ≥ 6` at eight
of them, then the sum of `1/f(v)` is at most `12/4 + 8/6 = 13/3`. -/
theorem sum_inv_le_13_3 {ι : Type*} [DecidableEq ι] (s A : Finset ι) (g : ι → ℕ)
    (hs : s.card = 20) (hA : A ⊆ s) (h4 : ∀ i ∈ s, 4 ≤ g i) (hA8 : 8 ≤ A.card)
    (hAb : ∀ i ∈ A, 6 ≤ g i) : ∑ i ∈ s, (1 : ℚ) / (g i) ≤ 13 / 3 := by
  have h := sum_inv_le s A g 6 hs hA h4 (by norm_num) hAb
  have h8 : (8 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hA8
  have e : (20 - (A.card : ℚ)) / 4 + (A.card : ℚ) / ((6 : ℕ) : ℚ) = 5 - (A.card : ℚ) / 12 := by
    push_cast
    ring
  have h' := le_of_le_of_eq h e
  linarith

/-! ## Lemma 8.2 -/

/-- **Lemma 8.2, the last step.** Euler's formula for the link, summed over its `n |Y|` triangles
(`n` triangles for each `x ∈ Y`), reads `∑ n (1/(2 m(x)) - 1/4 + 1/(2 ν)) = 2`. It gives
equation (5): `∑ (1/ν + 1/m(x) - 1/2) = 4/n`. -/
theorem euler_orbit {X : Type*} (Y : Finset X) (m : X → ℚ) (ν n : ℚ) (hn : n ≠ 0)
    (h : ∑ x ∈ Y, n * (1 / (2 * m x) - 1 / 4 + 1 / (2 * ν)) = 2) :
    ∑ x ∈ Y, (1 / ν + 1 / m x - 1 / 2) = 4 / n := by
  have key : ∑ x ∈ Y, (1 / ν + 1 / m x - 1 / 2) =
      2 / n * ∑ x ∈ Y, n * (1 / (2 * m x) - 1 / 4 + 1 / (2 * ν)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have h2 : 2 / n * n = 2 := by field_simp
    rw [← mul_assoc, h2]
    simp only [one_div, mul_inv]
    ring
  rw [key, h]
  ring

/-! ## Numbers -/

/-- Numbers of the paper: Euler's formula after Theorem 4.3; the three kinds of edges; equation
(3) for these numbers, in the two forms `∑ deg = 30 N` and `∑ (deg - 3) = 15 N - 3 V`; the
heavy edges counted with their tiles in two ways (rows 0 to 3 of Table 1 have six tiles each, with
12, 9, 5, 5 heavy edges, Section 7; 45 edges lie in four tiles and one in six); the
dimension 57 in Section 4; the sizes of the 20 orbits in Lemma 4.1; the count `(116 + 4)/2 = 60`
in Proposition 3.1; the two sums of Remark 7.6. -/
theorem paper_arithmetic :
    ((559 : ℤ) - 1134 + 6 * 115 - 115 = 0) ∧ (1088 + 45 + 1 = 1134) ∧
    (3 * 1088 + 4 * 45 + 6 * 1 = 30 * 115) ∧ ((45 : ℤ) * 1 + 1 * 3 = 15 * 115 - 3 * 559) ∧
    (6 * 12 + 6 * 9 + 6 * 5 + 6 * 5 = 4 * 45 + 6 * 1) ∧
    (2 * 4 + 13 * 3 + 5 * 2 = 57) ∧ (2 + 2 + 3 + 3 + 3 + 13 * 6 + 12 + 12 = 115) ∧
    ((116 + 4) / 2 = 60) ∧
    ((15 : ℚ) / 4 + 5 / 12 = 25 / 6) ∧ ((12 : ℚ) / 4 + 8 / 6 = 13 / 3) := by
  norm_num

/-- The hypotheses of `vertex_bound` and `excess` hold for the numbers of the 120-cell
(`N = 120`, `V = 600`, `E = 1200`, four cells at each vertex, three at each edge), where
`V = 5 N`; and for the numbers of the tiling of Theorem 4.3 (`N = 115`, `V = 559`, `E = 1134`)
`V < 5 N` holds but `12 V ≤ 55 N` fails: there not every tile has a heavy edge. -/
theorem paper_numbers :
    (600 + 6 * 120 = 1200 + 120 ∧ 4 * 600 = 20 * 120 ∧ 3 * 1200 = 30 * 120 ∧ 600 = 5 * 120) ∧
    (559 < 5 * 115 ∧ ¬ (12 * 559 ≤ 55 * 115)) := by
  norm_num

end Counting

#print axioms Counting.vertex_bound
#print axioms Counting.vertex_bound_strict
#print axioms Counting.excess
#print axioms Counting.heavy_bound
#print axioms Counting.heavy_bound_strict
#print axioms Counting.sum_inv_le_25_6
#print axioms Counting.sum_inv_le_13_3
#print axioms Counting.euler_orbit
#print axioms Counting.paper_arithmetic
#print axioms Counting.paper_numbers
