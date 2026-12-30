import Mathlib

/-!
# The arithmetic of Theorem 3.5 and Corollary 3.6 of the paper

`a = arccos (√5 / 3)` in degrees is the side of the regular spherical pentagon with angles of 120
degrees. This file proves `41.805 < a < 41.812`, the four bounds for `n² a² / 3600` in the proof of
Theorem 3.5, and the conclusions of Theorem 3.5(a), of the first sentence of its proof for (b), and
of the first sentence of Corollary 3.6, from the inequality of Lemma 3.4, which is a hypothesis.
See `README.md`.
-/

namespace Count

open Real

/-! ## The angle `arccos (√5 / 3)` -/

/-- The angle `arccos (√5 / 3)` in radians. -/
noncomputable def t : ℝ := Real.arccos (√5 / 3)

/-- The same angle in degrees: the side `a` of the pentagons in Theorem 3.5. -/
noncomputable def a : ℝ := t * 180 / π

theorem sqrt5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_gt : (559 / 250 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem sqrt5_lt : (√5 : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem pi_lt : π < 3927 / 1250 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)

theorem pi_gt : (6283 / 2000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d4

theorem cos_t : Real.cos t = √5 / 3 := by
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  have h3 := sqrt5_lt
  exact Real.cos_arccos (by linarith) (by linarith)

theorem sin_t : Real.sin t = 2 / 3 := by
  unfold t
  rw [Real.sin_arccos]
  have h : (1 : ℝ) - (√5 / 3) ^ 2 = (2 / 3) ^ 2 := by
    rw [div_pow, sqrt5_sq]
    norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

theorem t_nonneg : 0 ≤ t := Real.arccos_nonneg _

theorem t_le : t ≤ π / 2 := Real.arccos_le_pi_div_two.2 (by positivity)

theorem cos_two_t : Real.cos (2 * t) = 1 / 9 := by
  rw [Real.cos_two_mul, cos_t, div_pow, sqrt5_sq]
  norm_num

theorem sin_two_t : Real.sin (2 * t) = 4 * √5 / 9 := by
  rw [Real.sin_two_mul, sin_t, cos_t]
  ring

theorem sin_four_t : Real.sin (2 * (2 * t)) = 8 * √5 / 81 := by
  rw [Real.sin_two_mul, sin_two_t, cos_two_t]
  ring

theorem cos_four_t : Real.cos (2 * (2 * t)) = -(79 / 81) := by
  rw [Real.cos_two_mul, cos_two_t]
  norm_num

theorem two_t_le : 2 * t ≤ π / 2 := by
  by_contra h
  rw [not_le] at h
  have h1 := t_le
  have h2 := Real.pi_pos
  have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)
  rw [cos_two_t] at hneg
  norm_num at hneg

/-- `π - 4 t > 0.2226`, from `sin (π - 4 t) = 8 √5 / 81` and the cubic bound for the sine. -/
theorem rest_gt : (1113 / 5000 : ℝ) < π - 2 * (2 * t) := by
  by_contra h
  rw [not_lt] at h
  have h1 := two_t_le
  have h2 := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(π / 2) ≤ π - 2 * (2 * t)) (by linarith : (1113 / 5000 : ℝ) ≤ π / 2) h
  rw [Real.sin_pi_sub, sin_four_t] at hmono
  have habs : |(1113 / 5000 : ℝ)| = 1113 / 5000 := abs_of_nonneg (by norm_num)
  have hs := Real.sin_bound (x := (1113 / 5000 : ℝ)) (by rw [habs]; norm_num)
  rw [habs] at hs
  have hs2 := (abs_le.1 hs).2
  have h5 := sqrt5_gt
  norm_num at hs2
  linarith

/-- `π - 4 t < 0.223`, from `cos (π - 4 t) = 79 / 81` and the quadratic bound for the cosine. -/
theorem rest_lt : π - 2 * (2 * t) < 223 / 1000 := by
  by_contra h
  rw [not_lt] at h
  have h1 := t_nonneg
  have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 223 / 1000)
    (by linarith : π - 2 * (2 * t) ≤ π) h
  rw [Real.cos_pi_sub, cos_four_t] at hmono
  have habs : |(223 / 1000 : ℝ)| = 223 / 1000 := abs_of_nonneg (by norm_num)
  have hc := Real.cos_bound (x := (223 / 1000 : ℝ)) (by rw [habs]; norm_num)
  rw [habs] at hc
  have hc2 := (abs_le.1 hc).2
  norm_num at hc2
  linarith

/-- `a < 41.812`. -/
theorem a_lt : a < 41812 / 1000 := by
  have h1 := rest_gt
  have h2 := pi_lt
  unfold a
  rw [div_lt_iff₀ Real.pi_pos]
  linarith

/-- `41.805 < a`. -/
theorem a_gt : 41805 / 1000 < a := by
  have h1 := rest_lt
  have h2 := pi_gt
  unfold a
  rw [lt_div_iff₀ Real.pi_pos]
  linarith

/-! ## The numbers of the proof of Theorem 3.5 -/

theorem a_sq_lt : a ^ 2 < 1749 := by
  have h1 := a_lt
  have h2 := a_gt
  nlinarith [mul_pos (sub_pos.2 h1) (add_pos (by linarith : (0 : ℝ) < a)
    (by norm_num : (0 : ℝ) < 41812 / 1000))]

/-- The four bounds of the proof: `n² a² / 3600` is less than `4.4`, `7.8`, `12.2`, `17.5` for
`n = 3, 4, 5, 6`. -/
theorem paper_bounds : (3 : ℝ) ^ 2 * a ^ 2 / 3600 < 22 / 5 ∧ (4 : ℝ) ^ 2 * a ^ 2 / 3600 < 39 / 5 ∧
    (5 : ℝ) ^ 2 * a ^ 2 / 3600 < 61 / 5 ∧ (6 : ℝ) ^ 2 * a ^ 2 / 3600 < 35 / 2 := by
  have h := a_sq_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- "For `1 ≤ F ≤ 11` the left side is at least `11`, and for `2 ≤ F ≤ 10` it is at least `20`." -/
theorem left_side (F : ℕ) (c : ℝ) (h : (F : ℝ) * (12 - F) ≤ c) :
    (c < 11 → F = 0 ∨ 12 ≤ F) ∧ (c < 20 → F = 0 ∨ F = 1 ∨ F = 11 ∨ 12 ≤ F) := by
  constructor
  · intro hc
    by_contra hF
    have h1 : 1 ≤ F := by omega
    have h2 : F ≤ 11 := by omega
    have h1' : (1 : ℝ) ≤ F := by exact_mod_cast h1
    have h2' : (F : ℝ) ≤ 11 := by exact_mod_cast h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]
  · intro hc
    by_contra hF
    have h1 : 2 ≤ F := by omega
    have h2 : F ≤ 10 := by omega
    have h1' : (2 : ℝ) ≤ F := by exact_mod_cast h1
    have h2' : (F : ℝ) ≤ 10 := by exact_mod_cast h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]

/-- Theorem 3.5(a) and the first part of (b). `F ≥ 1` is the number of pentagons of one side of a
circuit with `n` edges; `hpar` is the count of edges; `hiso` is the inequality of Lemma 3.4 for
the area `60 F` and the perimeter `n a`. -/
theorem count (n F : ℕ) (hF : 1 ≤ F) (hpar : Even (5 * F + n))
    (hiso : 60 * (F : ℝ) * (720 - 60 * F) ≤ (n * a) ^ 2) :
    (n = 3 → Odd F ∧ 13 ≤ F) ∧ (n = 4 → Even F ∧ 12 ≤ F) ∧ (n = 6 → Even F ∧ 12 ≤ F) ∧
      (n = 5 → F = 1 ∨ F = 11 ∨ 13 ≤ F) := by
  have hpar' : (5 * F + n) % 2 = 0 := Nat.even_iff.1 hpar
  have hk : (F : ℝ) * (12 - F) ≤ (n : ℝ) ^ 2 * a ^ 2 / 3600 := by nlinarith
  have hkey := left_side F _ hk
  obtain ⟨b3, b4, b5, b6⟩ := paper_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hc : ((3 : ℕ) : ℝ) ^ 2 * a ^ 2 / 3600 < 11 := by push_cast; linarith
    have h1 := hkey.1 hc
    rw [Nat.odd_iff]
    omega
  · rintro rfl
    have hc : ((4 : ℕ) : ℝ) ^ 2 * a ^ 2 / 3600 < 11 := by push_cast; linarith
    have h1 := hkey.1 hc
    rw [Nat.even_iff]
    omega
  · rintro rfl
    have hc : ((6 : ℕ) : ℝ) ^ 2 * a ^ 2 / 3600 < 20 := by push_cast; linarith
    have h1 := hkey.2 hc
    rw [Nat.even_iff]
    omega
  · rintro rfl
    have hc : ((5 : ℕ) : ℝ) ^ 2 * a ^ 2 / 3600 < 20 := by push_cast; linarith
    have h1 := hkey.2 hc
    omega

/-- The first sentence of Corollary 3.6: the two sides of a circuit with `n` edges have `F` and
`G` pentagons. For `n = 5` the circuit is not facial, so neither side is a single pentagon. -/
theorem two_sides (n F G : ℕ) (hF : 1 ≤ F) (hG : 1 ≤ G) (hpF : Even (5 * F + n))
    (hpG : Even (5 * G + n)) (hiF : 60 * (F : ℝ) * (720 - 60 * F) ≤ (n * a) ^ 2)
    (hiG : 60 * (G : ℝ) * (720 - 60 * G) ≤ (n * a) ^ 2) :
    (n = 3 → 26 ≤ F + G) ∧ (n = 4 → 24 ≤ F + G) ∧ (n = 6 → 24 ≤ F + G) ∧
      (n = 5 → F ≠ 1 → G ≠ 1 → 22 ≤ F + G ∧ (F + G ≤ 23 → F = 11 ∧ G = 11)) := by
  obtain ⟨f3, f4, f6, f5⟩ := count n F hF hpF hiF
  obtain ⟨g3, g4, g6, g5⟩ := count n G hG hpG hiG
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · have := (f3 h).2
    have := (g3 h).2
    omega
  · have := (f4 h).2
    have := (g4 h).2
    omega
  · have := (f6 h).2
    have := (g6 h).2
    omega
  · have := f5 h
    have := g5 h
    omega

end Count

#print axioms Count.a_lt
#print axioms Count.a_gt
#print axioms Count.paper_bounds
#print axioms Count.left_side
#print axioms Count.count
#print axioms Count.two_sides
