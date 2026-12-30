import Mathlib

/-!
# The numbers of Section 3 of the paper (the pentagon of the link, proof of Theorem 3.1)

`θ = arccos (-√5 / 3)` in degrees is the dihedral angle of the icosahedron, `5 θ - 540` is the area
of the pentagon `Π`, and `cap m = 360 (1 - √(1 - (m / 360)²))` is the area of a round cap with
perimeter `m`, all in degrees. This file proves the bounds for these numbers that the converse
direction of the proof of Theorem 3.1 uses. See `README.md`.
-/

namespace Caps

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

/-! ## The dihedral angle and the area of the pentagon -/

/-- The dihedral angle of the icosahedron in degrees. -/
noncomputable def theta : ℝ := Real.arccos (-√5 / 3) * 180 / π

/-- The area of the pentagon `Π` with five angles `θ`, in degrees. -/
noncomputable def area : ℝ := 5 * theta - 540

theorem theta_add : theta + a = 180 := by
  unfold theta a t
  rw [neg_div, Real.arccos_neg, ← add_div, div_eq_iff Real.pi_ne_zero]
  ring

/-- `138.188 < θ < 138.195`. -/
theorem theta_bounds : 138188 / 1000 < theta ∧ theta < 138195 / 1000 := by
  have h1 := theta_add
  have h2 := a_lt
  have h3 := a_gt
  constructor <;> linarith

/-- `150.94 < 5 θ - 540 < 150.975`. -/
theorem area_bounds : 15094 / 100 < area ∧ area < 150975 / 1000 := by
  obtain ⟨h1, h2⟩ := theta_bounds
  unfold area
  constructor <;> linarith

/-- The cone angles are greater than `360`: `414.56 < 3 θ < 414.59`. -/
theorem three_theta : 360 < 3 * theta ∧ 41456 / 100 < 3 * theta ∧ 3 * theta < 41459 / 100 := by
  obtain ⟨h1, h2⟩ := theta_bounds
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ## Round caps -/

/-- The area of a round cap with perimeter `m` on the unit sphere, in degrees. -/
noncomputable def cap (m : ℝ) : ℝ := 360 * (1 - √(1 - (m / 360) ^ 2))

theorem cap_mono (m m' : ℝ) (h0 : 0 ≤ m) (h : m ≤ m') : cap m ≤ cap m' := by
  unfold cap
  have h1 : (1 : ℝ) - (m' / 360) ^ 2 ≤ 1 - (m / 360) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg h0 (h0.trans h))]
  have h2 := Real.sqrt_le_sqrt h1
  linarith

/-- `161 < cap 300 < 161.1`. -/
theorem cap_300 : 161 < cap 300 ∧ cap 300 < 1611 / 10 := by
  unfold cap
  have h1 : (1989 / 3600 : ℝ) < √(1 - (300 / 360) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √(1 - ((300 : ℝ) / 360) ^ 2) < 199 / 360 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- `267.8 < cap 348 < 267.9`. -/
theorem cap_348 : 2678 / 10 < cap 348 ∧ cap 348 < 2679 / 10 := by
  unfold cap
  have h1 : (921 / 3600 : ℝ) < √(1 - (348 / 360) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √(1 - ((348 : ℝ) / 360) ^ 2) < 922 / 3600 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- Circuits with at most five edges: a cap with perimeter `m ≤ 300` has less area than two
pentagons. -/
theorem cap_le_300 (m : ℝ) (h0 : 0 ≤ m) (h : m ≤ 300) :
    cap m < 2 * (1509 / 10) ∧ cap m < 2 * area := by
  have h1 := cap_mono m 300 h0 h
  have h2 := cap_300.2
  have h3 := area_bounds.1
  constructor <;> linarith

/-- The curve of length `348`: the cap has less area than two pentagons and less than four
pentagons without a region of area `33`. -/
theorem cap_348_lt : cap 348 < 2 * (1509 / 10) ∧ cap 348 < 4 * (1509 / 10) - 33 ∧
    cap 348 < 2 * area ∧ cap 348 < 4 * area - 33 := by
  have h2 := cap_348.2
  have h3 := area_bounds.1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## The diagonal of the pentagon -/

/-- `cos 108° = (1 - √5) / 4`. -/
theorem cos_108 : Real.cos (3 * π / 5) = (1 - √5) / 4 := by
  have h : 3 * π / 5 = 3 * (π / 5) := by ring
  rw [h, Real.cos_three_mul, Real.cos_pi_div_five]
  linear_combination ((√5 + 3) / 16) * sqrt5_sq

/-- A triangle with two sides `1` and the third side `(1 + √5) / 2` (two edges of the icosahedron
at a vertex and a diagonal of the pentagon of its neighbours) has the angle `108°` between the two
sides `1`, by the law of cosines. -/
theorem diagonal_angle :
    Real.cos (3 * π / 5) = (1 ^ 2 + 1 ^ 2 - ((1 + √5) / 2) ^ 2) / (2 * 1 * 1) := by
  rw [cos_108]
  linear_combination (1 / 8 : ℝ) * sqrt5_sq

/-- The length of the curve in the proof of Theorem 3.1: four edges and a diagonal. -/
theorem curve_length : (4 : ℝ) * 60 + 108 = 348 ∧ (108 : ℝ) * π / 180 = 3 * π / 5 := by
  constructor
  · norm_num
  · ring

end Caps

#print axioms Caps.a_lt
#print axioms Caps.a_gt
#print axioms Caps.theta_add
#print axioms Caps.theta_bounds
#print axioms Caps.area_bounds
#print axioms Caps.three_theta
#print axioms Caps.cap_mono
#print axioms Caps.cap_300
#print axioms Caps.cap_348
#print axioms Caps.cap_le_300
#print axioms Caps.cap_348_lt
#print axioms Caps.cos_108
#print axioms Caps.diagonal_angle
#print axioms Caps.curve_length
