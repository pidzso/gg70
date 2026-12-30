import Mathlib

/-!
# Signed permutation matrices of size 3 (proof of Proposition 7.4 of the paper)

A signed permutation matrix is an integer matrix with entries `0`, `1`, `-1` and exactly one entry
different from `0` in each row and in each column. This file proves that there are 48 of them, that
they are closed under products and transposes, and that those of order 6 are the cyclic
permutations of the coordinates with determinant `-1`; in particular none of order 6 has
determinant `1`. The theorem of Minkowski that the proof of Proposition 7.4 uses is not proved
here. See `README.md`.
-/

namespace SignedPerm

set_option synthInstance.maxSize 4096

attribute [local instance 5000] List.decidableBAll List.decidableBEx

/-- Integer matrices of size 3. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℤ

/-- `0` for the entry `0` and `1` for every other entry. -/
def nz (x : ℤ) : ℕ := if x = 0 then 0 else 1

/-- Exactly one entry of the vector is different from `0`. -/
abbrev RowOK (r : Fin 3 → ℤ) : Prop := nz (r 0) + nz (r 1) + nz (r 2) = 1

/-- The number is `0`, `1` or `-1`. -/
abbrev ent (x : ℤ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

/-- The three entries of the vector are `0`, `1` or `-1`. -/
abbrev EntOK (r : Fin 3 → ℤ) : Prop := ent (r 0) ∧ ent (r 1) ∧ ent (r 2)

theorem ent_of (r : Fin 3 → ℤ) (h : EntOK r) (j : Fin 3) : ent (r j) := by
  fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2

/-- A signed permutation matrix: the entries are `0`, `1` or `-1`, and each row and each column
has exactly one entry different from `0`. -/
abbrev IsSigned (A : M3) : Prop :=
  (∀ i, EntOK (A i)) ∧ (∀ i, RowOK (A i)) ∧ (∀ j, RowOK fun i => A i j)

/-- The nine entries agree. -/
abbrev Eq9 (A B : M3) : Prop :=
  A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 0 2 = B 0 2 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 ∧ A 1 2 = B 1 2 ∧
    A 2 0 = B 2 0 ∧ A 2 1 = B 2 1 ∧ A 2 2 = B 2 2

theorem eq9_iff (A B : M3) : Eq9 A B ↔ A = B := by
  constructor
  · rintro ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 | exact h20
            | exact h21 | exact h22
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The product of two matrices, entry by entry. -/
def mul3 (A B : M3) : M3 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

theorem mul_entry (A B : M3) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem mul_eq (A B : M3) : A * B = mul3 A B := by
  funext i j
  exact mul_entry A B i j

/-- The determinant by the rule of Sarrus. -/
def det3 (A : M3) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
    A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

theorem det_eq (A : M3) : A.det = det3 A :=
  (Matrix.det_fin_three A).trans (by unfold det3; ring)

/-! ## The list of the 48 matrices -/

/-- The three possible entries. -/
def e : Fin 3 → ℤ := ![0, 1, -1]

/-- The six possible rows. -/
def rows : List (Fin 3 → ℤ) :=
  [![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The matrix with the given rows. -/
def ofRows (r0 r1 r2 : Fin 3 → ℤ) : M3 := Matrix.of ![r0, r1, r2]

/-- The six permutations of the coordinates. -/
def perms : List (Fin 3 → Fin 3) :=
  [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- The eight choices of signs. -/
def signs : List (Fin 3 → ℤ) :=
  [![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1],
   ![-1, -1, -1]]

/-- The matrices with the entry `s i` at the place `(i, p i)`, for the six permutations `p` and the
eight choices of signs `s`. -/
def all : List M3 :=
  perms.flatMap fun p => signs.map fun s => Matrix.of fun i j => if p i = j then s i else 0

theorem all_length : all.length = 48 := by decide +kernel

theorem all_pairwise : all.Pairwise fun A B => ¬ Eq9 A B := by decide +kernel

theorem all_nodup : all.Nodup :=
  List.Pairwise.imp (fun h e => h ((eq9_iff _ _).2 e)) all_pairwise

theorem all_signed : ∀ A ∈ all, IsSigned A := by decide +kernel

theorem row_enum : ∀ a b c : Fin 3, RowOK ![e a, e b, e c] → ![e a, e b, e c] ∈ rows := by
  decide +kernel

theorem mat_enum : ∀ r0 ∈ rows, ∀ r1 ∈ rows, ∀ r2 ∈ rows,
    (RowOK (fun i => ofRows r0 r1 r2 i 0) ∧ RowOK (fun i => ofRows r0 r1 r2 i 1) ∧
      RowOK (fun i => ofRows r0 r1 r2 i 2)) → ∃ B ∈ all, Eq9 (ofRows r0 r1 r2) B := by
  decide +kernel

theorem row_mem (r : Fin 3 → ℤ) (hE : EntOK r) (hR : RowOK r) :
    r ∈ rows := by
  have he : ∀ x : ℤ, (x = 0 ∨ x = 1 ∨ x = -1) → ∃ a : Fin 3, x = e a := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨a, ha⟩ := he _ hE.1
  obtain ⟨b, hb⟩ := he _ hE.2.1
  obtain ⟨c, hc⟩ := he _ hE.2.2
  have hr : r = ![e a, e b, e c] := by
    funext j
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  rw [hr] at hR ⊢
  exact row_enum a b c hR

/-- Every signed permutation matrix is in the list. -/
theorem signed_in_all (A : M3) (hA : IsSigned A) : A ∈ all := by
  obtain ⟨hE, hR, hC⟩ := hA
  have hAB : A = ofRows (A 0) (A 1) (A 2) := by
    funext i
    fin_cases i <;> rfl
  have hC' : RowOK (fun i => ofRows (A 0) (A 1) (A 2) i 0) ∧
      RowOK (fun i => ofRows (A 0) (A 1) (A 2) i 1) ∧
      RowOK (fun i => ofRows (A 0) (A 1) (A 2) i 2) := by
    rw [← hAB]
    exact ⟨hC 0, hC 1, hC 2⟩
  obtain ⟨B, hB, hAeq⟩ := mat_enum _ (row_mem _ (hE 0) (hR 0)) _ (row_mem _ (hE 1) (hR 1)) _
    (row_mem _ (hE 2) (hR 2)) hC'
  rw [← hAB] at hAeq
  rw [(eq9_iff _ _).1 hAeq]
  exact hB

/-- The signed permutation matrices are the 48 matrices of the list `all`. -/
theorem mem_all_iff (A : M3) : IsSigned A ↔ A ∈ all :=
  ⟨signed_in_all A, all_signed A⟩

/-! ## The group -/

theorem one_signed : IsSigned (1 : M3) := by decide +kernel

theorem row_enum2 : ∀ r ∈ rows, ∀ B ∈ all,
    EntOK (fun j => r 0 * B 0 j + r 1 * B 1 j + r 2 * B 2 j) ∧
    RowOK (fun j => r 0 * B 0 j + r 1 * B 1 j + r 2 * B 2 j) := by decide +kernel

theorem col_enum2 : ∀ A ∈ all, ∀ c ∈ rows,
    RowOK (fun i => A i 0 * c 0 + A i 1 * c 1 + A i 2 * c 2) := by decide +kernel

theorem transpose_enum : ∀ A ∈ all, Eq9 (mul3 A A.transpose) 1 := by decide +kernel

/-- The product of two signed permutation matrices is a signed permutation matrix. -/
theorem mul_signed (A B : M3) (hA : IsSigned A) (hB : IsSigned B) : IsSigned (A * B) := by
  have hAall := signed_in_all A hA
  have hBall := signed_in_all B hB
  obtain ⟨hEA, hRA, -⟩ := hA
  obtain ⟨hEB, -, hCB⟩ := hB
  have h1 := fun i => row_enum2 (A i) (row_mem _ (hEA i) (hRA i)) B hBall
  have h2 := fun j => col_enum2 A hAall (fun k => B k j)
    (row_mem _ ⟨ent_of _ (hEB 0) j, ent_of _ (hEB 1) j, ent_of _ (hEB 2) j⟩ (hCB j))
  have hrow : ∀ i, (A * B) i = fun j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
    intro i
    funext j
    exact mul_entry A B i j
  have hcol : ∀ j, (fun i => (A * B) i j) =
      fun i => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
    intro j
    funext i
    exact mul_entry A B i j
  refine ⟨fun i => ?_, fun i => ?_, fun j => ?_⟩
  · rw [hrow i]
    exact (h1 i).1
  · rw [hrow i]
    exact (h1 i).2
  · show RowOK (fun i => (A * B) i j)
    rw [hcol j]
    exact h2 j

/-- The transpose of a signed permutation matrix is a signed permutation matrix and is its
inverse. -/
theorem transpose_signed (A : M3) (hA : IsSigned A) :
    IsSigned A.transpose ∧ A * A.transpose = 1 := by
  have hAall := signed_in_all A hA
  obtain ⟨hE, hR, hC⟩ := hA
  refine ⟨⟨fun i => ⟨ent_of _ (hE 0) i, ent_of _ (hE 1) i, ent_of _ (hE 2) i⟩, fun i => hC i,
    fun j => hR j⟩, ?_⟩
  rw [mul_eq]
  exact (eq9_iff _ _).1 (transpose_enum A hAall)

/-! ## The elements of order 6 -/

theorem pow6 (A : M3) : A ^ 6 = (A * A * A) * (A * A * A) := by
  have h : A ^ 6 = A ^ 3 * A ^ 3 := pow_add A 3 3
  rw [h, pow_three']

/-- A matrix has order 6 exactly if its sixth power is `1` and its first, second and third powers
are not. -/
theorem orderOf_six_iff (A : M3) :
    orderOf A = 6 ↔ (A * A * A) * (A * A * A) = 1 ∧ A ≠ 1 ∧ A * A ≠ 1 ∧ A * A * A ≠ 1 := by
  constructor
  · intro h
    have h6 : A ^ 6 = 1 := by
      rw [← h]
      exact pow_orderOf_eq_one A
    have hk : ∀ k : ℕ, k ≠ 0 → k < 6 → A ^ k ≠ 1 := fun k k0 hk =>
      pow_ne_one_of_lt_orderOf k0 (by rw [h]; exact hk)
    refine ⟨by rw [← pow6]; exact h6, ?_, ?_, ?_⟩
    · have h1 := hk 1 (by norm_num) (by norm_num)
      rwa [pow_one] at h1
    · have h2 := hk 2 (by norm_num) (by norm_num)
      rwa [sq] at h2
    · have h3 := hk 3 (by norm_num) (by norm_num)
      rwa [pow_three'] at h3
  · rintro ⟨h6, h1, h2, h3⟩
    have h6' : A ^ 6 = 1 := by
      rw [pow6]
      exact h6
    have hd : orderOf A ∣ 6 := orderOf_dvd_of_pow_eq_one h6'
    have hle : orderOf A ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have hp : A ^ orderOf A = 1 := pow_orderOf_eq_one A
    generalize orderOf A = d at hd hle hp ⊢
    interval_cases d
    · exact absurd hd (by decide)
    · exact absurd (by rw [← pow_one A]; exact hp) h1
    · exact absurd (by rw [← sq]; exact hp) h2
    · exact absurd (by rw [← pow_three']; exact hp) h3
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · rfl

theorem order_enum : ∀ A ∈ all,
    (Eq9 (mul3 (mul3 (mul3 A A) A) (mul3 (mul3 A A) A)) 1 ∧ ¬ Eq9 A 1 ∧ ¬ Eq9 (mul3 A A) 1 ∧
        ¬ Eq9 (mul3 (mul3 A A) A) 1) ↔
      (det3 A = -1 ∧ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0) := by decide +kernel

/-- A signed permutation matrix has order 6 exactly if its diagonal is `0` (the permutation of the
coordinates is cyclic) and its determinant is `-1` (the number of signs `-1` is odd). -/
theorem order_six (A : M3) (hA : IsSigned A) :
    orderOf A = 6 ↔ A.det = -1 ∧ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0 := by
  have h := order_enum A (signed_in_all A hA)
  simp only [eq9_iff, ← mul_eq] at h
  rw [orderOf_six_iff, det_eq]
  exact h

/-- A signed permutation matrix of order 6 has determinant `-1`. -/
theorem order_six_det (A : M3) (hA : IsSigned A) (h : orderOf A = 6) : A.det = -1 :=
  ((order_six A hA).1 h).1

/-- No signed permutation matrix has order 6 and determinant `1`. -/
theorem no_order_six_det_one (A : M3) (hA : IsSigned A) : ¬ (orderOf A = 6 ∧ A.det = 1) := by
  rintro ⟨h, h1⟩
  rw [order_six_det A hA h] at h1
  exact absurd h1 (by decide)

/-- Eight of the 48 matrices have order 6. -/
theorem count_order_six :
    (all.filter fun A => decide (det3 A = -1 ∧ A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 2 = 0)).length = 8 := by
  decide +kernel

end SignedPerm

#print axioms SignedPerm.det_eq
#print axioms SignedPerm.all_length
#print axioms SignedPerm.all_nodup
#print axioms SignedPerm.mem_all_iff
#print axioms SignedPerm.one_signed
#print axioms SignedPerm.mul_signed
#print axioms SignedPerm.transpose_signed
#print axioms SignedPerm.orderOf_six_iff
#print axioms SignedPerm.order_six
#print axioms SignedPerm.order_six_det
#print axioms SignedPerm.no_order_six_det_one
#print axioms SignedPerm.count_order_six
