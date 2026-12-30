import Mathlib

/-!
# The graph of the 600-cell (Section 2) and the box case of Theorem 6.2

The 120 vertices of the 600-cell are built from the description in Section 2 of the paper, with
coordinates in `ℚ(√5)`: the number `(a + b √5)/4` is written as the pair of integers `(a, b)`.
Two vertices are adjacent in `Γ` if their inner product is `φ/2 = (1 + √5)/4`.

Main results (see `README.md` for the exact relation to the paper):

* `card_verts`, `Γ_regular`: 120 different vertices, twelve neighbours each.
* `triangle_two`, `no_five_clique`: every triangle lies in exactly two 4-cliques, and there is no
  clique of five vertices (part of (F1)).
* `common_circuit`: two adjacent vertices have exactly five common neighbours, and each of these is
  adjacent to exactly two of the others (the second sentence of (F2)).
* `link_degree`: among the twelve neighbours of a vertex each is adjacent to exactly five others
  (a consequence of the first sentence of (F2)).
* `no_square`, `link_property`: the two properties of `Γ` that the paragraph "Box" of the proof
  of Theorem 6.2 uses.
* `Γ_no_box`: the paragraph "Box" for `Γ`: there are no six cells `p, q, a, b, c, d` with `p`, `q`
  adjacent to `a, b, c, d` and a circuit `a b c d`.

The adjacency table `nb` is a literal list; `table_lit` and `verts_eq` check it in the kernel
against the coordinates.
-/

namespace Cell600

/-! ## Numbers and vertices -/

/-- The product of `(a + b √5)/4` and `(c + d √5)/4` is `(e + f √5)/16` with
`(e, f) = mul (a, b) (c, d)`. -/
def mul (x y : Int × Int) : Int × Int := (x.1 * y.1 + 5 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

theorem mul_spec (x y : Int × Int) :
    ((x.1 : ℝ) + x.2 * Real.sqrt 5) / 4 * (((y.1 : ℝ) + y.2 * Real.sqrt 5) / 4) =
      (((mul x y).1 : ℝ) + (mul x y).2 * Real.sqrt 5) / 16 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  simp only [mul]
  push_cast
  linear_combination ((x.2 : ℝ) * y.2 / 16) * h5

theorem mul_comm' (x y : Int × Int) : mul x y = mul y x :=
  Prod.ext (by simp only [mul]; ring) (by simp only [mul]; ring)

/-- 16 times the inner product of two vectors: the pair `(e, f)` stands for `(e + f √5)/16`. -/
def dot : List (Int × Int) → List (Int × Int) → Int × Int
  | x :: u, y :: v => ((mul x y).1 + (dot u v).1, (mul x y).2 + (dot u v).2)
  | [], _ => (0, 0)
  | _ :: _, [] => (0, 0)

theorem dot_comm : ∀ u v : List (Int × Int), dot u v = dot v u := by
  intro u
  induction u with
  | nil => intro v; cases v <;> rfl
  | cons x u ih =>
    intro v
    cases v with
    | nil => rfl
    | cons y v => simp only [dot, ih v, mul_comm' x y]

def signs : List Int := [1, -1]

/-- The 8 vectors `(±1, 0, 0, 0)` with permuted coordinates. -/
def type1 : List (List (Int × Int)) :=
  (List.range 4).flatMap fun i => signs.map fun s =>
    (List.range 4).map fun j => if j = i then (4 * s, 0) else (0, 0)

/-- The 16 vectors `(±1, ±1, ±1, ±1)/2`. -/
def type2 : List (List (Int × Int)) :=
  signs.flatMap fun s1 => signs.flatMap fun s2 => signs.flatMap fun s3 => signs.map fun s4 =>
    [(2 * s1, 0), (2 * s2, 0), (2 * s3, 0), (2 * s4, 0)]

/-- The number of inversions of a list. -/
def inversions : List Nat → Nat
  | [] => 0
  | a :: l => (l.filter (fun b => decide (b < a))).length + inversions l

/-- The even permutations of the four coordinates. -/
def evenPerms : List (List Nat) :=
  [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [1, 0, 3, 2], [1, 2, 0, 3], [1, 3, 2, 0], [2, 0, 1, 3], [2, 1, 3, 0], [2, 3, 0, 1], [3, 0, 2, 1], [3, 1, 0, 2], [3, 2, 1, 0]]


/-- The list `evenPerms` consists of 12 different even permutations of `0, 1, 2, 3`, so of all. -/
theorem evenPerms_spec : evenPerms.length = 12 ∧ evenPerms.Nodup ∧
    ∀ p ∈ evenPerms, p.length = 4 ∧ p.Nodup ∧ (∀ k ∈ p, k < 4) ∧ inversions p % 2 = 0 := by
  decide +kernel

/-- The vector `(±φ, ±1, ±φ⁻¹, 0)/2`; here `φ/2 = (1 + √5)/4` and `φ⁻¹/2 = (-1 + √5)/4`. -/
def base (s1 s2 s3 : Int) : List (Int × Int) := [(s1, s1), (2 * s2, 0), (-s3, s3), (0, 0)]

/-- The 96 vectors obtained from `(±φ, ±1, ±φ⁻¹, 0)/2` by even permutations of the coordinates. -/
def type3 : List (List (Int × Int)) :=
  evenPerms.flatMap fun p => signs.flatMap fun s1 => signs.flatMap fun s2 => signs.map fun s3 =>
    p.map fun k => (base s1 s2 s3).getD k (0, 0)

/-- The vertices of the 600-cell. -/
def verts : List (List (Int × Int)) := type1 ++ type2 ++ type3

/-- The pair `(a, b)`. -/
def P (a b : Int) : Int × Int := (a, b)

/-- The 120 vertices written out (checked against `verts` in `verts_eq`). -/
def vertsLit : List (List (Int × Int)) :=
  [[P 4 0, P 0 0, P 0 0, P 0 0],
   [P (-4) 0, P 0 0, P 0 0, P 0 0],
   [P 0 0, P 4 0, P 0 0, P 0 0],
   [P 0 0, P (-4) 0, P 0 0, P 0 0],
   [P 0 0, P 0 0, P 4 0, P 0 0],
   [P 0 0, P 0 0, P (-4) 0, P 0 0],
   [P 0 0, P 0 0, P 0 0, P 4 0],
   [P 0 0, P 0 0, P 0 0, P (-4) 0],
   [P 2 0, P 2 0, P 2 0, P 2 0],
   [P 2 0, P 2 0, P 2 0, P (-2) 0],
   [P 2 0, P 2 0, P (-2) 0, P 2 0],
   [P 2 0, P 2 0, P (-2) 0, P (-2) 0],
   [P 2 0, P (-2) 0, P 2 0, P 2 0],
   [P 2 0, P (-2) 0, P 2 0, P (-2) 0],
   [P 2 0, P (-2) 0, P (-2) 0, P 2 0],
   [P 2 0, P (-2) 0, P (-2) 0, P (-2) 0],
   [P (-2) 0, P 2 0, P 2 0, P 2 0],
   [P (-2) 0, P 2 0, P 2 0, P (-2) 0],
   [P (-2) 0, P 2 0, P (-2) 0, P 2 0],
   [P (-2) 0, P 2 0, P (-2) 0, P (-2) 0],
   [P (-2) 0, P (-2) 0, P 2 0, P 2 0],
   [P (-2) 0, P (-2) 0, P 2 0, P (-2) 0],
   [P (-2) 0, P (-2) 0, P (-2) 0, P 2 0],
   [P (-2) 0, P (-2) 0, P (-2) 0, P (-2) 0],
   [P 1 1, P 2 0, P (-1) 1, P 0 0],
   [P 1 1, P 2 0, P 1 (-1), P 0 0],
   [P 1 1, P (-2) 0, P (-1) 1, P 0 0],
   [P 1 1, P (-2) 0, P 1 (-1), P 0 0],
   [P (-1) (-1), P 2 0, P (-1) 1, P 0 0],
   [P (-1) (-1), P 2 0, P 1 (-1), P 0 0],
   [P (-1) (-1), P (-2) 0, P (-1) 1, P 0 0],
   [P (-1) (-1), P (-2) 0, P 1 (-1), P 0 0],
   [P 1 1, P (-1) 1, P 0 0, P 2 0],
   [P 1 1, P 1 (-1), P 0 0, P 2 0],
   [P 1 1, P (-1) 1, P 0 0, P (-2) 0],
   [P 1 1, P 1 (-1), P 0 0, P (-2) 0],
   [P (-1) (-1), P (-1) 1, P 0 0, P 2 0],
   [P (-1) (-1), P 1 (-1), P 0 0, P 2 0],
   [P (-1) (-1), P (-1) 1, P 0 0, P (-2) 0],
   [P (-1) (-1), P 1 (-1), P 0 0, P (-2) 0],
   [P 1 1, P 0 0, P 2 0, P (-1) 1],
   [P 1 1, P 0 0, P 2 0, P 1 (-1)],
   [P 1 1, P 0 0, P (-2) 0, P (-1) 1],
   [P 1 1, P 0 0, P (-2) 0, P 1 (-1)],
   [P (-1) (-1), P 0 0, P 2 0, P (-1) 1],
   [P (-1) (-1), P 0 0, P 2 0, P 1 (-1)],
   [P (-1) (-1), P 0 0, P (-2) 0, P (-1) 1],
   [P (-1) (-1), P 0 0, P (-2) 0, P 1 (-1)],
   [P 2 0, P 1 1, P 0 0, P (-1) 1],
   [P 2 0, P 1 1, P 0 0, P 1 (-1)],
   [P (-2) 0, P 1 1, P 0 0, P (-1) 1],
   [P (-2) 0, P 1 1, P 0 0, P 1 (-1)],
   [P 2 0, P (-1) (-1), P 0 0, P (-1) 1],
   [P 2 0, P (-1) (-1), P 0 0, P 1 (-1)],
   [P (-2) 0, P (-1) (-1), P 0 0, P (-1) 1],
   [P (-2) 0, P (-1) (-1), P 0 0, P 1 (-1)],
   [P 2 0, P (-1) 1, P 1 1, P 0 0],
   [P 2 0, P 1 (-1), P 1 1, P 0 0],
   [P (-2) 0, P (-1) 1, P 1 1, P 0 0],
   [P (-2) 0, P 1 (-1), P 1 1, P 0 0],
   [P 2 0, P (-1) 1, P (-1) (-1), P 0 0],
   [P 2 0, P 1 (-1), P (-1) (-1), P 0 0],
   [P (-2) 0, P (-1) 1, P (-1) (-1), P 0 0],
   [P (-2) 0, P 1 (-1), P (-1) (-1), P 0 0],
   [P 2 0, P 0 0, P (-1) 1, P 1 1],
   [P 2 0, P 0 0, P 1 (-1), P 1 1],
   [P (-2) 0, P 0 0, P (-1) 1, P 1 1],
   [P (-2) 0, P 0 0, P 1 (-1), P 1 1],
   [P 2 0, P 0 0, P (-1) 1, P (-1) (-1)],
   [P 2 0, P 0 0, P 1 (-1), P (-1) (-1)],
   [P (-2) 0, P 0 0, P (-1) 1, P (-1) (-1)],
   [P (-2) 0, P 0 0, P 1 (-1), P (-1) (-1)],
   [P (-1) 1, P 1 1, P 2 0, P 0 0],
   [P 1 (-1), P 1 1, P 2 0, P 0 0],
   [P (-1) 1, P 1 1, P (-2) 0, P 0 0],
   [P 1 (-1), P 1 1, P (-2) 0, P 0 0],
   [P (-1) 1, P (-1) (-1), P 2 0, P 0 0],
   [P 1 (-1), P (-1) (-1), P 2 0, P 0 0],
   [P (-1) 1, P (-1) (-1), P (-2) 0, P 0 0],
   [P 1 (-1), P (-1) (-1), P (-2) 0, P 0 0],
   [P (-1) 1, P 2 0, P 0 0, P 1 1],
   [P 1 (-1), P 2 0, P 0 0, P 1 1],
   [P (-1) 1, P (-2) 0, P 0 0, P 1 1],
   [P 1 (-1), P (-2) 0, P 0 0, P 1 1],
   [P (-1) 1, P 2 0, P 0 0, P (-1) (-1)],
   [P 1 (-1), P 2 0, P 0 0, P (-1) (-1)],
   [P (-1) 1, P (-2) 0, P 0 0, P (-1) (-1)],
   [P 1 (-1), P (-2) 0, P 0 0, P (-1) (-1)],
   [P (-1) 1, P 0 0, P 1 1, P 2 0],
   [P 1 (-1), P 0 0, P 1 1, P 2 0],
   [P (-1) 1, P 0 0, P 1 1, P (-2) 0],
   [P 1 (-1), P 0 0, P 1 1, P (-2) 0],
   [P (-1) 1, P 0 0, P (-1) (-1), P 2 0],
   [P 1 (-1), P 0 0, P (-1) (-1), P 2 0],
   [P (-1) 1, P 0 0, P (-1) (-1), P (-2) 0],
   [P 1 (-1), P 0 0, P (-1) (-1), P (-2) 0],
   [P 0 0, P 1 1, P (-1) 1, P 2 0],
   [P 0 0, P 1 1, P 1 (-1), P 2 0],
   [P 0 0, P 1 1, P (-1) 1, P (-2) 0],
   [P 0 0, P 1 1, P 1 (-1), P (-2) 0],
   [P 0 0, P (-1) (-1), P (-1) 1, P 2 0],
   [P 0 0, P (-1) (-1), P 1 (-1), P 2 0],
   [P 0 0, P (-1) (-1), P (-1) 1, P (-2) 0],
   [P 0 0, P (-1) (-1), P 1 (-1), P (-2) 0],
   [P 0 0, P 2 0, P 1 1, P (-1) 1],
   [P 0 0, P 2 0, P 1 1, P 1 (-1)],
   [P 0 0, P (-2) 0, P 1 1, P (-1) 1],
   [P 0 0, P (-2) 0, P 1 1, P 1 (-1)],
   [P 0 0, P 2 0, P (-1) (-1), P (-1) 1],
   [P 0 0, P 2 0, P (-1) (-1), P 1 (-1)],
   [P 0 0, P (-2) 0, P (-1) (-1), P (-1) 1],
   [P 0 0, P (-2) 0, P (-1) (-1), P 1 (-1)],
   [P 0 0, P (-1) 1, P 2 0, P 1 1],
   [P 0 0, P 1 (-1), P 2 0, P 1 1],
   [P 0 0, P (-1) 1, P (-2) 0, P 1 1],
   [P 0 0, P 1 (-1), P (-2) 0, P 1 1],
   [P 0 0, P (-1) 1, P 2 0, P (-1) (-1)],
   [P 0 0, P 1 (-1), P 2 0, P (-1) (-1)],
   [P 0 0, P (-1) 1, P (-2) 0, P (-1) (-1)],
   [P 0 0, P 1 (-1), P (-2) 0, P (-1) (-1)]]

/-- The neighbours of the 120 vertices (checked against the coordinates in `table_lit`). -/
def nb : List (List Nat) :=
  [[24, 25, 26, 27, 32, 33, 34, 35, 40, 41, 42, 43],
   [28, 29, 30, 31, 36, 37, 38, 39, 44, 45, 46, 47],
   [48, 49, 50, 51, 72, 73, 74, 75, 96, 97, 98, 99],
   [52, 53, 54, 55, 76, 77, 78, 79, 100, 101, 102, 103],
   [56, 57, 58, 59, 88, 89, 90, 91, 104, 105, 106, 107],
   [60, 61, 62, 63, 92, 93, 94, 95, 108, 109, 110, 111],
   [64, 65, 66, 67, 80, 81, 82, 83, 112, 113, 114, 115],
   [68, 69, 70, 71, 84, 85, 86, 87, 116, 117, 118, 119],
   [24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112],
   [24, 34, 41, 49, 56, 68, 72, 84, 90, 98, 105, 116],
   [25, 32, 42, 48, 60, 65, 74, 80, 92, 97, 108, 114],
   [25, 34, 43, 49, 60, 69, 74, 84, 94, 99, 109, 118],
   [26, 33, 40, 52, 57, 64, 76, 82, 88, 100, 106, 113],
   [26, 35, 41, 53, 57, 68, 76, 86, 90, 102, 107, 117],
   [27, 33, 42, 52, 61, 65, 78, 82, 92, 101, 110, 115],
   [27, 35, 43, 53, 61, 69, 78, 86, 94, 103, 111, 119],
   [28, 36, 44, 50, 58, 66, 73, 81, 89, 96, 104, 112],
   [28, 38, 45, 51, 58, 70, 73, 85, 91, 98, 105, 116],
   [29, 36, 46, 50, 62, 67, 75, 81, 93, 97, 108, 114],
   [29, 38, 47, 51, 62, 71, 75, 85, 95, 99, 109, 118],
   [30, 37, 44, 54, 59, 66, 77, 83, 89, 100, 106, 113],
   [30, 39, 45, 55, 59, 70, 77, 87, 91, 102, 107, 117],
   [31, 37, 46, 54, 63, 67, 79, 83, 93, 101, 110, 115],
   [31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119],
   [0, 8, 9, 25, 32, 34, 40, 41, 48, 49, 56, 72],
   [0, 10, 11, 24, 32, 34, 42, 43, 48, 49, 60, 74],
   [0, 12, 13, 27, 33, 35, 40, 41, 52, 53, 57, 76],
   [0, 14, 15, 26, 33, 35, 42, 43, 52, 53, 61, 78],
   [1, 16, 17, 29, 36, 38, 44, 45, 50, 51, 58, 73],
   [1, 18, 19, 28, 36, 38, 46, 47, 50, 51, 62, 75],
   [1, 20, 21, 31, 37, 39, 44, 45, 54, 55, 59, 77],
   [1, 22, 23, 30, 37, 39, 46, 47, 54, 55, 63, 79],
   [0, 8, 10, 24, 25, 33, 40, 42, 48, 64, 65, 80],
   [0, 12, 14, 26, 27, 32, 40, 42, 52, 64, 65, 82],
   [0, 9, 11, 24, 25, 35, 41, 43, 49, 68, 69, 84],
   [0, 13, 15, 26, 27, 34, 41, 43, 53, 68, 69, 86],
   [1, 16, 18, 28, 29, 37, 44, 46, 50, 66, 67, 81],
   [1, 20, 22, 30, 31, 36, 44, 46, 54, 66, 67, 83],
   [1, 17, 19, 28, 29, 39, 45, 47, 51, 70, 71, 85],
   [1, 21, 23, 30, 31, 38, 45, 47, 55, 70, 71, 87],
   [0, 8, 12, 24, 26, 32, 33, 41, 56, 57, 64, 88],
   [0, 9, 13, 24, 26, 34, 35, 40, 56, 57, 68, 90],
   [0, 10, 14, 25, 27, 32, 33, 43, 60, 61, 65, 92],
   [0, 11, 15, 25, 27, 34, 35, 42, 60, 61, 69, 94],
   [1, 16, 20, 28, 30, 36, 37, 45, 58, 59, 66, 89],
   [1, 17, 21, 28, 30, 38, 39, 44, 58, 59, 70, 91],
   [1, 18, 22, 29, 31, 36, 37, 47, 62, 63, 67, 93],
   [1, 19, 23, 29, 31, 38, 39, 46, 62, 63, 71, 95],
   [2, 8, 10, 24, 25, 32, 49, 72, 74, 80, 96, 97],
   [2, 9, 11, 24, 25, 34, 48, 72, 74, 84, 98, 99],
   [2, 16, 18, 28, 29, 36, 51, 73, 75, 81, 96, 97],
   [2, 17, 19, 28, 29, 38, 50, 73, 75, 85, 98, 99],
   [3, 12, 14, 26, 27, 33, 53, 76, 78, 82, 100, 101],
   [3, 13, 15, 26, 27, 35, 52, 76, 78, 86, 102, 103],
   [3, 20, 22, 30, 31, 37, 55, 77, 79, 83, 100, 101],
   [3, 21, 23, 30, 31, 39, 54, 77, 79, 87, 102, 103],
   [4, 8, 9, 24, 40, 41, 57, 72, 88, 90, 104, 105],
   [4, 12, 13, 26, 40, 41, 56, 76, 88, 90, 106, 107],
   [4, 16, 17, 28, 44, 45, 59, 73, 89, 91, 104, 105],
   [4, 20, 21, 30, 44, 45, 58, 77, 89, 91, 106, 107],
   [5, 10, 11, 25, 42, 43, 61, 74, 92, 94, 108, 109],
   [5, 14, 15, 27, 42, 43, 60, 78, 92, 94, 110, 111],
   [5, 18, 19, 29, 46, 47, 63, 75, 93, 95, 108, 109],
   [5, 22, 23, 31, 46, 47, 62, 79, 93, 95, 110, 111],
   [6, 8, 12, 32, 33, 40, 65, 80, 82, 88, 112, 113],
   [6, 10, 14, 32, 33, 42, 64, 80, 82, 92, 114, 115],
   [6, 16, 20, 36, 37, 44, 67, 81, 83, 89, 112, 113],
   [6, 18, 22, 36, 37, 46, 66, 81, 83, 93, 114, 115],
   [7, 9, 13, 34, 35, 41, 69, 84, 86, 90, 116, 117],
   [7, 11, 15, 34, 35, 43, 68, 84, 86, 94, 118, 119],
   [7, 17, 21, 38, 39, 45, 71, 85, 87, 91, 116, 117],
   [7, 19, 23, 38, 39, 47, 70, 85, 87, 95, 118, 119],
   [2, 8, 9, 24, 48, 49, 56, 73, 96, 98, 104, 105],
   [2, 16, 17, 28, 50, 51, 58, 72, 96, 98, 104, 105],
   [2, 10, 11, 25, 48, 49, 60, 75, 97, 99, 108, 109],
   [2, 18, 19, 29, 50, 51, 62, 74, 97, 99, 108, 109],
   [3, 12, 13, 26, 52, 53, 57, 77, 100, 102, 106, 107],
   [3, 20, 21, 30, 54, 55, 59, 76, 100, 102, 106, 107],
   [3, 14, 15, 27, 52, 53, 61, 79, 101, 103, 110, 111],
   [3, 22, 23, 31, 54, 55, 63, 78, 101, 103, 110, 111],
   [6, 8, 10, 32, 48, 64, 65, 81, 96, 97, 112, 114],
   [6, 16, 18, 36, 50, 66, 67, 80, 96, 97, 112, 114],
   [6, 12, 14, 33, 52, 64, 65, 83, 100, 101, 113, 115],
   [6, 20, 22, 37, 54, 66, 67, 82, 100, 101, 113, 115],
   [7, 9, 11, 34, 49, 68, 69, 85, 98, 99, 116, 118],
   [7, 17, 19, 38, 51, 70, 71, 84, 98, 99, 116, 118],
   [7, 13, 15, 35, 53, 68, 69, 87, 102, 103, 117, 119],
   [7, 21, 23, 39, 55, 70, 71, 86, 102, 103, 117, 119],
   [4, 8, 12, 40, 56, 57, 64, 89, 104, 106, 112, 113],
   [4, 16, 20, 44, 58, 59, 66, 88, 104, 106, 112, 113],
   [4, 9, 13, 41, 56, 57, 68, 91, 105, 107, 116, 117],
   [4, 17, 21, 45, 58, 59, 70, 90, 105, 107, 116, 117],
   [5, 10, 14, 42, 60, 61, 65, 93, 108, 110, 114, 115],
   [5, 18, 22, 46, 62, 63, 67, 92, 108, 110, 114, 115],
   [5, 11, 15, 43, 60, 61, 69, 95, 109, 111, 118, 119],
   [5, 19, 23, 47, 62, 63, 71, 94, 109, 111, 118, 119],
   [2, 8, 16, 48, 50, 72, 73, 80, 81, 97, 104, 112],
   [2, 10, 18, 48, 50, 74, 75, 80, 81, 96, 108, 114],
   [2, 9, 17, 49, 51, 72, 73, 84, 85, 99, 105, 116],
   [2, 11, 19, 49, 51, 74, 75, 84, 85, 98, 109, 118],
   [3, 12, 20, 52, 54, 76, 77, 82, 83, 101, 106, 113],
   [3, 14, 22, 52, 54, 78, 79, 82, 83, 100, 110, 115],
   [3, 13, 21, 53, 55, 76, 77, 86, 87, 103, 107, 117],
   [3, 15, 23, 53, 55, 78, 79, 86, 87, 102, 111, 119],
   [4, 8, 16, 56, 58, 72, 73, 88, 89, 96, 105, 112],
   [4, 9, 17, 56, 58, 72, 73, 90, 91, 98, 104, 116],
   [4, 12, 20, 57, 59, 76, 77, 88, 89, 100, 107, 113],
   [4, 13, 21, 57, 59, 76, 77, 90, 91, 102, 106, 117],
   [5, 10, 18, 60, 62, 74, 75, 92, 93, 97, 109, 114],
   [5, 11, 19, 60, 62, 74, 75, 94, 95, 99, 108, 118],
   [5, 14, 22, 61, 63, 78, 79, 92, 93, 101, 111, 115],
   [5, 15, 23, 61, 63, 78, 79, 94, 95, 103, 110, 119],
   [6, 8, 16, 64, 66, 80, 81, 88, 89, 96, 104, 113],
   [6, 12, 20, 64, 66, 82, 83, 88, 89, 100, 106, 112],
   [6, 10, 18, 65, 67, 80, 81, 92, 93, 97, 108, 115],
   [6, 14, 22, 65, 67, 82, 83, 92, 93, 101, 110, 114],
   [7, 9, 17, 68, 70, 84, 85, 90, 91, 98, 105, 117],
   [7, 13, 21, 68, 70, 86, 87, 90, 91, 102, 107, 116],
   [7, 11, 19, 69, 71, 84, 85, 94, 95, 99, 109, 119],
   [7, 15, 23, 69, 71, 86, 87, 94, 95, 103, 111, 118]]

theorem verts_eq : verts = vertsLit := by decide +kernel

/-- There are 120 different vertices, each of norm 1. -/
theorem card_verts : verts.length = 120 ∧ verts.Nodup ∧ ∀ v ∈ verts, dot v v = (16, 0) := by
  rw [verts_eq]
  decide +kernel

/-! ## The graph -/

/-- Adjacency of the vertices with the numbers `i` and `j`: the inner product is `(4 + 4 √5)/16`. -/
def adjB (i j : Nat) : Bool := decide (dot (verts.getD i []) (verts.getD j []) = (4, 4))

theorem adjB_comm (i j : Nat) : adjB i j = adjB j i := by
  unfold adjB
  rw [dot_comm]

/-- The table: `nb[i]` is the list of the neighbours of `i`. -/
def adjT (i j : Nat) : Bool := (nb.getD i []).contains j

theorem table_lit : ∀ i j : Fin 120,
    decide (dot (vertsLit.getD i.val []) (vertsLit.getD j.val []) = (4, 4)) = adjT i.val j.val := by
  decide +kernel

theorem adjB_eq (i j : Fin 120) : adjB i.val j.val = adjT i.val j.val := by
  unfold adjB
  rw [verts_eq]
  exact table_lit i j

theorem adjT_irrefl : ∀ i : Fin 120, adjT i.val i.val = false := by decide +kernel

/-- The graph `Γ` of Section 2. -/
def Γ : SimpleGraph (Fin 120) where
  Adj i j := adjB i.val j.val = true
  symm := ⟨fun i j h => (adjB_comm j.val i.val).trans h⟩
  loopless := ⟨fun i h => by
    have h1 : adjB i.val i.val = true := h
    rw [adjB_eq, adjT_irrefl] at h1
    exact Bool.false_ne_true h1⟩

instance : DecidableRel Γ.Adj :=
  fun i j => inferInstanceAs (Decidable (adjB i.val j.val = true))

theorem adj_iff (i j : Fin 120) : Γ.Adj i j ↔ adjT i.val j.val = true := by
  show adjB i.val j.val = true ↔ _
  rw [adjB_eq]

theorem adj_iff_mem (i j : Fin 120) : Γ.Adj i j ↔ j.val ∈ nb.getD i.val [] := by
  rw [adj_iff]
  unfold adjT
  exact List.contains_iff_mem

theorem nb_spec : ∀ i : Fin 120, (nb.getD i.val []).length = 12 ∧ (nb.getD i.val []).Nodup ∧
    ∀ w ∈ nb.getD i.val [], w < 120 := by
  decide +kernel

/-- The number of vertices with a property that is given by a list of numbers. -/
theorem card_filter_of_list (P : Fin 120 → Prop) [DecidablePred P] (L : List Nat) (hnd : L.Nodup)
    (hlt : ∀ x ∈ L, x < 120) (h : ∀ t : Fin 120, P t ↔ t.val ∈ L) :
    (Finset.univ.filter P).card = L.length := by
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (h t).mp ht
  · intro hx
    exact ⟨⟨x, hlt x hx⟩, (h _).mpr hx, rfl⟩

/-- Every vertex has twelve neighbours. -/
theorem Γ_regular (p : Fin 120) : (Finset.univ.filter (fun w => Γ.Adj p w)).card = 12 := by
  obtain ⟨h12, hnd, hlt⟩ := nb_spec p
  rw [card_filter_of_list (fun w => Γ.Adj p w) (nb.getD p.val []) hnd hlt
    (fun t => adj_iff_mem p t), h12]

/-! ## (F1) and (F2) -/

/-- The common neighbours of `a` and `c`, from the table. -/
def commonL (a c : Nat) : List Nat := (nb.getD a []).filter (fun w => adjT c w)

theorem mem_commonL (a c t : Fin 120) : t.val ∈ commonL a.val c.val ↔ (Γ.Adj a t ∧ Γ.Adj c t) := by
  unfold commonL
  rw [List.mem_filter]
  exact and_congr (adj_iff_mem a t).symm (adj_iff c t).symm

theorem commonL_nodup (a : Fin 120) (c : Nat) : (commonL a.val c).Nodup :=
  (nb_spec a).2.1.filter _

theorem commonL_lt (a : Fin 120) (c : Nat) : ∀ x ∈ commonL a.val c, x < 120 := by
  intro x hx
  unfold commonL at hx
  exact (nb_spec a).2.2 x (List.mem_filter.mp hx).1

/-- For adjacent `a`, `c`: five common neighbours, each adjacent to two of them. -/
def c5Check (a c : Nat) : Bool :=
  (commonL a c).length == 5 &&
    (commonL a c).all (fun w => ((commonL a c).filter (fun x => adjT w x)).length == 2)

theorem c5_all : ∀ a : Fin 120, ∀ c ∈ nb.getD a.val [], c5Check a.val c = true := by
  decide +kernel

/-- **(F2), second sentence.** Two adjacent cells have exactly five common neighbours, and each of
these is adjacent to exactly two of the five. (A graph with five vertices, each of degree 2, is a
circuit of length 5.) -/
theorem common_circuit (a c : Fin 120) (hac : Γ.Adj a c) :
    (Finset.univ.filter (fun w => Γ.Adj a w ∧ Γ.Adj c w)).card = 5 ∧
    ∀ w, Γ.Adj a w → Γ.Adj c w →
      (Finset.univ.filter (fun x => (Γ.Adj a x ∧ Γ.Adj c x) ∧ Γ.Adj w x)).card = 2 := by
  have h := c5_all a c.val ((adj_iff_mem a c).mp hac)
  unfold c5Check at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h5, h2⟩ := h
  have h5' : (commonL a.val c.val).length = 5 := beq_iff_eq.mp h5
  constructor
  · rw [card_filter_of_list (fun w => Γ.Adj a w ∧ Γ.Adj c w) (commonL a.val c.val)
      (commonL_nodup a c.val) (commonL_lt a c.val) (fun t => (mem_commonL a c t).symm), h5']
  · intro w haw hcw
    have hw := h2 w.val ((mem_commonL a c w).mpr ⟨haw, hcw⟩)
    have hw' : ((commonL a.val c.val).filter (fun x => adjT w.val x)).length = 2 :=
      beq_iff_eq.mp hw
    have hiff : ∀ t : Fin 120, ((Γ.Adj a t ∧ Γ.Adj c t) ∧ Γ.Adj w t) ↔
        t.val ∈ (commonL a.val c.val).filter (fun x => adjT w.val x) := by
      intro t
      rw [List.mem_filter, mem_commonL]
      exact and_congr_right' (adj_iff w t)
    rw [card_filter_of_list (fun x => (Γ.Adj a x ∧ Γ.Adj c x) ∧ Γ.Adj w x)
      ((commonL a.val c.val).filter (fun x => adjT w.val x))
      ((commonL_nodup a c.val).filter _)
      (fun x hx => commonL_lt a c.val x (List.mem_filter.mp hx).1) hiff, hw']

/-- **A consequence of (F2), first sentence.** Among the twelve neighbours of a cell `p`, each is
adjacent to exactly five. -/
theorem link_degree (p u : Fin 120) (hpu : Γ.Adj p u) :
    (Finset.univ.filter (fun w => Γ.Adj p w ∧ Γ.Adj u w)).card = 5 :=
  (common_circuit p u hpu).1

/-- For a triangle `a b c`: the common neighbours of the three, from the table. -/
def common3 (a b c : Nat) : List Nat := (commonL a b).filter (fun w => adjT c w)

/-- For a triangle: two common neighbours, not adjacent. -/
def triCheck (a b c : Nat) : Bool :=
  (common3 a b c).length == 2 &&
    (common3 a b c).all (fun d => (common3 a b c).all (fun e => !adjT d e))

theorem tri_all : ∀ a : Fin 120, ∀ b ∈ nb.getD a.val [], ∀ c ∈ commonL a.val b,
    triCheck a.val b c = true := by
  decide +kernel

theorem mem_common3 (a b c t : Fin 120) :
    t.val ∈ common3 a.val b.val c.val ↔ ((Γ.Adj a t ∧ Γ.Adj b t) ∧ Γ.Adj c t) := by
  unfold common3
  rw [List.mem_filter, mem_commonL]
  exact and_congr_right' (adj_iff c t).symm

theorem tri_check (a b c : Fin 120) (hab : Γ.Adj a b) (hac : Γ.Adj a c) (hbc : Γ.Adj b c) :
    triCheck a.val b.val c.val = true :=
  tri_all a b.val ((adj_iff_mem a b).mp hab) c.val ((mem_commonL a b c).mpr ⟨hac, hbc⟩)

/-- **(F1), last sentence.** Every triangle lies in exactly two cliques of four vertices: its three
vertices have exactly two common neighbours. -/
theorem triangle_two (a b c : Fin 120) (hab : Γ.Adj a b) (hac : Γ.Adj a c) (hbc : Γ.Adj b c) :
    (Finset.univ.filter (fun d => (Γ.Adj a d ∧ Γ.Adj b d) ∧ Γ.Adj c d)).card = 2 := by
  have h := tri_check a b c hab hac hbc
  unfold triCheck at h
  rw [Bool.and_eq_true] at h
  have h2 : (common3 a.val b.val c.val).length = 2 := beq_iff_eq.mp h.1
  have hnd : (common3 a.val b.val c.val).Nodup := (commonL_nodup a b.val).filter _
  have hlt : ∀ x ∈ common3 a.val b.val c.val, x < 120 := by
    intro x hx
    unfold common3 at hx
    exact commonL_lt a b.val x (List.mem_filter.mp hx).1
  rw [card_filter_of_list (fun d => (Γ.Adj a d ∧ Γ.Adj b d) ∧ Γ.Adj c d) (common3 a.val b.val c.val)
    hnd hlt (fun t => (mem_common3 a b c t).symm), h2]

/-- **(F1), no clique of five vertices.** Two common neighbours of the vertices of a triangle are
not adjacent. -/
theorem no_five_clique (a b c d e : Fin 120) (hab : Γ.Adj a b) (hac : Γ.Adj a c) (hbc : Γ.Adj b c)
    (had : Γ.Adj a d) (hbd : Γ.Adj b d) (hcd : Γ.Adj c d)
    (hae : Γ.Adj a e) (hbe : Γ.Adj b e) (hce : Γ.Adj c e) : ¬ Γ.Adj d e := by
  have h := tri_check a b c hab hac hbc
  unfold triCheck at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hd := h.2 d.val ((mem_common3 a b c d).mpr ⟨⟨had, hbd⟩, hcd⟩)
  rw [List.all_eq_true] at hd
  have he := hd e.val ((mem_common3 a b c e).mpr ⟨⟨hae, hbe⟩, hce⟩)
  intro hde
  rw [(adj_iff d e).mp hde] at he
  exact Bool.false_ne_true he

/-! ## The two properties used in the box case -/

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

/-- The paragraph "Box" of the proof of Theorem 6.2 for a graph with the two properties `hico`
and `hfive` (the same theorem as `Icosahedron.no_box`). -/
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

end Box

/-- No circuit `w x y z` in the list `C`. -/
def sqCheckC (C : List Nat) : Bool :=
  C.all fun w => C.all fun x => !adjT w x || C.all fun y => (!adjT x y || y == w) ||
    C.all fun z => !(adjT y z && adjT z w) || z == x

theorem sq_all : ∀ a : Fin 120, ∀ c ∈ nb.getD a.val [], sqCheckC (commonL a.val c) = true := by
  decide +kernel

/-- **(F2), second sentence, as used in Theorem 6.2.** The common neighbours of two adjacent cells
contain no circuit of length 4. -/
theorem no_square (a c : Fin 120) (hac : Γ.Adj a c) : ¬ HasSquare Γ a c := by
  rintro ⟨w, x, y, z, ⟨haw, hcw, hax, hcx, hay, hcy, haz, hcz⟩, hwy, hxz, hwx, hxy, hyz, hzw⟩
  have h := sq_all a c.val ((adj_iff_mem a c).mp hac)
  unfold sqCheckC at h
  rw [List.all_eq_true] at h
  have h1 := h w.val ((mem_commonL a c w).mpr ⟨haw, hcw⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 x.val ((mem_commonL a c x).mpr ⟨hax, hcx⟩)
  rw [(adj_iff w x).mp hwx] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 y.val ((mem_commonL a c y).mpr ⟨hay, hcy⟩)
  have hyw : (y.val == w.val) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun e => hwy (Fin.ext e).symm
  rw [(adj_iff x y).mp hxy, hyw] at h3
  simp only [Bool.not_true, Bool.false_or] at h3
  rw [List.all_eq_true] at h3
  have h4 := h3 z.val ((mem_commonL a c z).mpr ⟨haz, hcz⟩)
  have hzx : (z.val == x.val) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun e => hxz (Fin.ext e).symm
  rw [(adj_iff y z).mp hyz, (adj_iff z w).mp hzw, hzx] at h4
  exact Bool.false_ne_true h4

/-- Among the neighbours of `p`: two common neighbours of two non-adjacent vertices are adjacent. -/
def icoCheck (p : Nat) : Bool :=
  (nb.getD p []).all fun u => (nb.getD p []).all fun v => (u == v || adjT u v) ||
    (((nb.getD p []).filter fun x => adjT u x && adjT v x).all fun x =>
      ((nb.getD p []).filter fun x => adjT u x && adjT v x).all fun y => x == y || adjT x y)

theorem ico_all : ∀ p : Fin 120, icoCheck p.val = true := by
  decide +kernel

/-- **(F2), first sentence, as used in Theorem 6.2.** Among the neighbours of a cell `p`, two
different common neighbours `x, y` of two different non-adjacent cells `u, v` are adjacent. (In the
graph of the icosahedron two non-adjacent vertices have no common neighbour or two adjacent ones.) -/
theorem link_property (p u v x y : Fin 120) (hpu : Γ.Adj p u) (hpv : Γ.Adj p v) (hpx : Γ.Adj p x)
    (hpy : Γ.Adj p y) (huv : u ≠ v) (hn : ¬ Γ.Adj u v) (hux : Γ.Adj u x) (hvx : Γ.Adj v x)
    (huy : Γ.Adj u y) (hvy : Γ.Adj v y) (hxy : x ≠ y) : Γ.Adj x y := by
  have h := ico_all p
  unfold icoCheck at h
  rw [List.all_eq_true] at h
  have h1 := h u.val ((adj_iff_mem p u).mp hpu)
  rw [List.all_eq_true] at h1
  have h2 := h1 v.val ((adj_iff_mem p v).mp hpv)
  have huv' : (u.val == v.val) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun e => huv (Fin.ext e)
  have hn' : adjT u.val v.val = false := by
    rw [Bool.eq_false_iff]
    exact fun e => hn ((adj_iff u v).mpr e)
  rw [huv', hn'] at h2
  simp only [Bool.or_false, Bool.false_or] at h2
  rw [List.all_eq_true] at h2
  have hmem : ∀ t : Fin 120, Γ.Adj p t → Γ.Adj u t → Γ.Adj v t →
      t.val ∈ (nb.getD p.val []).filter fun x => adjT u.val x && adjT v.val x := by
    intro t h1 h2 h3
    rw [List.mem_filter, Bool.and_eq_true]
    exact ⟨(adj_iff_mem p t).mp h1, (adj_iff u t).mp h2, (adj_iff v t).mp h3⟩
  have h3 := h2 x.val (hmem x hpx hux hvx)
  rw [List.all_eq_true] at h3
  have h4 := h3 y.val (hmem y hpy huy hvy)
  have hxy' : (x.val == y.val) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun e => hxy (Fin.ext e)
  rw [hxy', Bool.false_or] at h4
  exact (adj_iff x y).mpr h4

/-- **Theorem 6.2, paragraph "Box", for the graph `Γ` of the 600-cell.** There are no six cells
`p, q, a, b, c, d` such that `p` and `q` are adjacent to each of `a, b, c, d` and `a b c d` is a
circuit. So no box has a filling. -/
theorem Γ_no_box : ¬ HasBox Γ :=
  no_box Γ link_property no_square

end Cell600

#print axioms Cell600.mul_spec
#print axioms Cell600.evenPerms_spec
#print axioms Cell600.card_verts
#print axioms Cell600.Γ_regular
#print axioms Cell600.triangle_two
#print axioms Cell600.no_five_clique
#print axioms Cell600.common_circuit
#print axioms Cell600.link_degree
#print axioms Cell600.no_square
#print axioms Cell600.link_property
#print axioms Cell600.no_box
#print axioms Cell600.Γ_no_box
