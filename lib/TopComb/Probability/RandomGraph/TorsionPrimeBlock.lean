module

public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fintype.Fin

/-!
# Triangles and edges whose boundary block has a prescribed determinant

For every `ℓ ≥ 1` there are equally many triangles and edges on a finite vertex set such that the
block of the boundary matrix with these edges as rows and these triangles as columns has determinant
`ℓ` or `-ℓ` (`exists_triangles_det`).

The triangles form a strip that winds `ℓ` times around the triangle with the vertices `0, 1, 2`. If
`a j = j mod 3` and `u j` are further vertices, for `0 ≤ j < 3 ℓ`, then the strip consists of the
triangles `{a j, a (j+1), u j}` and `{a (j+1), u j, u (j+1)}` in alternating order. The rows are the
edges between consecutive triangles of the strip and the edge `{0, 1}`. Up to the signs of the
columns, the row of the edge between two consecutive triangles is the difference of two unit
vectors, and the row of `{0, 1}` has `ℓ` entries equal to one and no other nonzero entry.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.LinialMeshulam

/-- A square matrix whose rows, except for the last one, are the differences of consecutive unit
vectors has as determinant the sum of the entries of the last row. -/
theorem det_consecutive_differences {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hB : ∀ (i : Fin n) j, B i.castSucc j =
      (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0)) :
    B.det = ∑ j, B (Fin.last n) j := by
  have h1 := Matrix.det_updateCol_sum B 0 fun _ => 1
  rw [one_smul] at h1
  rw [← h1, Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last n)]
  · have h2 : ((B.updateCol 0 fun k => ∑ i, (1 : ℤ) • B k i).submatrix (Fin.last n).succAbove
        Fin.succ).det = (-1) ^ n := by
      rw [Matrix.det_of_isLowerTriangular]
      · rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤ)), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        intro i _
        rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero _), Fin.succAbove_last,
          hB, ite_eq_right, ite_eq_left rfl]
        · rfl
        · intro h
          have := congrArg Fin.val h
          simp at this
      · intro i j hij
        have hij' : i < j := hij
        rw [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero _), Fin.succAbove_last,
          hB, ite_eq_right, ite_eq_right, sub_zero]
        · intro h
          have := Fin.succ_injective _ h
          exact hij'.ne this.symm
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_castSucc] at this
          have := Fin.lt_def.1 hij'
          omega
    rw [h2, Matrix.updateCol_self]
    simp only [one_smul, Fin.val_last]
    rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Matrix.updateCol_self]
    simp only [one_smul, hB, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ite_true,
      sub_self, mul_zero, zero_mul]
  · exact fun h => (h (mem_univ _)).elim

section Triangle

variable {V : Type*} [LinearOrder V]

/-- The coefficients of the boundary of a triangle. -/
theorem bdFace_triangle {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (s : Finset V) :
    bdFace ℤ {p, q, r} s =
      (if {q, r} = s then (if q < p then -1 else 1) * (if r < p then -1 else 1) else 0) +
      (if {p, r} = s then (if p < q then -1 else 1) * (if r < q then -1 else 1) else 0) +
      (if {p, q} = s then (if p < r then -1 else 1) * (if q < r then -1 else 1) else 0) := by
  have h1 : ({p, q, r} : Finset V).erase p = {q, r} := by
    rw [Finset.erase_insert (by simp [hpq, hpr])]
  have h2 : ({p, q, r} : Finset V).erase q = {p, r} := by
    rw [Finset.erase_insert_of_ne hpq, Finset.erase_insert (by simp [hqr])]
  have h3 : ({p, q, r} : Finset V).erase r = {p, q} := by
    rw [Finset.erase_insert_of_ne hpr, Finset.erase_insert_of_ne hqr]
    simp
  have hs (x y : V) (hxy : x ≠ y) (v : V) : ((-1 : ℤ)) ^ #(({x, y} : Finset V).filter (· < v)) =
      (if x < v then -1 else 1) * (if y < v then -1 else 1) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [hxy]
  have h4 (v x y : V) (hv : ({p, q, r} : Finset V) = {v, x, y}) (hxy : x ≠ y) :
      sgn ℤ {p, q, r} v = (if x < v then -1 else 1) * (if y < v then -1 else 1) := by
    rw [sgn, pos, hv, Finset.filter_insert, ite_eq_right (lt_irrefl v), hs x y hxy]
  rw [bdFace_apply, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]),
    Finset.sum_singleton, h1, h2, h3, h4 p q r rfl hqr,
    h4 q p r (by ext x; simp only [mem_insert, mem_singleton]; tauto) hpr,
    h4 r p q (by ext x; simp only [mem_insert, mem_singleton]; tauto) hpq, add_assoc]

theorem pair_eq_pair_iff_of_lt {a u b w : V} (hau : a < u) (hbw : b < w) :
    ({a, u} : Finset V) = {b, w} ↔ a = b ∧ u = w := by
  constructor
  · intro h
    have h1 := Finset.ext_iff.1 h
    have ha := (h1 a).1 (by simp)
    have hu := (h1 u).1 (by simp)
    have hb := (h1 b).2 (by simp)
    simp only [mem_insert, mem_singleton] at ha hu hb
    rcases ha with rfl | rfl
    · rcases hu with rfl | rfl
      · exact (hau.ne rfl).elim
      · exact ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact (hbw.ne rfl).elim
      · exact (hau.not_gt hbw).elim
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The boundary of a triangle `{a, b, u}` in which `u` is the largest vertex. -/
theorem bdFace_triangle_of_lt_last {a b u : V} (hab : a ≠ b) (hau : a < u) (hbu : b < u)
    (s : Finset V) :
    bdFace ℤ {a, b, u} s = (if {b, u} = s then (if b < a then -1 else 1) else 0) +
      (if {a, u} = s then (if a < b then -1 else 1) else 0) + (if {a, b} = s then 1 else 0) := by
  rw [bdFace_triangle hab hau.ne hbu.ne]
  simp only [hau, hbu, hau.not_gt, hbu.not_gt, ite_true, ite_false, mul_one, neg_mul_neg]

/-- The boundary of a triangle `{a, u, v}` with `a < u < v`. -/
theorem bdFace_triangle_of_lt {a u v : V} (hau : a < u) (huv : u < v) (s : Finset V) :
    bdFace ℤ {a, u, v} s = (if {u, v} = s then 1 else 0) +
      (if {a, v} = s then -1 else 0) + (if {a, u} = s then 1 else 0) := by
  have hav := hau.trans huv
  rw [bdFace_triangle hau.ne hav.ne huv.ne]
  simp only [hau, hav, huv, hau.not_gt, hav.not_gt, huv.not_gt, ite_true, ite_false, mul_one,
    neg_mul_neg]

end Triangle

section Strip

variable (m : ℕ)

/-- The vertex `j mod 3` of the central triangle. -/
def stripA (j : ℕ) : Fin (3 * m + 6) := ⟨j % 3, by omega⟩

/-- The outer vertices of the strip, for `0 ≤ j ≤ 3 m + 2`. -/
def stripU (j : ℕ) : Fin (3 * m + 6) := ⟨3 + j % (3 * m + 3), by
  have := Nat.mod_lt j (by omega : 0 < 3 * m + 3); omega⟩

theorem stripA_val (j : ℕ) : (stripA m j).val = j % 3 := rfl

theorem stripU_val {j : ℕ} (h : j < 3 * m + 3) : (stripU m j).val = 3 + j := by
  change 3 + j % (3 * m + 3) = 3 + j
  rw [Nat.mod_eq_of_lt h]

/-- The triangles of the strip. -/
def stripTriangle (i : ℕ) : Finset (Fin (3 * m + 6)) :=
  if i % 2 = 0 then {stripA m (i / 2), stripA m (i / 2 + 1), stripU m (i / 2)}
  else {stripA m (i / 2 + 1), stripU m (i / 2), stripU m (i / 2 + 1)}

/-- The edges between consecutive triangles of the strip, and the edge `{0, 1}`. -/
def stripEdge (i : ℕ) : Finset (Fin (3 * m + 6)) :=
  if i < 6 * m + 4 then {stripA m (i / 2 + 1), stripU m ((i + 1) / 2)}
  else {stripA m 0, stripA m 1}

/-- The signs of the columns. -/
def stripSign (i : ℕ) : ℤ := if i % 2 = 0 then (if i / 2 % 3 = 2 then -1 else 1) else -1

theorem stripSign_sq (i : ℕ) : stripSign i * stripSign i = 1 := by
  unfold stripSign; split_ifs <;> norm_num

variable {m}

theorem card_stripTriangle {i : ℕ} (hi : i < 6 * m + 5) : #(stripTriangle m i) = 3 := by
  rw [stripTriangle]
  have h1 : (stripU m (i / 2)).val = 3 + i / 2 := stripU_val m (by omega)
  split_ifs with h
  · rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simp only [ne_eq, Fin.ext_iff, stripA_val, h1] <;> omega
  · have h2 : (stripU m (i / 2 + 1)).val = 3 + (i / 2 + 1) := stripU_val m (by omega)
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> simp only [ne_eq, Fin.ext_iff, stripA_val, h1, h2] <;>
      omega

theorem card_stripEdge (i : ℕ) : #(stripEdge m i) = 2 := by
  rw [stripEdge]
  split_ifs with h
  · have h1 : (stripU m ((i + 1) / 2)).val = 3 + (i + 1) / 2 := stripU_val m (by omega)
    refine Finset.card_pair ?_
    simp only [ne_eq, Fin.ext_iff, stripA_val, h1]
    omega
  · refine Finset.card_pair ?_
    simp [Fin.ext_iff, stripA_val]

/-- The rows of the edges between consecutive triangles. -/
theorem bdFace_strip {i r : ℕ} (hi : i < 6 * m + 5) (hr : r < 6 * m + 4) :
    bdFace ℤ (stripTriangle m i) (stripEdge m r) =
      ((if i = r then 1 else 0) - (if i = r + 1 then 1 else 0)) * stripSign i := by
  have h1 : (stripU m (i / 2)).val = 3 + i / 2 := stripU_val m (by omega)
  have h3 : (stripU m ((r + 1) / 2)).val = 3 + (r + 1) / 2 := stripU_val m (by omega)
  have hAU (j k : ℕ) : stripA m j < stripU m k := by
    rw [Fin.lt_def, stripA_val, stripU]
    dsimp only
    omega
  rw [stripTriangle, stripEdge, ite_eq_left hr, stripSign]
  by_cases h : i % 2 = 0
  · have hne : stripA m (i / 2) ≠ stripA m (i / 2 + 1) := by
      rw [ne_eq, Fin.ext_iff, stripA_val, stripA_val]; omega
    have h0 : ({stripA m (i / 2), stripA m (i / 2 + 1)} : Finset (Fin (3 * m + 6))) ≠
        {stripA m (r / 2 + 1), stripU m ((r + 1) / 2)} := by
      intro h4
      have h5 := (Finset.ext_iff.1 h4 (stripU m ((r + 1) / 2))).2 (by simp)
      simp only [mem_insert, mem_singleton] at h5
      exact h5.elim (hAU _ _).ne' (hAU _ _).ne'
    rw [ite_eq_left h, ite_eq_left h, bdFace_triangle_of_lt_last hne (hAU _ _) (hAU _ _),
      ite_eq_right h0, add_zero]
    simp only [pair_eq_pair_iff_of_lt (hAU _ _) (hAU _ _), Fin.ext_iff, Fin.lt_def, stripA_val,
      h1, h3]
    by_cases h5 : i = r
    · subst h5
      rw [ite_eq_left (by omega), ite_eq_right (c := _ ∧ _) (by omega), ite_eq_left rfl,
        ite_eq_right (c := i = i + 1) (by omega)]
      split_ifs <;> omega
    · by_cases h6 : i = r + 1
      · subst h6
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h5, ite_eq_left rfl]
        split_ifs <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h5, ite_eq_right h6]
        norm_num
  · have h2 : (stripU m (i / 2 + 1)).val = 3 + (i / 2 + 1) := stripU_val m (by omega)
    have hUU : stripU m (i / 2) < stripU m (i / 2 + 1) := by rw [Fin.lt_def, h1, h2]; omega
    rw [ite_eq_right h, ite_eq_right h, bdFace_triangle_of_lt (hAU _ _) hUU]
    simp only [pair_eq_pair_iff_of_lt (hAU _ _) (hAU _ _), pair_eq_pair_iff_of_lt hUU (hAU _ _),
      Fin.ext_iff, stripA_val, h1, h2, h3]
    by_cases h5 : i = r
    · subst h5
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left rfl, ite_eq_right (by omega)]
      norm_num
    · by_cases h6 : i = r + 1
      · subst h6
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right h5, ite_eq_left rfl]
        norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right h5, ite_eq_right h6]
        norm_num

/-- The row of the edge `{0, 1}`. -/
theorem bdFace_strip_last {i : ℕ} (hi : i < 6 * m + 5) :
    bdFace ℤ (stripTriangle m i) (stripEdge m (6 * m + 4)) =
      (if i % 6 = 0 then 1 else 0) * stripSign i := by
  have hAU (j k : ℕ) : stripA m j < stripU m k := by
    rw [Fin.lt_def, stripA_val, stripU]
    dsimp only
    omega
  have hU (x : Fin (3 * m + 6)) (k : ℕ) :
      ({x, stripU m k} : Finset (Fin (3 * m + 6))) ≠ {stripA m 0, stripA m 1} := by
    intro h4
    have h5 := (Finset.ext_iff.1 h4 (stripU m k)).1 (by simp)
    simp only [mem_insert, mem_singleton] at h5
    exact h5.elim (hAU _ _).ne' (hAU _ _).ne'
  rw [stripTriangle, stripEdge, ite_eq_right (lt_irrefl _), stripSign]
  by_cases h : i % 2 = 0
  · have hne : stripA m (i / 2) ≠ stripA m (i / 2 + 1) := by
      rw [ne_eq, Fin.ext_iff, stripA_val, stripA_val]; omega
    rw [ite_eq_left h, ite_eq_left h, bdFace_triangle_of_lt_last hne (hAU _ _) (hAU _ _),
      ite_eq_right (hU _ _), ite_eq_right (hU _ _), zero_add, zero_add]
    have h01 : stripA m 0 < stripA m 1 := by rw [Fin.lt_def, stripA_val, stripA_val]; omega
    by_cases h5 : i % 6 = 0
    · have e0 : stripA m (i / 2) = stripA m 0 := by
        rw [Fin.ext_iff, stripA_val, stripA_val]; omega
      have e1 : stripA m (i / 2 + 1) = stripA m 1 := by
        rw [Fin.ext_iff, stripA_val, stripA_val]; omega
      rw [e0, e1, ite_eq_left rfl, ite_eq_left h5, ite_eq_right (by omega), one_mul]
    · have h6 : ({stripA m (i / 2), stripA m (i / 2 + 1)} : Finset (Fin (3 * m + 6))) ≠
          {stripA m 0, stripA m 1} := by
        intro h4
        have h7 := (Finset.ext_iff.1 h4 (stripA m 0)).2 (by simp)
        have h8 := (Finset.ext_iff.1 h4 (stripA m 1)).2 (by simp)
        simp only [mem_insert, mem_singleton, Fin.ext_iff, stripA_val] at h7 h8
        omega
      rw [ite_eq_right h6, ite_eq_right h5, zero_mul]
  · have h1 : (stripU m (i / 2)).val = 3 + i / 2 := stripU_val m (by omega)
    have h2 : (stripU m (i / 2 + 1)).val = 3 + (i / 2 + 1) := stripU_val m (by omega)
    have hUU : stripU m (i / 2) < stripU m (i / 2 + 1) := by rw [Fin.lt_def, h1, h2]; omega
    rw [ite_eq_right h, ite_eq_right h, bdFace_triangle_of_lt (hAU _ _) hUU,
      ite_eq_right (hU _ _), ite_eq_right (hU _ _), ite_eq_right (hU _ _),
      ite_eq_right (by omega)]
    norm_num

theorem sum_strip_last (m : ℕ) :
    ∑ i ∈ range (6 * m + 5), (if i % 6 = 0 then (1 : ℤ) else 0) = m + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h (j : ℕ) (hj : j < 6) : (6 * m + 5 + j) % 6 = (5 + j) % 6 := by omega
    rw [show 6 * (m + 1) + 5 = 6 * m + 5 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    simp only [Finset.sum_range_succ, ih]
    have h0 : (6 * m + 5) % 6 ≠ 0 := by omega
    have h1 : (6 * m + 5 + 1) % 6 = 0 := by omega
    have h2 : (6 * m + 5 + 1 + 1) % 6 ≠ 0 := by omega
    have h3 : (6 * m + 5 + 1 + 1 + 1) % 6 ≠ 0 := by omega
    have h4 : (6 * m + 5 + 1 + 1 + 1 + 1) % 6 ≠ 0 := by omega
    have h5 : (6 * m + 5 + 1 + 1 + 1 + 1 + 1) % 6 ≠ 0 := by omega
    rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
      ite_eq_right h5]
    push_cast
    ring

/-- The block of the strip has determinant `± (m + 1)`. -/
theorem det_strip (m : ℕ) :
    (Matrix.of fun i j : Fin (6 * m + 4 + 1) =>
      bdFace ℤ (stripTriangle m j) (stripEdge m i)).det.natAbs = m + 1 := by
  let B : Matrix (Fin (6 * m + 4 + 1)) (Fin (6 * m + 4 + 1)) ℤ := Matrix.of fun i j =>
    if i.val < 6 * m + 4 then
      (if j.val = i.val then 1 else 0) - (if j.val = i.val + 1 then 1 else 0)
    else if j.val % 6 = 0 then 1 else 0
  have h1 : (Matrix.of fun i j : Fin (6 * m + 4 + 1) =>
      bdFace ℤ (stripTriangle m j) (stripEdge m i)) =
      B * Matrix.diagonal fun j => stripSign j.val := by
    ext i j
    rw [Matrix.mul_diagonal]
    change bdFace ℤ (stripTriangle m j) (stripEdge m i) = (if i.val < 6 * m + 4 then _ else _) * _
    by_cases hi : i.val < 6 * m + 4
    · rw [ite_eq_left hi]
      exact bdFace_strip j.isLt hi
    · have hi' : i.val = 6 * m + 4 := by have := i.isLt; omega
      rw [ite_eq_right hi, hi']
      exact bdFace_strip_last j.isLt
  have h2 : B.det = m + 1 := by
    rw [det_consecutive_differences]
    · rw [← sum_strip_last m, ← Fin.sum_univ_eq_sum_range
        (fun i => if i % 6 = 0 then (1 : ℤ) else 0) (6 * m + 5)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [B]
    · intro i j
      have hi := i.isLt
      simp only [B, Matrix.of_apply, Fin.val_castSucc, hi, ite_true, Fin.ext_iff, Fin.val_succ]
  have h3 : ((∏ j : Fin (6 * m + 4 + 1), stripSign j.val).natAbs) = 1 := by
    have h4 : (∏ j : Fin (6 * m + 4 + 1), stripSign j.val) *
        ∏ j : Fin (6 * m + 4 + 1), stripSign j.val = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => stripSign_sq _
    exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ h4)
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, h2, Int.natAbs_mul, h3, mul_one]
  exact Int.natAbs_natCast (m + 1)

/-- **A boundary block with determinant `± ℓ`.** For every `ℓ ≥ 1`, in particular for every prime
number `ℓ`, there are `N = 6 ℓ - 1` triangles `T` and `N` edges `S` of these triangles on a finite
vertex set such that the block of the boundary matrix with the rows `S` and the columns `T` has
determinant `ℓ` or `-ℓ`. -/
theorem exists_triangles_det {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ (K N : ℕ) (T S : Fin N → Finset (Fin K)), N + 1 = 6 * ℓ ∧
      Function.Injective T ∧ Function.Injective S ∧ (∀ j, #(T j) = 3) ∧
      (∀ i, #(S i) = 2) ∧ (∀ i, ∃ j, S i ⊆ T j) ∧
        ((Matrix.of fun i j => bdFace ℤ (T j) (S i)).det = ℓ ∨
          (Matrix.of fun i j => bdFace ℤ (T j) (S i)).det = -ℓ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hdet := det_strip m
  have hdet0 : (Matrix.of fun i j : Fin (6 * m + 4 + 1) =>
      bdFace ℤ (stripTriangle m j) (stripEdge m i)).det ≠ 0 := by
    intro h
    rw [h] at hdet
    simp at hdet
  refine ⟨3 * m + 6, 6 * m + 4 + 1, fun j => stripTriangle m j, fun i => stripEdge m i, by ring,
    fun j j' h => ?_, fun i i' h => ?_, fun j => card_stripTriangle j.isLt,
    fun i => card_stripEdge i, fun i => ?_, ?_⟩
  · by_contra hne
    exact hdet0 (Matrix.det_zero_of_column_eq hne fun i => by
      rw [Matrix.of_apply, Matrix.of_apply]; exact congrArg (fun t => bdFace ℤ t _) h)
  · by_contra hne
    exact hdet0 (Matrix.det_zero_of_row_eq hne (funext fun j => by
      rw [Matrix.of_apply, Matrix.of_apply]; exact congrArg (bdFace ℤ _) h))
  · by_contra! hne
    refine hdet0 (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
    rw [Matrix.of_apply, bdFace_apply]
    refine Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hne j ?_
    exact h ▸ Finset.erase_subset _ _
  · have h := Int.natAbs_eq_iff.1 hdet
    exact_mod_cast h

end Strip

end TopComb.LinialMeshulam
