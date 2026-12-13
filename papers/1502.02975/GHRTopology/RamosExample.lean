module

public import GHRTopology.RamosLemma
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! # Example 7.7 of arXiv:1502.02975: Lemma 7.6 does not hold for `p = 1`, `q = 3`

Example 7.7 of the paper describes a map `r = (r', r'') : (B¹)³_≤ → ℝ³` (by two rotations and a
translation) that satisfies the hypotheses of Lemma 7.6 with antipodality `a = 0` and has exactly
one zero, so that `1 ≠ 0 · P(r'; top lid)`. This file gives such a map explicitly:

* `(B¹)³_≤ = {(x, y, z) : |x| ≤ |y| ≤ |z| ≤ 1}` is triangulated by the eight tetrahedra
  `{0 ≤ s₁x ≤ s₂y ≤ s₃z ≤ 1}`, `s ∈ {±1}³`, with vertices `0`, `(0, 0, s₃)`, `(0, s₂, s₃)`,
  `(s₁, s₂, s₃)` (`exampleTriangulation`);
* `r(x, y, z) = (z - 1/2, x/3 + y - 8/15, x - 1/5)` (`exampleMap`), an affine map;
* the zeros of `r'` in `(B¹)³_≤` form the segment from `(2/5, 2/5, 1/2)` (where `x = y`) to
  `(1/10, 1/2, 1/2)` (where `y = z`), both fixed by the corresponding `β`; `r''` does not depend
  on `z`; `r` has the single zero `(1/5, 7/15, 1/2)`, and `r'` has no zero on the top lid `z = 1`.

Non-degeneracy is checked face by face: for a face with vertex set `S` of the tetrahedron `s`
and a set `C` of components with `|C| + 1 = |S|`, the barycentric coordinates `w` of a common
zero solve a `4 × 4` linear system `M w = e₀` (rows: `∑ w = 1`, the components in `C`, and
`w k = 0` for `k ∉ S`), with integer matrix `M`. Either `M` is invertible and its unique solution
(given by the cofactors) has no zero coordinate on `S`, or a column of cofactors shows that the
system has no solution. A kernel computation (`faceOK_all`) checks one of the two for each of the
`280` triples `(s, S, C)`; `checkInv_sound`, `checkSing_sound` and `isNondegenerate_R` turn it
into the non-degeneracy condition.
-/

namespace GHRTopology

namespace Example77

open Set Finset

/-! ## Combinatorial data -/

/-- Sign vectors `s ∈ {±1}³` indexing the tetrahedra (`true` is `+1`). -/
abbrev Idx := Bool × Bool × Bool

/-- `±1` for a sign. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The vertices `0`, `(0, 0, s₃)`, `(0, s₂, s₃)`, `(s₁, s₂, s₃)` of the tetrahedron `s`, as
integer points. -/
def vZ (s : Idx) : Fin 4 → ℤ × ℤ × ℤ :=
  ![(0, 0, 0), (0, 0, sgn s.2.2), (0, sgn s.2.1, sgn s.2.2), (sgn s.1, sgn s.2.1, sgn s.2.2)]

/-- `30 r` at an integer point: `(30 z - 15, 10 x + 30 y - 16, 30 x - 6)`. -/
def valZ (a : ℤ × ℤ × ℤ) : Fin 3 → ℤ :=
  ![30 * a.2.2 - 15, 10 * a.1 + 30 * a.2.1 - 16, 30 * a.1 - 6]

/-- The rows of the linear system for the common zeros of the components in `C` on the face `S`
of the tetrahedron `s`, in barycentric coordinates: `∑ w = 1`, then `∑ (30 r_c)(v_k) w_k = 0`
for `c ∈ C`, then `w_j = 0` for `j ∉ S`. -/
def rows (s : Idx) (S : Finset (Fin 4)) (C : Finset (Fin 3)) : List (Fin 4 → ℤ) :=
  (fun _ => 1) :: ((((List.finRange 3).filter (fun c => decide (c ∈ C))).map
      fun c k => valZ (vZ s k) c) ++
    (((List.finRange 4).filter (fun j => decide (j ∉ S))).map fun j k => if k = j then 1 else 0))

/-- The matrix of the system (missing rows are zero). -/
def mat (s : Idx) (S : Finset (Fin 4)) (C : Finset (Fin 3)) : Fin 4 → Fin 4 → ℤ :=
  fun i => (rows s S C).getD i 0

/-- The determinant of a `3 × 3` matrix. -/
def det3 (A : Fin 3 → Fin 3 → ℤ) : ℤ :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
    A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- The cofactors of a `4 × 4` matrix. -/
def cof (M : Fin 4 → Fin 4 → ℤ) (i j : Fin 4) : ℤ :=
  (-1) ^ (i.val + j.val) * det3 fun a b => M (i.succAbove a) (j.succAbove b)

/-- The determinant of a `4 × 4` matrix, expanded along the first row. -/
def det4 (M : Fin 4 → Fin 4 → ℤ) : ℤ :=
  M 0 0 * cof M 0 0 + M 0 1 * cof M 0 1 + M 0 2 * cof M 0 2 + M 0 3 * cof M 0 3

/-- `M` is invertible with adjugate the transposed cofactor matrix, and the solution of
`M w = e₀`, `w k = cof M 0 k / det M`, has no zero coordinate on `S`. -/
def checkInv (M : Fin 4 → Fin 4 → ℤ) (S : Finset (Fin 4)) : Bool :=
  decide (det4 M ≠ 0 ∧ (∀ i j, ∑ k, cof M k i * M k j = if i = j then det4 M else 0) ∧
    ∀ k ∈ S, cof M 0 k ≠ 0)

/-- A column `y` of cofactors with `y₀ ≠ 0` and `yᵀ M = 0`: then `M w = e₀` has no solution. -/
def checkSing (M : Fin 4 → Fin 4 → ℤ) : Bool :=
  decide (∃ j, cof M 0 j ≠ 0 ∧ ∀ k, ∑ i, cof M i j * M i k = 0)

/-- The check for the face `S` of the tetrahedron `s` and the components `C`. -/
def faceOK (s : Idx) (S : Finset (Fin 4)) (C : Finset (Fin 3)) : Bool :=
  checkInv (mat s S C) S || checkSing (mat s S C)

/-- The check succeeds for every face and every admissible set of components. -/
theorem faceOK_all : ∀ s S C, C.card + 1 = S.card → faceOK s S C = true := by
  decide +kernel

/-- Facets of the tetrahedron `i` contained in the tetrahedron `j`, on integer vertices. -/
def facetIn (i : Idx) (k : Fin 4) (j : Idx) : Prop :=
  ∀ k', vZ i k' ≠ vZ i k → ∃ k'', vZ j k'' = vZ i k'

instance (i : Idx) (k : Fin 4) (j : Idx) : Decidable (facetIn i k j) := by
  unfold facetIn; infer_instance

theorem card_facetIn_le : ∀ i k, (Finset.univ.filter (facetIn i k)).card ≤ 2 := by
  decide +kernel

/-! ## Linear algebra of the check -/

/-- If `checkInv M S` holds and `M w = e₀`, then `det M · w i = cof M 0 i`. -/
theorem checkInv_sound {M : Fin 4 → Fin 4 → ℤ} {S : Finset (Fin 4)} (h : checkInv M S = true)
    {w : Fin 4 → ℝ} (hw : ∀ i, ∑ k, (M i k : ℝ) * w k = if i = 0 then 1 else 0) (i : Fin 4) :
    (det4 M : ℝ) * w i = cof M 0 i := by
  obtain ⟨-, hadj, -⟩ := of_decide_eq_true h
  have e1 : ∑ j, ((∑ k, cof M k i * M k j : ℤ) : ℝ) * w j = (det4 M : ℝ) * w i := by
    simp_rw [hadj i]
    simp
  rw [← e1]
  push_cast
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw]
  simp

/-- If `checkSing M` holds, `M w = e₀` has no solution. -/
theorem checkSing_sound {M : Fin 4 → Fin 4 → ℤ} (h : checkSing M = true) {w : Fin 4 → ℝ}
    (hw : ∀ i, ∑ k, (M i k : ℝ) * w k = if i = 0 then 1 else 0) : False := by
  obtain ⟨j, hj0, hj⟩ := of_decide_eq_true h
  have e1 : ∑ k, ((∑ i, cof M i j * M i k : ℤ) : ℝ) * w k = cof M 0 j := by
    push_cast
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hw]
    simp
  simp_rw [hj] at e1
  simp at e1
  exact hj0 (by exact_mod_cast e1.symm)

/-! ## The triangulation in `ℝ³` -/

/-- Coordinates `(x, y, z)` of `ℝ³`. -/
abbrev V := Fin 3 → ℝ

/-- An integer point of `ℝ³`. -/
def toV (a : ℤ × ℤ × ℤ) : V := ![(a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ)]

theorem toV_injective : Function.Injective toV := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [toV] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- The vertices of the tetrahedron `s`. -/
def vert (s : Idx) (k : Fin 4) : V := toV (vZ s k)

/-- The signs as real numbers. -/
abbrev sg (b : Bool) : ℝ := (sgn b : ℝ)

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by
  cases b <;> simp [sg, sgn]

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> decide

theorem sg_ne_zero (b : Bool) : sg b ≠ 0 := by
  cases b <;> simp [sg, sgn]

theorem abs_eq_sg_mul {b : Bool} {a : ℝ} (h : 0 ≤ sg b * a) : |a| = sg b * a := by
  cases b <;> simp_all [sg, sgn, abs_of_nonneg, abs_of_nonpos]

theorem sg_decide_mul (a : ℝ) : sg (decide (0 ≤ a)) * a = |a| := by
  by_cases h : 0 ≤ a
  · simp [sg, sgn, h, abs_of_nonneg h]
  · simp [sg, sgn, h, abs_of_neg (not_le.mp h)]

theorem eq_of_sg_mul {b b' : Bool} {a : ℝ} (h : 0 ≤ sg b * a) (h' : 0 ≤ sg b' * a)
    (ha : a ≠ 0) : b = b' := by
  cases b <;> cases b' <;> simp only [sg, sgn] at h h' <;> norm_num at h h'
  · rfl
  · exact absurd (by linarith : a = 0) ha
  · exact absurd (by linarith : a = 0) ha
  · rfl

/-- `∑ w k • vert s k`, coordinatewise. -/
theorem sg_mul_sg_mul (b : Bool) (a : ℝ) : sg b * (sg b * a) = a := by
  rw [← mul_assoc, sg_mul_self, one_mul]

theorem sum_vert (s : Idx) (w : Fin 4 → ℝ) :
    ∑ k, w k • vert s k =
      ![sg s.1 * w 3, sg s.2.1 * (w 2 + w 3), sg s.2.2 * (w 1 + w 2 + w 3)] := by
  ext i
  fin_cases i <;> simp [vert, vZ, toV, Fin.sum_univ_four] <;> ring

/-- The tetrahedron `{0 ≤ s₁x ≤ s₂y ≤ s₃z ≤ 1}`. -/
def tet (s : Idx) : Set V :=
  {v | 0 ≤ sg s.1 * v 0 ∧ sg s.1 * v 0 ≤ sg s.2.1 * v 1 ∧ sg s.2.1 * v 1 ≤ sg s.2.2 * v 2 ∧
    sg s.2.2 * v 2 ≤ 1}

/-- The barycentric coordinates of a point of `tet s`. -/
def bary (s : Idx) (v : V) : Fin 4 → ℝ :=
  ![1 - sg s.2.2 * v 2, sg s.2.2 * v 2 - sg s.2.1 * v 1, sg s.2.1 * v 1 - sg s.1 * v 0,
    sg s.1 * v 0]

theorem sum_bary (s : Idx) (v : V) : ∑ k, bary s v k = 1 := by
  simp [bary, Fin.sum_univ_four]

theorem sum_bary_smul (s : Idx) (v : V) : ∑ k, bary s v k • vert s k = v := by
  rw [sum_vert]
  ext i
  fin_cases i <;> simp [bary, ← mul_assoc, sg_mul_self]

theorem bary_nonneg {s : Idx} {v : V} (hv : v ∈ tet s) (k : Fin 4) : 0 ≤ bary s v k := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  fin_cases k <;> simp [bary] <;> linarith

theorem face_univ_eq_tet (s : Idx) : face (vert s) Finset.univ = tet s := by
  ext v
  constructor
  · rintro ⟨w, hw0, -, hw1, rfl⟩
    rw [sum_vert]
    replace hw1 : w 0 + w 1 + w 2 + w 3 = 1 := by rw [← hw1]; exact (Fin.sum_univ_four w).symm
    have := hw0 0; have := hw0 1; have := hw0 2; have := hw0 3
    show 0 ≤ sg s.1 * (sg s.1 * w 3) ∧
      sg s.1 * (sg s.1 * w 3) ≤ sg s.2.1 * (sg s.2.1 * (w 2 + w 3)) ∧
      sg s.2.1 * (sg s.2.1 * (w 2 + w 3)) ≤ sg s.2.2 * (sg s.2.2 * (w 1 + w 2 + w 3)) ∧
      sg s.2.2 * (sg s.2.2 * (w 1 + w 2 + w 3)) ≤ 1
    simp only [sg_mul_sg_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro hv
    exact ⟨bary s v, bary_nonneg hv, by simp, sum_bary s v, sum_bary_smul s v⟩

theorem convexHull_eq_tet (s : Idx) : convexHull ℝ (range (vert s)) = tet s := by
  rw [← face_univ_eq_tet, face_eq_convexHull, Finset.coe_univ, Set.image_univ]

/-- `(B¹)³_≤` in coordinates. -/
def D : Set V := {v | |v 0| ≤ |v 1| ∧ |v 1| ≤ |v 2| ∧ |v 2| ≤ 1}

theorem iUnion_tet : ⋃ s, tet s = D := by
  ext v
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    have e0 := abs_eq_sg_mul h1
    have e1 := abs_eq_sg_mul (h1.trans h2)
    have e2 := abs_eq_sg_mul ((h1.trans h2).trans h3)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(decide (0 ≤ v 0), decide (0 ≤ v 1), decide (0 ≤ v 2)), ?_⟩
    show 0 ≤ sg (decide (0 ≤ v 0)) * v 0 ∧ _
    simp only [sg_decide_mul]
    exact ⟨abs_nonneg _, h1, h2, h3⟩

theorem affineIndependent_vert (s : Idx) : AffineIndependent ℝ (vert s) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw
  rw [Finset.weightedVSub_eq_linear_combination _ hw0, sum_vert] at hw
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  simp [sgn_ne_zero] at h0 h1 h2
  simp only [Fin.sum_univ_four] at hw0
  intro i
  fin_cases i <;> simp <;> linarith

/-- If the barycentric coordinate `k` of a point of `tet s ∩ tet t` is not zero, the `k`-th
vertices of `s` and `t` agree. -/
theorem vert_eq_of_bary_ne_zero {s t : Idx} {v : V} (hs : v ∈ tet s) (ht : v ∈ tet t) (k : Fin 4)
    (hk : bary s v k ≠ 0) : vert t k = vert s k := by
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
  obtain ⟨ht1, ht2, ht3, ht4⟩ := ht
  simp only at hs1 hs2 hs3 hs4 ht1 ht2 ht3 ht4
  fin_cases k
  · rfl
  · have hk' : sg s3 * v 2 - sg s2 * v 1 ≠ 0 := by simpa [bary] using hk
    have hz : v 2 ≠ 0 := by
      intro h; apply hk'; rw [h, mul_zero] at hs3 ⊢; linarith
    have := eq_of_sg_mul (b := s3) (b' := t3) (by linarith) (by linarith) hz
    subst this; rfl
  · have hk' : sg s2 * v 1 - sg s1 * v 0 ≠ 0 := by simpa [bary] using hk
    have hpos : 0 < sg s2 * v 1 :=
      lt_of_le_of_lt hs1 (lt_of_le_of_ne hs2 fun h => hk' (by rw [h, sub_self]))
    have hy : v 1 ≠ 0 := by
      intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    have hz : v 2 ≠ 0 := by
      intro h; rw [h, mul_zero] at hs3; linarith
    have e2 := eq_of_sg_mul (b := s2) (b' := t2) (by linarith) (by linarith) hy
    have e3 := eq_of_sg_mul (b := s3) (b' := t3) (by linarith) (by linarith) hz
    subst e2 e3; rfl
  · have hk' : sg s1 * v 0 ≠ 0 := by simpa [bary] using hk
    have hpos : 0 < sg s1 * v 0 := lt_of_le_of_ne hs1 (Ne.symm hk')
    have hx : v 0 ≠ 0 := by
      intro h; rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
    have hy : v 1 ≠ 0 := by
      intro h; rw [h, mul_zero] at hs2; linarith
    have hz : v 2 ≠ 0 := by
      intro h; rw [h, mul_zero] at hs3; linarith
    have e1 := eq_of_sg_mul (b := s1) (b' := t1) (by linarith) (by linarith) hx
    have e2 := eq_of_sg_mul (b := s2) (b' := t2) (by linarith) (by linarith) hy
    have e3 := eq_of_sg_mul (b := s3) (b' := t3) (by linarith) (by linarith) hz
    subst e1 e2 e3; rfl

theorem convexHull_inter (s t : Idx) :
    convexHull ℝ (range (vert s)) ∩ convexHull ℝ (range (vert t)) =
      convexHull ℝ (range (vert s) ∩ range (vert t)) := by
  apply Set.Subset.antisymm
  · rw [convexHull_eq_tet, convexHull_eq_tet]
    rintro v ⟨hs, ht⟩
    rw [← sum_bary_smul s v, ← Finset.sum_filter_of_ne (p := fun k => bary s v k ≠ 0)
      (fun k _ h h' => h (by rw [h', zero_smul]))]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => bary_nonneg hs k) ?_ ?_
    · rw [Finset.sum_filter_ne_zero, sum_bary]
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact subset_convexHull ℝ _
        ⟨⟨k, rfl⟩, ⟨k, vert_eq_of_bary_ne_zero hs ht k hk.2⟩⟩
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

theorem ncard_facet_le (i : Idx) (k : Fin 4) :
    {j | range (vert i) \ {vert i k} ⊆ range (vert j)}.ncard ≤ 2 := by
  have h : {j | range (vert i) \ {vert i k} ⊆ range (vert j)} =
      ↑(Finset.univ.filter (facetIn i k)) := by
    ext j
    simp only [Set.mem_ofPred_eq, coe_filter, Finset.mem_univ, true_and, facetIn]
    constructor
    · intro h k' hk'
      obtain ⟨k'', hk''⟩ := h ⟨⟨k', rfl⟩, fun h' => hk' (toV_injective h')⟩
      exact ⟨k'', toV_injective hk''⟩
    · rintro h _ ⟨⟨k', rfl⟩, hk'⟩
      obtain ⟨k'', hk''⟩ := h k' fun h' => hk' (by simp [vert, h'])
      exact ⟨k'', by simp [vert, hk'']⟩
  rw [h, ncard_coe_finset]
  exact card_facetIn_le i k

/-! ## The map in coordinates -/

/-- `r(x, y, z) = (z - 1/2, x/3 + y - 8/15, x - 1/5)` in coordinates. -/
noncomputable def R (v : V) : Fin 3 → ℝ := ![v 2 - 1 / 2, v 0 / 3 + v 1 - 8 / 15, v 0 - 1 / 5]

/-- The linear part of `R`. -/
noncomputable def Rlin : V →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 2, v 0 / 3 + v 1, v 0]
  map_add' v v' := by ext c; fin_cases c <;> simp; ring
  map_smul' a v := by ext c; fin_cases c <;> simp; ring

/-- `R` as an affine map. -/
noncomputable def Raff : V →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun := R
  linear := Rlin
  map_vadd' v v' := by ext c; fin_cases c <;> simp [R, Rlin] <;> ring

theorem R_sum (s : Idx) {w : Fin 4 → ℝ} (hw : ∑ k, w k = 1) (c : Fin 3) :
    30 * R (∑ k, w k • vert s k) c = ∑ k, (valZ (vZ s k) c : ℝ) * w k := by
  rw [sum_vert]
  simp only [Fin.sum_univ_four] at hw ⊢
  obtain ⟨s1, s2, s3⟩ := s
  fin_cases c
  · simp [R, valZ, vZ, sg]; linear_combination (15 : ℝ) * hw
  · simp [R, valZ, vZ, sg]; linear_combination (16 : ℝ) * hw
  · simp [R, valZ, vZ, sg]; linear_combination (6 : ℝ) * hw

/-- The barycentric coordinates of a common zero of the components in `C` on the face `S` of the
tetrahedron `s` solve the system `mat s S C`. -/
theorem mat_mulVec {s : Idx} {S : Finset (Fin 4)} {C : Finset (Fin 3)} {w : Fin 4 → ℝ}
    (hwS : ∀ k ∉ S, w k = 0) (hw1 : ∑ k, w k = 1)
    (hC : ∀ c ∈ C, R (∑ k, w k • vert s k) c = 0) (i : Fin 4) :
    ∑ k, (mat s S C i k : ℝ) * w k = if i = 0 then 1 else 0 := by
  have hrow : ∀ ρ ∈ (((List.finRange 3).filter (fun c => decide (c ∈ C))).map
      fun c k => valZ (vZ s k) c) ++
      (((List.finRange 4).filter (fun j => decide (j ∉ S))).map
        fun j k => if k = j then (1 : ℤ) else 0), ∑ k, (ρ k : ℝ) * w k = 0 := by
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hρ
      have hc' : c ∈ C := by simpa using (List.mem_filter.mp hc).2
      rw [← R_sum s hw1, hC c hc', mul_zero]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hρ
      have hj' : j ∉ S := by simpa using (List.mem_filter.mp hj).2
      simp [hwS j hj']
  unfold mat rows
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [hw1]
  · simp only [Fin.val_succ, List.getD_cons_succ, Fin.succ_ne_zero, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD]
    cases h : (_ : List (Fin 4 → ℤ))[(j : ℕ)]? with
    | none => simp
    | some ρ => exact hrow ρ (List.mem_of_getElem? h)

/-- `R` is non-degenerate on the triangulation by the tetrahedra `tet s`. -/
theorem isNondegenerate_R (s : Idx) (S : Finset (Fin 4)) (C : Finset (Fin 3))
    (hcard : C.card + 1 = S.card) :
    (∀ x ∈ face (vert s) S, ∀ y ∈ face (vert s) S, (∀ c ∈ C, R x c = 0) →
      (∀ c ∈ C, R y c = 0) → x = y) ∧
    (∀ x ∈ face (vert s) S, (∀ c ∈ C, R x c = 0) → x ∈ openFace (vert s) S) := by
  have hok := faceOK_all s S C hcard
  simp only [faceOK, Bool.or_eq_true] at hok
  rcases hok with hinv | hsing
  · have hdet : (det4 (mat s S C) : ℝ) ≠ 0 := by
      exact_mod_cast (of_decide_eq_true hinv).1
    have hw : ∀ w : Fin 4 → ℝ, (∀ k ∉ S, w k = 0) → ∑ k, w k = 1 →
        (∀ c ∈ C, R (∑ k, w k • vert s k) c = 0) →
        ∀ i, w i = cof (mat s S C) 0 i / det4 (mat s S C) := by
      intro w hwS hw1 hC i
      rw [eq_div_iff hdet, mul_comm]
      exact checkInv_sound hinv (mat_mulVec hwS hw1 hC) i
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, -, hwS, hw1, rfl⟩ _ ⟨w', -, hwS', hw1', rfl⟩ hx hy
      have : w = w' := funext fun i => (hw w hwS hw1 hx i).trans (hw w' hwS' hw1' hy i).symm
      rw [this]
    · rintro _ ⟨w, hw0, hwS, hw1, rfl⟩ hx
      refine ⟨w, fun k hk => (hw0 k).lt_of_ne fun h => ?_, hwS, hw1, rfl⟩
      have hne := (of_decide_eq_true hinv).2.2 k hk
      have := hw w hwS hw1 hx k
      rw [← h, eq_comm, div_eq_zero_iff] at this
      rcases this with h' | h'
      · exact hne (by exact_mod_cast h')
      · exact hdet h'
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨w, -, hwS, hw1, rfl⟩ _ _ hx _
      exact (checkSing_sound hsing (mat_mulVec hwS hw1 hx)).elim
    · rintro _ ⟨w, -, hwS, hw1, rfl⟩ hx
      exact (checkSing_sound hsing (mat_mulVec hwS hw1 hx)).elim

/-! ## `(B¹)³_≤ ⊆ (ℝ¹)³` -/

/-- `ℝ³ ≅ (ℝ¹)³`, `(x, y, z) ↦ ((x), (y), (z))`. -/
noncomputable def coordEquiv : V ≃ₗ[ℝ] Pt 1 3 where
  toFun v i := WithLp.toLp 2 (fun _ => v i)
  invFun x i := x i 0
  map_add' v v' := rfl
  map_smul' a v := rfl
  left_inv v := rfl
  right_inv x := by
    funext i
    ext j
    fin_cases j
    rfl

theorem coordEquiv_apply (v : V) (i : Fin 3) (j : Fin 1) : coordEquiv v i j = v i := rfl

theorem norm_coordEquiv (v : V) (i : Fin 3) : ‖coordEquiv v i‖ = |v i| := by
  rw [EuclideanSpace.norm_eq]
  simp [coordEquiv_apply, Real.sqrt_sq_eq_abs]

theorem image_D : coordEquiv '' D = ballLe 1 3 := by
  ext x
  obtain ⟨v, rfl⟩ := coordEquiv.surjective x
  rw [coordEquiv.injective.mem_set_image]
  simp only [ballLe, Set.mem_ofPred_eq, norm_coordEquiv, D, Fin.monotone_iff_le_succ,
    Fin.forall_fin_succ, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h1.trans (h2.trans h3), h2.trans h3, h3⟩
  · rintro ⟨⟨h1, h2⟩, -, -, h3⟩
    exact ⟨h1, h2, h3⟩

theorem beta_coordEquiv (m n : Fin 3) (v : V) :
    beta m n (coordEquiv v) = coordEquiv (v ∘ Equiv.swap m n) := rfl

end Example77

open Example77

/-- The map `r(x, y, z) = (z - 1/2, x/3 + y - 8/15, x - 1/5)` of Example 7.7 of
arXiv:1502.02975, on `(ℝ¹)³` (`x i 0` is the coordinate of the `i`-th vector). -/
noncomputable def exampleMap (x : Pt 1 3) : Fin (1 * 3) → ℝ :=
  ![x 2 0 - 1 / 2, x 0 0 / 3 + x 1 0 - 8 / 15, x 0 0 - 1 / 5]

/-- The triangulation of `(B¹)³_≤` by the eight tetrahedra `{0 ≤ s₁x ≤ s₂y ≤ s₃z ≤ 1}`,
`s ∈ {±1}³`, with vertices `0`, `(0, 0, s₃)`, `(0, s₂, s₃)`, `(s₁, s₂, s₃)`; the simplices lie in
`ℝ³` and are identified with subsets of `(ℝ¹)³` by the linear map `coordEquiv`. -/
noncomputable def exampleTriangulation : Triangulation (Pt 1 3) (1 * 3) (ballLe 1 3) where
  ι := Idx
  dim := 3
  vert := vert
  affineIndependent := affineIndependent_vert
  convexHull_inter := convexHull_inter
  ncard_facet_le := ncard_facet_le
  toFun := coordEquiv
  continuousOn :=
    (LinearMap.continuous_of_finiteDimensional (coordEquiv : V →ₗ[ℝ] Pt 1 3)).continuousOn
  injOn := coordEquiv.injective.injOn
  image_eq := by rw [Set.iUnion_congr convexHull_eq_tet, iUnion_tet, image_D]

theorem exampleMap_comp : exampleMap ∘ coordEquiv = R := rfl

theorem exampleMap_isNDPL : IsNDPL exampleTriangulation exampleMap :=
  ⟨fun _ => ⟨Raff, fun _ _ => rfl⟩, fun s S C hcard => isNondegenerate_R s S C hcard⟩

theorem rPrimeZero_exampleMap_iff (v : V) :
    RPrimeZero exampleMap (coordEquiv v) ↔ v 2 = 1 / 2 ∧ v 0 / 3 + v 1 = 8 / 15 := by
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp only [exampleMap, coordEquiv_apply] at h0 h1
    simp at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ c hc
    fin_cases c
    · simp [exampleMap, coordEquiv_apply, h0]
    · simp [exampleMap, coordEquiv_apply]; linarith
    · exact absurd rfl hc

theorem exampleMap_isSymmetricBoundaryZeros : IsSymmetricBoundaryZeros exampleMap := by
  intro m n hmn x hx hr
  obtain ⟨v, rfl⟩ := coordEquiv.surjective x
  obtain ⟨hD, hmn'⟩ := hx
  rw [← image_D, coordEquiv.injective.mem_set_image] at hD
  obtain ⟨d1, d2, d3⟩ := hD
  rw [norm_coordEquiv, norm_coordEquiv] at hmn'
  rw [rPrimeZero_exampleMap_iff] at hr
  obtain ⟨hz, hy⟩ := hr
  rw [beta_coordEquiv, rPrimeZero_exampleMap_iff]
  have hz' : |v 2| = 1 / 2 := by rw [hz]; norm_num
  show _ ∧ v 0 - 1 / 5 = (v ∘ Equiv.swap m n) 0 - 1 / 5
  fin_cases m <;> fin_cases n <;> simp at hmn <;>
    simp only [Function.comp_apply, Equiv.swap_apply_def] <;> norm_num
  · -- `C_{1,2}`, `|x| = |y|`: the zero `(2/5, 2/5, 1/2)` is fixed by `β₁₂`
    change |v 0| = |v 1| at hmn'
    rcases abs_eq_abs.mp hmn' with h | h
    · exact ⟨⟨hz, by linarith⟩, h⟩
    · have h1 : v 1 = 4 / 5 := by linarith
      rw [h1, hz'] at d2
      norm_num [abs_of_pos] at d2
  · -- `C_{1,3}`, `|x| = |z|`: no zero of `r'`
    change |v 0| = |v 2| at hmn'
    have h0 : |v 0| = 1 / 2 := by rw [hmn', hz']
    have h1 : |v 1| = 1 / 2 := by linarith
    exfalso
    rcases (abs_eq (by norm_num)).mp h0 with h0 | h0 <;>
      rcases (abs_eq (by norm_num)).mp h1 with h1 | h1 <;>
      · rw [h0, h1] at hy; norm_num at hy
  · -- `C_{2,3}`, `|y| = |z|`: the zero `(1/10, 1/2, 1/2)` is fixed by `β₂₃`
    change |v 1| = |v 2| at hmn'
    rw [hz'] at hmn'
    rcases (abs_eq (by norm_num)).mp hmn' with h1 | h1
    · exact ⟨h1, by linarith⟩
    · have h0 : v 0 = 31 / 10 := by linarith
      rw [h0, h1] at d1
      norm_num [abs_of_pos] at d1

theorem exampleMap_isAntipodalLast : IsAntipodalLast exampleMap 0 := by
  intro x _ _
  rw [show lastComp 1 3 = 2 from rfl, show lastIdx 3 = 2 from rfl]
  simp [exampleMap]

/-- The map of Example 7.7 has exactly one zero in `(B¹)³_≤`, `(1/5, 7/15, 1/2)`. -/
theorem exampleMap_zeros :
    {x | x ∈ ballLe 1 3 ∧ exampleMap x = 0} = {coordEquiv ![1 / 5, 7 / 15, 1 / 2]} := by
  ext x
  obtain ⟨v, rfl⟩ := coordEquiv.surjective x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, coordEquiv.injective.eq_iff]
  rw [← image_D, coordEquiv.injective.mem_set_image]
  constructor
  · rintro ⟨-, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [exampleMap, coordEquiv_apply] at h0 h1 h2
    simp at h0 h1 h2
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [D, Set.mem_ofPred_eq]
      norm_num [abs_of_pos]
    · funext c
      fin_cases c <;> norm_num [exampleMap, coordEquiv_apply]

/-- `r'` has no zero on the top lid `z = 1` of `(B¹)³_≤`. -/
theorem exampleMap_topLid_zeros : {x | x ∈ topLid 1 3 ∧ RPrimeZero exampleMap x} = ∅ := by
  ext x
  obtain ⟨v, rfl⟩ := coordEquiv.surjective x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨⟨-, h1⟩, -⟩ hr
  rw [rPrimeZero_exampleMap_iff] at hr
  rw [show lastIdx 3 = 2 from rfl, norm_coordEquiv, hr.1] at h1
  norm_num at h1

/-- **Example 7.7 of arXiv:1502.02975**: Lemma 7.6 (Lemma 6.2 of Ramos) does not hold for `p = 1`,
`q = 3`. The map `exampleMap` is NDPL with respect to `exampleTriangulation`, symmetric for the
zeros in the boundary and antipodal in its last component with antipodality `0`; it has exactly
one zero in `(B¹)³_≤`, while `0 · P(r'; top lid) = 0`. -/
theorem example_7_7 : ¬ Lemma_7_6 1 3 := by
  intro h
  have := h exampleTriangulation exampleMap 0 exampleMap_isNDPL
    exampleMap_isSymmetricBoundaryZeros exampleMap_isAntipodalLast
    (by rw [exampleMap_zeros]; exact Set.finite_singleton _)
    (by rw [exampleMap_topLid_zeros]; exact Set.finite_empty)
  rw [exampleMap_zeros, exampleMap_topLid_zeros, Set.ncard_singleton, Set.ncard_empty] at this
  simp at this

end GHRTopology
