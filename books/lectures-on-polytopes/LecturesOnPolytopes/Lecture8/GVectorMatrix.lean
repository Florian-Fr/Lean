module

public import TopComb.Polytopes.McMullenCorrespondence

/-!
# Lecture 8: the matrix `M_d` and the f-vectors of simplicial polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 8.6, pp. 269–271: the f-vector in terms of the
g-vector, the McMullen correspondence, and the upper and the lower bound theorem.

`fVector P k` is the entry `f_(k-1)` of the f-vector of `P`, and `gNumber (boundaryComplex P) d j`
is the entry `g_j` of the g-vector. The rows of the matrix `M_d = gVectorMatrix d` are numbered by
`0, …, d / 2`, and its columns by `0, …, d`, so that the column `k` belongs to `f_(k-1)`.
-/

public section

open Convex PreAbstractSimplicialComplex TopComb.Polytope TopComb.Polytopes TopComb.FaceNumbers
open TopComb.GTheorem TopComb.SimplicialPolytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d j k : ℕ}

/-! ### The formula for the f-vector -/

/-- **The Dehn–Sommerville equations for the g-vector** (p. 269): with `h_(d+1) = 0` and
`g_k = h_k - h_(k-1)` for `1 ≤ k ≤ d + 1` one has `g_(d+1-k) = -g_k`. In particular `g_k = 0` for
`2 * k = d + 1`. -/
theorem page_269_dehnSommerville (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d + 1) :
    gNumber (boundaryComplex P) d k =
        (boundaryComplex P).hNumber d k - (boundaryComplex P).hNumber d (k - 1) ∧
      gNumber (boundaryComplex P) d (d + 1 - k) = -gNumber (boundaryComplex P) d k ∧
      (2 * k = d + 1 → gNumber (boundaryComplex P) d k = 0) := by
  have h := gNumber_sub (hNumber_sub_boundaryComplex hP hs hdim hd) hk hkd
  refine ⟨?_, h, fun h2 => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [gNumber, Nat.add_sub_cancel]
  · rw [show d + 1 - k = k by omega] at h
    omega

/-- **The f-vector in terms of the g-vector** (p. 269): for a simplicial polytope of dimension
`d ≥ 1` and `k ≤ d` one has
`f_(k-1) = ∑ j ≤ d / 2, g_j (binom (d + 1 - j) (d + 1 - k) - binom j (d + 1 - k))`. -/
theorem page_269_f_of_g (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 1 ≤ d) (hk : k ≤ d) :
    (fVector P k : ℤ) = ∑ j ∈ Finset.range (d / 2 + 1), gNumber (boundaryComplex P) d j *
      ((d + 1 - j).choose (d + 1 - k) - j.choose (d + 1 - k)) :=
  fVector_eq_faceNumbersOfG hP hs hdim hd hk

/-- **The entries of the matrix `M_d`** (p. 269). -/
theorem page_269_matrix (d : ℕ) (j : Fin (d / 2 + 1)) (k : Fin (d + 1)) :
    gVectorMatrix d j k = (d + 1 - j).choose (d + 1 - k) - (j : ℕ).choose (d + 1 - k) := rfl

/-- **Theorem 8.36** (p. 270), the McMullen correspondence. For `d ≥ 2` the map `g ↦ g * M_d` is a
bijection between the M-sequences `g = (g_0, …, g_⌊d/2⌋)` of natural numbers with `g_1 = n - d - 1`
and the f-vectors `(f_(-1), f_0, …, f_(d-1))` of the simplicial polytopes of dimension `d` with `n`
vertices. The sequence `extendVector g` is `g`, continued by `0`. -/
theorem theorem_8_36 (hd : 2 ≤ d) (n : ℕ) :
    Set.BijOn (fun g : Fin (d / 2 + 1) → ℕ =>
        Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d))
      {g | IsMSequence (extendVector g) ∧ g ⟨1, by omega⟩ + d + 1 = n}
      {f | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧
        affineDim P = d ∧ (P.extremePoints ℝ).ncard = n ∧ ∀ k, f k = fVector P k} :=
  bijOn_vecMul_gVectorMatrix_vertices hd n

/-- **Theorem 8.36** (p. 270) without the number of the vertices: for `d ≥ 1` the map `g ↦ g * M_d`
is a bijection between the M-sequences `(g_0, …, g_⌊d/2⌋)` and the f-vectors of all simplicial
polytopes of dimension `d`. -/
theorem theorem_8_36_all (hd : 1 ≤ d) :
    Set.BijOn (fun g : Fin (d / 2 + 1) → ℕ =>
        Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d))
      {g | IsMSequence (extendVector g)}
      {f | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧
        affineDim P = d ∧ ∀ k, f k = fVector P k} :=
  bijOn_vecMul_gVectorMatrix hd

/-! ### Examples -/

/-- **The matrices `M_1`, `M_2`, `M_3`, `M_4`** (p. 270). -/
theorem page_270_matrices :
    gVectorMatrix 1 = !![1, 2] ∧
    gVectorMatrix 2 = !![1, 3, 3; 0, 1, 1] ∧
    gVectorMatrix 3 = !![1, 4, 6, 4; 0, 1, 3, 2] ∧
    gVectorMatrix 4 = !![1, 5, 10, 10, 5; 0, 1, 4, 6, 3; 0, 0, 1, 2, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The matrix `M_7`** (pp. 270–271), with 4 rows and 8 columns. -/
theorem page_271_matrix_seven :
    gVectorMatrix 7 =
      !![1, 8, 28, 56, 70, 56, 28, 8;
         0, 1, 7, 21, 35, 35, 21, 6;
         0, 0, 1, 6, 15, 20, 14, 4;
         0, 0, 0, 1, 5, 9, 7, 2] := by
  decide +kernel

/-- **The f-vectors of the simplicial polytopes of dimension 3** (p. 270) are the vectors
`(1, 4, 6, 4) + g_1 (0, 1, 3, 2)` with `g_1 ≥ 0`. -/
theorem page_270_dim_three (f : Fin 4 → ℤ) :
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = 3 ∧
      ∀ k, f k = fVector P k) ↔
      ∃ g₁ : ℕ, f = ![1, 4, 6, 4] + (g₁ : ℤ) • ![0, 1, 3, 2] := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := (theorem_8_36_all (by omega : 1 ≤ 3)).surjOn h
    have h0 : g 0 = 1 := hg.zero
    refine ⟨g 1, ?_⟩
    rw [page_270_matrices.2.2.1]
    ext k
    fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h0]
  · rintro ⟨g₁, rfl⟩
    have hg : IsMSequence (extendVector ![1, g₁]) := by
      refine isMSequence_iff.2 ⟨rfl, fun i hi => ?_⟩
      rw [extendVector, dite_eq_right (by omega)]
      exact Nat.zero_le _
    have h := (theorem_8_36_all (by omega : 1 ≤ 3)).mapsTo hg
    rw [page_270_matrices.2.2.1] at h
    have h1 : ![1, 4, 6, 4] + (g₁ : ℤ) • ![0, 1, 3, 2] =
        Matrix.vecMul (fun j => ((![1, g₁] j : ℕ) : ℤ)) !![1, 4, 6, 4; 0, 1, 3, 2] := by
      ext k
      fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    rw [h1]
    exact h

/-- **The f-vectors of the simplicial polytopes of dimension 4** (p. 270) are the vectors
`(1, 5, 10, 10, 5) + g_1 (0, 1, 4, 6, 3) + g_2 (0, 0, 1, 2, 1)` with `g_1, g_2 ≥ 0` and
`∂^2(g_2) ≤ g_1`. -/
theorem page_270_dim_four (f : Fin 5 → ℤ) :
    (∃ P : Set (EuclideanSpace ℝ (Fin 4)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = 4 ∧
      ∀ k, f k = fVector P k) ↔
      ∃ g₁ g₂ : ℕ, divisorBound 2 g₂ ≤ g₁ ∧
        f = ![1, 5, 10, 10, 5] + (g₁ : ℤ) • ![0, 1, 4, 6, 3] + (g₂ : ℤ) • ![0, 0, 1, 2, 1] := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := (theorem_8_36_all (by omega : 1 ≤ 4)).surjOn h
    have h0 : g 0 = 1 := hg.zero
    refine ⟨g 1, g 2, divisorBound_le_iff.2 ((isMSequence_iff.1 hg).2 1 one_ne_zero), ?_⟩
    rw [page_270_matrices.2.2.2]
    ext k
    fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, h0] <;> ring
  · rintro ⟨g₁, g₂, hle, rfl⟩
    have hg : IsMSequence (extendVector ![1, g₁, g₂]) := by
      refine isMSequence_iff.2 ⟨rfl, fun i hi => ?_⟩
      rcases (Nat.one_le_iff_ne_zero.2 hi).eq_or_lt with rfl | hi'
      · exact divisorBound_le_iff.1 hle
      · rw [extendVector, dite_eq_right (by omega)]
        exact Nat.zero_le _
    have h := (theorem_8_36_all (by omega : 1 ≤ 4)).mapsTo hg
    rw [page_270_matrices.2.2.2] at h
    have h1 : ![1, 5, 10, 10, 5] + (g₁ : ℤ) • ![0, 1, 4, 6, 3] + (g₂ : ℤ) • ![0, 0, 1, 2, 1] =
        Matrix.vecMul (fun j => ((![1, g₁, g₂] j : ℕ) : ℤ))
          !![1, 5, 10, 10, 5; 0, 1, 4, 6, 3; 0, 0, 1, 2, 1] := by
      ext k
      fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> ring
    rw [h1]
    exact h

/-- **The f-vectors of the simplicial polytopes of dimension 7** (p. 271) are the products of the
M-sequences `(g_0, g_1, g_2, g_3)` with the matrix `M_7`. -/
theorem page_271_dim_seven (f : Fin 8 → ℤ) :
    (∃ P : Set (EuclideanSpace ℝ (Fin 7)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = 7 ∧
      ∀ k, f k = fVector P k) ↔
      ∃ g : Fin 4 → ℕ, IsMSequence (extendVector g) ∧
        f = Matrix.vecMul (fun j => (g j : ℤ))
          !![1, 8, 28, 56, 70, 56, 28, 8;
             0, 1, 7, 21, 35, 35, 21, 6;
             0, 0, 1, 6, 15, 20, 14, 4;
             0, 0, 0, 1, 5, 9, 7, 2] := by
  rw [← page_271_matrix_seven]
  constructor
  · intro h
    obtain ⟨g, hg, h1⟩ := (theorem_8_36_all (by omega : 1 ≤ 7)).surjOn h
    exact ⟨g, hg, h1.symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact (theorem_8_36_all (by omega : 1 ≤ 7)).mapsTo hg

/-! ### The entries of the matrix -/

/-- **Lemma 8.37** (p. 270). The entries of `M_d` are nonnegative integers, they are `0` below the
diagonal and `1` on the diagonal, and above the diagonal they are greater than `1`, except for the
entry `m_(d/2,d) = 1` for even `d`. -/
theorem lemma_8_37 (d : ℕ) (j : Fin (d / 2 + 1)) (k : Fin (d + 1)) :
    0 ≤ gVectorMatrix d j k ∧
      ((k : ℕ) < j → gVectorMatrix d j k = 0) ∧
      ((k : ℕ) = j → gVectorMatrix d j k = 1) ∧
      ((j : ℕ) < k → ¬(2 * (j : ℕ) = d ∧ (k : ℕ) = d) → 1 < gVectorMatrix d j k) ∧
      (2 * (j : ℕ) = d → (k : ℕ) = d → gVectorMatrix d j k = 1) := by
  have hj : 2 * (j : ℕ) ≤ d := by have := j.2; omega
  have hk : (k : ℕ) ≤ d := Nat.lt_succ_iff.1 k.2
  simp only [gVectorMatrix_apply]
  exact ⟨gfEntry_nonneg hj hk, gfEntry_eq_zero hj, fun h => by rw [h, gfEntry_self hj],
    fun h h' => one_lt_gfEntry hj h hk h', fun h h' => by rw [h', gfEntry_half h]⟩

/-! ### The upper and the lower bound theorem -/

/-- **Corollary 8.38, the bounds** (p. 271). Let `P` be a simplicial polytope of dimension `d ≥ 2`
with `n` vertices. Its f-vector lies between `g M_d` for `g = (1, n - d - 1, 0, …, 0)` and `g M_d`
for `g_j = binom (n - d - 2 + j) j`, and the second vector is the f-vector of the cyclic
polytopes. -/
theorem corollary_8_38_bounds (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 2 ≤ d) (hk : k ≤ d) :
    gfEntry d 0 k + ((P.extremePoints ℝ).ncard - d - 1 : ℕ) * gfEntry d 1 k ≤ fVector P k ∧
      fVector P k ≤ cyclicFaceNumber (P.extremePoints ℝ).ncard d k :=
  ⟨lowerBound_le_fVector hP hs hdim hd hk, fVector_le_cyclicFaceNumber hP hs hdim hd hk⟩

/-- **Corollary 8.38 (UBT), one entry** (p. 271). The number `f_(k-1)` of a simplicial polytope of
dimension `d ≥ 2` with `n` vertices is maximal among all simplicial polytopes of dimension `d` with
`n` vertices if and only if `g_j` has the maximal value `binom (n - d - 2 + j) j` for all
`j ≤ min k (d / 2)`. (The upper entry is written `n - d - 1 + j - 1`, so that the value is `0` for
the simplex and `j ≥ 1`.) -/
theorem corollary_8_38_upper_entry (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) (hk : k ≤ d) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q → IsSimplicial Q → affineDim Q = d →
        (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard → fVector Q k ≤ fVector P k) ↔
      ∀ j ≤ min k (d / 2), gNumber (boundaryComplex P) d j =
        ((P.extremePoints ℝ).ncard - d - 1 + j - 1).choose j :=
  forall_fVector_le_iff hP hs hdim hd hk

/-- **Corollary 8.38 (UBT)** (p. 271). The f-vector of a simplicial polytope of dimension `d ≥ 2`
with `n` vertices is the componentwise maximum if and only if `g_j = binom (n - d - 2 + j) j` for
all `j ≤ d / 2`. -/
theorem corollary_8_38_upper (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 2 ≤ d) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q → IsSimplicial Q → affineDim Q = d →
        (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard →
          ∀ k ≤ d, fVector Q k ≤ fVector P k) ↔
      ∀ j ≤ d / 2, gNumber (boundaryComplex P) d j =
        ((P.extremePoints ℝ).ncard - d - 1 + j - 1).choose j := by
  constructor
  · intro h j hj
    exact (corollary_8_38_upper_entry hP hs hdim hd le_rfl).1
      (fun Q h1 h2 h3 h4 => h Q h1 h2 h3 h4 d le_rfl) j (by omega)
  · intro h Q h1 h2 h3 h4 k hk
    exact (corollary_8_38_upper_entry hP hs hdim hd hk).2 (fun j hj => h j (by omega))
      Q h1 h2 h3 h4

/-- **Corollary 8.38 (LBT), one entry** (p. 271). The number `f_(k-1)` of a simplicial polytope of
dimension `d ≥ 2` with `n` vertices is minimal among all simplicial polytopes of dimension `d` with
`n` vertices if and only if `g_j = 0` for `2 ≤ j ≤ min k (d / 2)`. -/
theorem corollary_8_38_lower_entry (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) (hk : k ≤ d) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q → IsSimplicial Q → affineDim Q = d →
        (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard → fVector P k ≤ fVector Q k) ↔
      ∀ j, 2 ≤ j → j ≤ min k (d / 2) → gNumber (boundaryComplex P) d j = 0 :=
  forall_le_fVector_iff hP hs hdim hd hk

/-- **Corollary 8.38 (LBT)** (p. 271). The f-vector of a simplicial polytope of dimension `d ≥ 2`
with `n` vertices is the componentwise minimum if and only if `g_j = 0` for `2 ≤ j ≤ d / 2`. -/
theorem corollary_8_38_lower (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 2 ≤ d) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q → IsSimplicial Q → affineDim Q = d →
        (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard →
          ∀ k ≤ d, fVector P k ≤ fVector Q k) ↔
      ∀ j, 2 ≤ j → j ≤ d / 2 → gNumber (boundaryComplex P) d j = 0 := by
  constructor
  · intro h j hj hj'
    exact (corollary_8_38_lower_entry hP hs hdim hd le_rfl).1
      (fun Q h1 h2 h3 h4 => h Q h1 h2 h3 h4 d le_rfl) j hj (by omega)
  · intro h Q h1 h2 h3 h4 k hk
    exact (corollary_8_38_lower_entry hP hs hdim hd hk).2 (fun j hj hj' => h j hj (by omega))
      Q h1 h2 h3 h4

/-- **Corollary 8.38, the bounds are attained** (p. 271). For `n ≥ d + 1` and `d ≥ 2` there are
simplicial polytopes of dimension `d` with `n` vertices with the largest and with the smallest
f-vector. -/
theorem corollary_8_38_attained {n : ℕ} (hd : 2 ≤ d) (hn : d + 1 ≤ n) :
    (∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = n ∧ ∀ k ≤ d, fVector P k = cyclicFaceNumber n d k) ∧
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = n ∧
        ∀ k ≤ d, (fVector P k : ℤ) = gfEntry d 0 k + (n - d - 1 : ℕ) * gfEntry d 1 k := by
  constructor
  · obtain ⟨P, hP, hs, hdim, hP1, h⟩ := exists_isSimplicial_fVector_eq hd
      (isMSequence_choose_add (n - d - 1))
    rw [Nat.add_sub_cancel, Nat.choose_one_right] at hP1
    refine ⟨P, hP, hs, hdim, by omega, fun k hk => ?_⟩
    rw [← Nat.cast_inj (R := ℤ), h k hk, cyclicFaceNumber_eq_faceNumbersOfG hn hk]
  · obtain ⟨P, hP, hs, hdim, hP1, h⟩ := exists_isSimplicial_fVector_eq hd
      (isMSequence_truncChoose (n - d - 1) 1)
    rw [truncChoose, ite_eq_left le_rfl, Nat.choose_one_right] at hP1
    refine ⟨P, hP, hs, hdim, by omega, fun k hk => ?_⟩
    rw [h k hk, faceNumbersOfG_truncChoose_one hd]

end LecturesOnPolytopes
