module

public import TopComb.FaceNumbers.GVectorMatrix
public import TopComb.FaceNumbers.MSequenceFamilies
public import TopComb.Polytopes.FaceVector
public import TopComb.SimplicialPolytopes.PolytopeGTheorem

/-!
# The McMullen correspondence and the bounds for f-vectors of simplicial polytopes

Let `P` be a simplicial polytope of dimension `d ≥ 1` with `n` vertices, and let `g_0 = 1`,
`g_i = h_i - h_(i-1)` be its g-vector. Then `f_(k-1) = ∑ j ≤ d / 2, g_j * m_(j,k)`, where `m_(j,k)`
are the entries of the matrix `M_d` (`TopComb.FaceNumbers.gVectorMatrix d`).

* `TopComb.Polytopes.fVector_eq_faceNumbersOfG`: this formula.
* `TopComb.Polytopes.bijOn_vecMul_gVectorMatrix`: **the McMullen correspondence**, `g ↦ g * M_d` is
  a bijection between the M-sequences `g_0, …, g_⌊d/2⌋` and the f-vectors of the simplicial
  polytopes of dimension `d`; `bijOn_vecMul_gVectorMatrix_vertices` is the version for a given
  number of vertices.
* `TopComb.Polytopes.fVector_le_cyclicFaceNumber`, `fVector_eq_cyclicFaceNumber_iff`: **the upper
  bound theorem** with the case of equality in terms of the g-vector.
* `TopComb.Polytopes.lowerBound_le_fVector`, `lowerBound_eq_fVector_iff`: **the lower bound
  theorem** with the case of equality in terms of the g-vector.
* `TopComb.Polytopes.forall_fVector_le_iff`, `TopComb.Polytopes.forall_le_fVector_iff`: the
  polytopes for which one number `f_(k-1)` is maximal or minimal among all simplicial polytopes of
  the same dimension with the same number of vertices.

## References

* A. Björner, *Partial unimodality for f-vectors of simplicial polytopes and spheres*, in:
  Jerusalem Combinatorics '93, Contemp. Math. 178 (1994), 45–54.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 8.6, pp. 269–271.
-/

@[expose] public section

open Set Convex PreAbstractSimplicialComplex TopComb.Polytope TopComb.FaceNumbers TopComb.GTheorem
open TopComb.SimplicialPolytopes

namespace TopComb.FaceNumbers

variable {d k n : ℕ}

/-! ### Comparison of the numbers that belong to two g-vectors -/

/-- The numbers `f_(k-1)` are monotone in the g-vector. -/
theorem faceNumbersOfG_mono {g g' : ℕ → ℤ} (h : ∀ j, 2 * j ≤ d → g j ≤ g' j) (hk : k ≤ d) :
    faceNumbersOfG d g k ≤ faceNumbersOfG d g' k :=
  Finset.sum_le_sum fun j hj => by
    have hj' : 2 * j ≤ d := by have := Finset.mem_range.1 hj; omega
    exact mul_le_mul_of_nonneg_right (h j hj') (gfEntry_nonneg hj' hk)

/-- If `g_j ≤ g'_j` for all `j`, then the numbers `f_(k-1)` agree if and only if `g_j = g'_j` for
all `j ≤ min k (d / 2)`. -/
theorem faceNumbersOfG_eq_iff_of_le {g g' : ℕ → ℤ} (h : ∀ j, 2 * j ≤ d → g j ≤ g' j)
    (hk : k ≤ d) :
    faceNumbersOfG d g k = faceNumbersOfG d g' k ↔ ∀ j ≤ min k (d / 2), g j = g' j := by
  rw [faceNumbersOfG_eq_sum_min, faceNumbersOfG_eq_sum_min, Finset.sum_eq_sum_iff_of_le]
  · refine ⟨fun h1 j hj => ?_, fun h1 j hj => ?_⟩
    · exact mul_right_cancel₀ (gfEntry_pos (d := d) (by omega) (by omega) hk).ne'
        (h1 j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    · rw [h1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_right (h j (by omega)) (gfEntry_nonneg (by omega) hk)

theorem sum_range_choose_add (m i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), (m + j - 1).choose j = (m + i).choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, Nat.add_sub_cancel, Nat.choose_succ_succ']

/-- The face numbers of the cyclic polytope belong to the g-vector `g_j = binom (n - d - 2 + j) j`.
The number is written with `n - d - 1 + j - 1`, so that it is `0` for `n = d + 1` and `j ≥ 1`. -/
theorem cyclicFaceNumber_eq_faceNumbersOfG (hn : d < n) (hk : k ≤ d) :
    (cyclicFaceNumber n d k : ℤ) =
      faceNumbersOfG d (fun j => (n - d - 1 + j - 1).choose j) k := by
  rw [← sum_choose_mul_eq_faceNumbersOfG (h := fun i => (cyclicHNumber n d i : ℤ))
    (fun i _ => ?_) hk, cyclicFaceNumber,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))]
  · push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Nat.choose_symm_of_eq_add (by omega : d - i = k - i + (d - k))]
  · intro i hi hi'
    rw [Finset.mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega : d - i < d - k)]
    simp
  · rw [cyclicHNumber, show n - d + min i (d - i) - 1 = n - d - 1 + min i (d - i) by omega,
      ← sum_range_choose_add]
    push_cast
    rfl

/-- The face numbers for `g = (1, m, 0, …, 0)`. -/
theorem faceNumbersOfG_truncChoose_one (hd : 2 ≤ d) (m k : ℕ) :
    faceNumbersOfG d (fun j => truncChoose m 1 j) k = gfEntry d 0 k + m * gfEntry d 1 k := by
  rw [faceNumbersOfG, ← Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ d / 2 + 1)),
    Finset.sum_range_succ, Finset.sum_range_one]
  · simp [truncChoose]
  · intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    simp only [truncChoose, ite_eq_right (by omega : ¬j ≤ 1), Nat.cast_zero, zero_mul]

end TopComb.FaceNumbers

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d k : ℕ}

/-! ### The f-vector and the g-vector -/

/-- **The f-vector of a simplicial polytope in terms of the g-vector** (G. M. Ziegler, *Lectures on
Polytopes*, p. 269): `f_(k-1) = ∑ j ≤ d / 2, g_j * m_(j,k)` for `k ≤ d`. -/
theorem fVector_eq_faceNumbersOfG (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) (hk : k ≤ d) :
    (fVector P k : ℤ) = faceNumbersOfG d (gNumber (boundaryComplex P) d) k := by
  rw [fVector_eq_augFaceCount hP hs (hdim ▸ hk)]
  exact augFaceCount_eq_faceNumbersOfG (hNumber_sub_boundaryComplex hP hs hdim hd) hk

/-- `g_1 = n - d - 1`. -/
theorem gNumber_one_boundaryComplex (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) :
    gNumber (boundaryComplex P) d 1 = (P.extremePoints ℝ).ncard - d - 1 := by
  have h := fVector_eq_augFaceCount hP hs (k := 1) (hdim ▸ hd)
  rw [fVector_one hP, augFaceCount_succ] at h
  rw [gNumber, hNumber_zero, hNumber_one hd, h]

/-- **The g-vector of a simplicial polytope is an M-sequence** (R. P. Stanley, 1980), continued by
`0`. -/
theorem exists_isMSequence_gNumber (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 1 ≤ d) :
    ∃ g : ℕ → ℕ, IsMSequence g ∧ (∀ j, d < 2 * j → g j = 0) ∧
      ∀ j, 2 * j ≤ d → gNumber (boundaryComplex P) d j = g j := by
  obtain ⟨-, h0, g, hg, h⟩ :=
    mcMullenConditions_iff.1 (mcMullenConditions_boundaryComplex hP hs hd hdim)
  refine ⟨_, hg.truncate (d / 2), fun j hj => ite_eq_right (by omega), fun j hj => ?_⟩
  rw [ite_eq_left (by omega)]
  cases j with
  | zero => rw [gNumber, h0, hg.zero, Nat.cast_one]
  | succ i => rw [gNumber, h i hj]

/-- **Every M-sequence is the g-vector of a simplicial polytope** (L. J. Billera and C. W. Lee,
1981): for `d ≥ 1` there is a simplicial polytope of dimension `d` in `ℝ^d` with the numbers `g_j`,
`j ≤ d / 2`. -/
theorem exists_isSimplicial_gNumber_eq (hd : 1 ≤ d) {g : ℕ → ℕ} (hg : IsMSequence g) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      ∀ j, 2 * j ≤ d → gNumber (boundaryComplex P) d j = g j := by
  let h : ℕ → ℤ := fun k => ∑ j ∈ Finset.range (min k (d - k) + 1), (g j : ℤ)
  have hstep : ∀ i, 2 * (i + 1) ≤ d → h (i + 1) - h i = g (i + 1) := by
    intro i hi
    simp only [h]
    rw [min_eq_left (by omega), min_eq_left (by omega), Finset.sum_range_succ _ (i + 1)]
    ring
  have hzero : h 0 = g 0 := by simp [h]
  have hmc : McMullenConditions d h := by
    refine mcMullenConditions_iff.2 ⟨fun i hi => ?_, ?_, g, hg, hstep⟩
    · simp only [h]
      rw [Nat.sub_sub_self hi, min_comm]
    · rw [hzero, hg.zero, Nat.cast_one]
  obtain ⟨P, hP, hs, hdim, hh⟩ := (gTheorem_polytope hd h).2 hmc
  refine ⟨P, hP, hs, hdim, fun j hj => ?_⟩
  cases j with
  | zero => rw [gNumber, hh 0 (Nat.zero_le _), hzero]
  | succ i => rw [gNumber, hh _ (by omega), hh _ (by omega), hstep i hj]

/-- The f-vectors of the simplicial polytopes of dimension `d ≥ 1` in terms of M-sequences. -/
theorem exists_fVector_eq_iff (hd : 1 ≤ d) {f : ℕ → ℤ} :
    (∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      ∀ k ≤ d, (fVector P k : ℤ) = f k) ↔
      ∃ g : ℕ → ℕ, IsMSequence g ∧ ∀ k ≤ d, faceNumbersOfG d (fun j => g j) k = f k := by
  constructor
  · rintro ⟨P, hP, hs, hdim, hf⟩
    obtain ⟨g, hg, -, h⟩ := exists_isMSequence_gNumber hP hs hdim hd
    refine ⟨g, hg, fun k hk => ?_⟩
    rw [← hf k hk, fVector_eq_faceNumbersOfG hP hs hdim hd hk]
    exact (faceNumbersOfG_congr h k).symm
  · rintro ⟨g, hg, hf⟩
    obtain ⟨P, hP, hs, hdim, h⟩ := exists_isSimplicial_gNumber_eq hd hg
    refine ⟨P, hP, hs, hdim, fun k hk => ?_⟩
    rw [← hf k hk, fVector_eq_faceNumbersOfG hP hs hdim hd hk]
    exact faceNumbersOfG_congr h k

/-! ### The McMullen correspondence -/

/-- A vector `(g_0, …, g_⌊d/2⌋)` of natural numbers, continued by `0`. -/
def extendVector {m : ℕ} (g : Fin m → ℕ) (j : ℕ) : ℕ := if h : j < m then g ⟨j, h⟩ else 0

theorem extendVector_val {m : ℕ} (g : Fin m → ℕ) (j : Fin m) : extendVector g j = g j :=
  dite_eq_left j.2

theorem vecMul_gVectorMatrix_extendVector (d : ℕ) (g : Fin (d / 2 + 1) → ℕ) (k : Fin (d + 1)) :
    Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d) k =
      faceNumbersOfG d (fun j => extendVector g j) k := by
  rw [← vecMul_gVectorMatrix]
  simp only [extendVector_val]

/-- The map `g ↦ g * M_d` is injective. -/
theorem vecMul_gVectorMatrix_injective (d : ℕ) :
    Function.Injective fun g : Fin (d / 2 + 1) → ℕ =>
      Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d) := by
  intro g g' h
  ext j
  have h1 := eq_of_faceNumbersOfG_eq (d := d) (g := fun j => (extendVector g j : ℤ))
    (g' := fun j => (extendVector g' j : ℤ)) (fun k hk => ?_) (j := j) (by have := j.2; omega)
  · rw [extendVector_val, extendVector_val] at h1
    exact_mod_cast h1
  · have h2 := congrFun h ⟨k, by omega⟩
    simp only [vecMul_gVectorMatrix_extendVector] at h2
    exact h2

/-- **The McMullen correspondence** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 8.36), without
the condition on the number of vertices. For `d ≥ 1` the map `g ↦ g * M_d` is a bijection between
the vectors `(g_0, …, g_⌊d/2⌋)` of natural numbers that are M-sequences and the f-vectors
`(f_(-1), …, f_(d-1))` of the simplicial polytopes of dimension `d`. -/
theorem bijOn_vecMul_gVectorMatrix (hd : 1 ≤ d) :
    Set.BijOn (fun g : Fin (d / 2 + 1) → ℕ =>
        Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d))
      {g | IsMSequence (extendVector g)}
      {f | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧
        affineDim P = d ∧ ∀ k, f k = fVector P k} := by
  refine ⟨fun g hg => ?_, (vecMul_gVectorMatrix_injective d).injOn, ?_⟩
  · obtain ⟨P, hP, hs, hdim, h⟩ := (exists_fVector_eq_iff hd).2 ⟨_, hg, fun k _ => rfl⟩
    refine ⟨P, hP, hs, hdim, fun k => ?_⟩
    rw [h k (Nat.lt_succ_iff.1 k.2)]
    exact vecMul_gVectorMatrix_extendVector d g k
  · rintro f ⟨P, hP, hs, hdim, hf⟩
    obtain ⟨g, hg, hg0, h⟩ := exists_isMSequence_gNumber hP hs hdim hd
    have hext : extendVector (fun j : Fin (d / 2 + 1) => g j) = g := by
      ext j
      rw [extendVector]
      split_ifs with hj
      · rfl
      · exact (hg0 j (by omega)).symm
    refine ⟨fun j => g j, by rwa [mem_ofPred_eq, hext], ?_⟩
    ext k
    dsimp only
    rw [vecMul_gVectorMatrix_extendVector, hext, hf,
      fVector_eq_faceNumbersOfG hP hs hdim hd (Nat.lt_succ_iff.1 k.2)]
    exact (faceNumbersOfG_congr h k).symm

/-- **The McMullen correspondence** (G. M. Ziegler, *Lectures on Polytopes*, Theorem 8.36). For
`d ≥ 2` the map `g ↦ g * M_d` is a bijection between the M-sequences `(g_0, …, g_⌊d/2⌋)` with
`g_1 = n - d - 1` and the f-vectors `(f_(-1), …, f_(d-1))` of the simplicial polytopes of dimension
`d` with `n` vertices. -/
theorem bijOn_vecMul_gVectorMatrix_vertices (hd : 2 ≤ d) (n : ℕ) :
    Set.BijOn (fun g : Fin (d / 2 + 1) → ℕ =>
        Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d))
      {g | IsMSequence (extendVector g) ∧ g ⟨1, by omega⟩ + d + 1 = n}
      {f | ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧
        affineDim P = d ∧ (P.extremePoints ℝ).ncard = n ∧ ∀ k, f k = fVector P k} := by
  have hbij := bijOn_vecMul_gVectorMatrix (by omega : 1 ≤ d)
  have hcount : ∀ g : Fin (d / 2 + 1) → ℕ, IsMSequence (extendVector g) →
      Matrix.vecMul (fun j => (g j : ℤ)) (gVectorMatrix d) ⟨1, by omega⟩ =
        g ⟨1, by omega⟩ + d + 1 := by
    intro g hg
    rw [vecMul_gVectorMatrix_extendVector]
    dsimp only
    rw [faceNumbersOfG_one hd, hg.zero, extendVector, dite_eq_left (by omega)]
    push_cast
    ring
  refine ⟨fun g hg => ?_, hbij.injOn.mono fun g hg => hg.1, ?_⟩
  · obtain ⟨P, hP, hs, hdim, h⟩ := hbij.mapsTo hg.1
    refine ⟨P, hP, hs, hdim, ?_, h⟩
    have h1 := h ⟨1, by omega⟩
    dsimp only at h1
    rw [hcount g hg.1, fVector_one hP] at h1
    rw [← hg.2]
    exact_mod_cast h1.symm
  · rintro f ⟨P, hP, hs, hdim, hn, h⟩
    obtain ⟨g, hg, rfl⟩ := hbij.surjOn ⟨P, hP, hs, hdim, h⟩
    refine ⟨g, ⟨hg, ?_⟩, rfl⟩
    have h1 := h ⟨1, by omega⟩
    dsimp only at h1
    rw [hcount g hg, fVector_one hP, hn] at h1
    exact_mod_cast h1

/-! ### Upper and lower bounds -/

/-- The bounds `0 ≤ g_j ≤ binom (n - d - 2 + j) j` for a simplicial polytope of dimension `d ≥ 2`
with `n` vertices, and the values of `g_0` and `g_1`. -/
theorem gNumber_bounds (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 2 ≤ d) {j : ℕ} (hj : 2 * j ≤ d) :
    (truncChoose ((P.extremePoints ℝ).ncard - d - 1) 1 j : ℤ) ≤ gNumber (boundaryComplex P) d j ∧
      gNumber (boundaryComplex P) d j ≤
        ((P.extremePoints ℝ).ncard - d - 1 + j - 1).choose j := by
  obtain ⟨g, hg, -, h⟩ := exists_isMSequence_gNumber hP hs hdim (by omega)
  have hn := affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (by omega : 1 ≤ affineDim P))
  have h1 : g 1 = (P.extremePoints ℝ).ncard - d - 1 := by
    have h2 := gNumber_one_boundaryComplex hP hs hdim (by omega)
    rw [h 1 (by omega)] at h2
    omega
  rw [h j hj]
  constructor
  · rw [truncChoose, Nat.cast_le]
    split_ifs with h3
    · interval_cases j
      · rw [hg.zero, Nat.choose_zero_right]
      · rw [Nat.choose_one_right, h1]
    · exact Nat.zero_le _
  · rw [← h1, Nat.cast_le, ← Nat.multichoose_eq]
    exact hg.le_multichoose j

/-- **The upper bound theorem from the g-theorem** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 8.38): `f_(k-1) ≤ f_(k-1)(C_d(n))` for a simplicial polytope of dimension `d` with `n`
vertices. -/
theorem fVector_le_cyclicFaceNumber (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) (hk : k ≤ d) :
    fVector P k ≤ cyclicFaceNumber (P.extremePoints ℝ).ncard d k := by
  have hn := affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (by omega : 1 ≤ affineDim P))
  zify
  rw [cyclicFaceNumber_eq_faceNumbersOfG (by omega) hk,
    fVector_eq_faceNumbersOfG hP hs hdim (by omega) hk]
  exact faceNumbersOfG_mono (fun j hj => (gNumber_bounds hP hs hdim hd hj).2) hk

/-- **The case of equality in the upper bound theorem** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 8.38): `f_(k-1) = f_(k-1)(C_d(n))` holds if and only if `g_j = binom (n - d - 2 + j) j`
for all `j ≤ min k (d / 2)`. -/
theorem fVector_eq_cyclicFaceNumber_iff (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) (hk : k ≤ d) :
    fVector P k = cyclicFaceNumber (P.extremePoints ℝ).ncard d k ↔
      ∀ j ≤ min k (d / 2), gNumber (boundaryComplex P) d j =
        ((P.extremePoints ℝ).ncard - d - 1 + j - 1).choose j := by
  have hn := affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (by omega : 1 ≤ affineDim P))
  rw [← Nat.cast_inj (R := ℤ), cyclicFaceNumber_eq_faceNumbersOfG (by omega) hk,
    fVector_eq_faceNumbersOfG hP hs hdim (by omega) hk]
  exact faceNumbersOfG_eq_iff_of_le (fun j hj => (gNumber_bounds hP hs hdim hd hj).2) hk

/-- **The lower bound theorem from the g-theorem** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 8.38): `f_(k-1) ≥ m_(0,k) + (n - d - 1) m_(1,k)` for a simplicial polytope of dimension
`d` with `n` vertices. -/
theorem lowerBound_le_fVector (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) (hk : k ≤ d) :
    gfEntry d 0 k + ((P.extremePoints ℝ).ncard - d - 1 : ℕ) * gfEntry d 1 k ≤ fVector P k := by
  rw [← faceNumbersOfG_truncChoose_one hd, fVector_eq_faceNumbersOfG hP hs hdim (by omega) hk]
  exact faceNumbersOfG_mono (fun j hj => (gNumber_bounds hP hs hdim hd hj).1) hk

/-- **The case of equality in the lower bound theorem** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 8.38): equality for `f_(k-1)` holds if and only if `g_j = 0` for
`2 ≤ j ≤ min k (d / 2)`. -/
theorem lowerBound_eq_fVector_iff (hP : IsPolytope P) (hs : IsSimplicial P)
    (hdim : affineDim P = d) (hd : 2 ≤ d) (hk : k ≤ d) :
    gfEntry d 0 k + ((P.extremePoints ℝ).ncard - d - 1 : ℕ) * gfEntry d 1 k = fVector P k ↔
      ∀ j, 2 ≤ j → j ≤ min k (d / 2) → gNumber (boundaryComplex P) d j = 0 := by
  rw [← faceNumbersOfG_truncChoose_one hd, fVector_eq_faceNumbersOfG hP hs hdim (by omega) hk,
    faceNumbersOfG_eq_iff_of_le (fun j hj => (gNumber_bounds hP hs hdim hd hj).1) hk]
  refine ⟨fun h j hj hj' => ?_, fun h j hj => ?_⟩
  · rw [← h j hj', truncChoose, ite_eq_right (by omega), Nat.cast_zero]
  · by_cases hj2 : 2 ≤ j
    · rw [h j hj2 hj, truncChoose, ite_eq_right (by omega), Nat.cast_zero]
    · have h1 := (gNumber_bounds hP hs hdim hd (by omega : 2 * j ≤ d))
      refine le_antisymm h1.1 (h1.2.trans_eq ?_)
      rw [truncChoose, ite_eq_left (by omega)]
      interval_cases j
      · simp
      · simp

/-- For an M-sequence with `g_1 = m` and `d ≥ 2` there is a simplicial polytope of dimension `d`
with `d + 1 + m` vertices, whose f-vector is `g * M_d`. -/
theorem exists_isSimplicial_fVector_eq (hd : 2 ≤ d) {g : ℕ → ℕ} (hg : IsMSequence g) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), IsPolytope P ∧ IsSimplicial P ∧ affineDim P = d ∧
      (P.extremePoints ℝ).ncard = d + 1 + g 1 ∧
      ∀ k ≤ d, (fVector P k : ℤ) = faceNumbersOfG d (fun j => g j) k := by
  obtain ⟨P, hP, hs, hdim, h⟩ := exists_isSimplicial_gNumber_eq (by omega : 1 ≤ d) hg
  have h1 := gNumber_one_boundaryComplex hP hs hdim (by omega)
  rw [h 1 (by omega)] at h1
  refine ⟨P, hP, hs, hdim, by omega, fun k hk => ?_⟩
  rw [fVector_eq_faceNumbersOfG hP hs hdim (by omega) hk]
  exact faceNumbersOfG_congr h k

/-- **The polytopes with the largest number of faces of dimension `k - 1`** (G. M. Ziegler,
*Lectures on Polytopes*, Corollary 8.38). Let `P` be a simplicial polytope of dimension `d ≥ 2` with
`n` vertices, and `k ≤ d`. The number `f_(k-1)(P)` is the maximum over all simplicial polytopes of
dimension `d` with `n` vertices if and only if `g_j = binom (n - d - 2 + j) j` for all
`j ≤ min k (d / 2)`. -/
theorem forall_fVector_le_iff (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 2 ≤ d) (hk : k ≤ d) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q → IsSimplicial Q → affineDim Q = d →
        (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard → fVector Q k ≤ fVector P k) ↔
      ∀ j ≤ min k (d / 2), gNumber (boundaryComplex P) d j =
        ((P.extremePoints ℝ).ncard - d - 1 + j - 1).choose j := by
  have hn := affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (by omega : 1 ≤ affineDim P))
  rw [← fVector_eq_cyclicFaceNumber_iff hP hs hdim hd hk]
  refine ⟨fun h => (fVector_le_cyclicFaceNumber hP hs hdim hd hk).antisymm ?_,
    fun h Q hQ hQs hQdim hQn => ?_⟩
  · obtain ⟨Q, hQ, hQs, hQdim, hQn, hQf⟩ := exists_isSimplicial_fVector_eq hd
      (isMSequence_choose_add ((P.extremePoints ℝ).ncard - d - 1))
    rw [Nat.add_sub_cancel, Nat.choose_one_right] at hQn
    refine le_trans (le_of_eq ?_) (h Q hQ hQs hQdim (by omega))
    have h1 := hQf k hk
    rw [← cyclicFaceNumber_eq_faceNumbersOfG (by omega) hk] at h1
    exact_mod_cast h1.symm
  · rw [h, ← hQn]
    exact fVector_le_cyclicFaceNumber hQ hQs hQdim hd hk

/-- **The polytopes with the smallest number of faces of dimension `k - 1`** (G. M. Ziegler,
*Lectures on Polytopes*, Corollary 8.38). Let `P` be a simplicial polytope of dimension `d ≥ 2` with
`n` vertices, and `k ≤ d`. The number `f_(k-1)(P)` is the minimum over all simplicial polytopes of
dimension `d` with `n` vertices if and only if `g_j = 0` for `2 ≤ j ≤ min k (d / 2)`. -/
theorem forall_le_fVector_iff (hP : IsPolytope P) (hs : IsSimplicial P) (hdim : affineDim P = d)
    (hd : 2 ≤ d) (hk : k ≤ d) :
    (∀ Q : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Q → IsSimplicial Q → affineDim Q = d →
        (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard → fVector P k ≤ fVector Q k) ↔
      ∀ j, 2 ≤ j → j ≤ min k (d / 2) → gNumber (boundaryComplex P) d j = 0 := by
  have hn := affineDim_lt_ncard_extremePoints hP
    (nonempty_of_affineDim_pos (by omega : 1 ≤ affineDim P))
  rw [← lowerBound_eq_fVector_iff hP hs hdim hd hk]
  refine ⟨fun h => (lowerBound_le_fVector hP hs hdim hd hk).antisymm ?_,
    fun h Q hQ hQs hQdim hQn => ?_⟩
  · obtain ⟨Q, hQ, hQs, hQdim, hQn, hQf⟩ := exists_isSimplicial_fVector_eq hd
      (isMSequence_truncChoose ((P.extremePoints ℝ).ncard - d - 1) 1)
    rw [truncChoose, ite_eq_left le_rfl, Nat.choose_one_right] at hQn
    rw [← faceNumbersOfG_truncChoose_one hd, ← hQf k hk, Nat.cast_le]
    exact h Q hQ hQs hQdim (by omega)
  · rw [← Nat.cast_le (α := ℤ), ← h, ← hQn]
    exact lowerBound_le_fVector hQ hQs hQdim hd hk

end TopComb.Polytopes
