module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import TopComb.RealAlg.SignPatterns
public import TopComb.VCDimension.Basic

/-!
# The VC dimension of polytopes with few vertices

Let `k ≥ 2` and `d ≥ 1`. The family of the convex hulls of at most `k` points of `ℝ^d` has
Vapnik–Chervonenkis dimension at most `8 d² k log₂ k`. This is the theorem of A. Kupavskii, *The
VC-dimension of k-vertex d-polytopes*, arXiv:2004.04841, which answers a question of P. Long and
M. Warmuth. For `k = 1` the bound is `0`, while the dimension is `1`
(`not_vcDimLE_zero_vertexPolytopes_one`), so the assumption `k ≥ 2` cannot be omitted.

As in the paper, the points of a finite set `A` that lie in the convex hull of `k` points are
determined by the signs of determinants in the coordinates of these points, and the number of sign
patterns of polynomials is bounded by `RealAlg.ncard_signPatterns_le`. We use homogeneous
coordinates `(1, p)`. The signs describe the convex hull of `d + 1` points if these points are
affinely independent (`mem_convexHull_iff_sign_det`), but not in general
(`exists_det_eq_zero_notMem_convexHull`). Therefore we add the vertices of a fixed simplex: every
affinely independent subset of the `k` points is completed to `d + 1` affinely independent points
by some of these vertices, and `p` lies in the hull of the subset if and only if its barycentric
coordinates are nonnegative and vanish at the additional vertices
(`mem_convexHull_range_iff_exists_det`).

For `k = 2` and for `d = 1` the sets are contained in lines, and the dimension is at most two.

## Main results

* `card_le_of_isShattered_vertexPolytopes`, `vcDimLE_vertexPolytopes`: the bound `8 d² k log₂ k`
* `mem_convexHull_iff_sign_det`: the description of a simplex by signs
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TopComb.AbstractConvexity TopComb.RealAlg

namespace TopComb.VCDimension

/-- The polytopes with at most `k` vertices: the convex hulls of at most `k` points of `ℝ^d`. -/
def vertexPolytopes (d k : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {S | ∃ T : Finset (EuclideanSpace ℝ (Fin d)), #T ≤ k ∧ S = convexHull ℝ T}

variable {d k : ℕ}

/-! ### Homogeneous coordinates -/

/-- The homogeneous coordinates `(1, p)` of a point `p` of `ℝ^d`. -/
def homog (p : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ := Fin.cons 1 fun j => p j

@[simp] theorem homog_zero (p : EuclideanSpace ℝ (Fin d)) : homog p 0 = 1 := rfl

@[simp] theorem homog_succ (p : EuclideanSpace ℝ (Fin d)) (j : Fin d) : homog p j.succ = p j := rfl

theorem homog_eq_sum_iff {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (p : ι → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    homog a = ∑ i ∈ s, c i • homog (p i) ↔ ∑ i ∈ s, c i = 1 ∧ ∑ i ∈ s, c i • p i = a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrFun h 0
      simpa using this.symm
    · ext j
      have := congrFun h j.succ
      simpa using this.symm
  · rintro ⟨h1, rfl⟩
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h1.symm
    · simp

/-- If the determinant of a matrix is not zero, every vector is a linear combination of the rows. -/
theorem exists_eq_sum_smul_row {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0)
    (v : Fin n → ℝ) : ∃ c : Fin n → ℝ, v = ∑ s, c s • M s := by
  refine ⟨Matrix.vecMul v M⁻¹, ?_⟩
  rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), Matrix.vecMul_one]

/-- **A simplex described by signs** (compare Claim 1 of A. Kupavskii, *The VC-dimension of
k-vertex d-polytopes*, arXiv:2004.04841). Let `y 0, …, y d` be affinely independent, so that the
determinant of their homogeneous coordinates is not zero. A point `a` lies in their convex hull if
and only if for every `s` the determinant for the simplex with `a` in place of `y s` is zero or has
the same sign as the determinant for `y`. -/
theorem mem_convexHull_iff_sign_det (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hy : (Matrix.of fun s => homog (y s)).det ≠ 0) (a : EuclideanSpace ℝ (Fin d)) :
    a ∈ convexHull ℝ (Set.range y) ↔
      ∀ s, SignType.sign ((Matrix.of fun s => homog (y s)).updateRow s (homog a)).det =
          SignType.sign (Matrix.of fun s => homog (y s)).det ∨
        ((Matrix.of fun s => homog (y s)).updateRow s (homog a)).det = 0 := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun s => homog (y s) with hM
  have hdet : ∀ c : Fin (d + 1) → ℝ, homog a = ∑ s, c s • homog (y s) → ∀ s,
      (M.updateRow s (homog a)).det = c s * M.det := by
    intro c hc s
    rw [hc]
    exact Matrix.det_updateRow_sum M s c
  obtain ⟨c, hc⟩ : ∃ c : Fin (d + 1) → ℝ, homog a = ∑ s, c s • homog (y s) :=
    exists_eq_sum_smul_row hy (homog a)
  obtain ⟨hc1, hca⟩ := (homog_eq_sum_iff _ _ _ _).1 hc
  have hsign : ∀ s, (SignType.sign (M.updateRow s (homog a)).det = SignType.sign M.det ∨
      (M.updateRow s (homog a)).det = 0) ↔ 0 ≤ c s := by
    intro s
    rw [hdet c hc s, sign_mul]
    rcases lt_trichotomy (c s) 0 with h | h | h
    · rcases hy.lt_or_gt with h2 | h2 <;>
        simp [sign_neg h, sign_neg, sign_pos, h2, h.ne, hy, h.not_ge]
    · simp [h]
    · simp [sign_pos h, h.le]
  simp only [hsign]
  constructor
  · intro ha s
    classical
    have hinj : Function.Injective y := fun i j hij => by
      by_contra hne
      exact hy (Matrix.det_zero_of_row_eq hne (congrArg homog hij))
    rw [← Set.image_univ, ← coe_univ, ← coe_image] at ha
    obtain ⟨w, hw0, hw1, hwa⟩ := mem_convexHull'.1 ha
    rw [sum_image fun i _ j _ h => hinj h] at hw1 hwa
    have h1 := hdet _ ((homog_eq_sum_iff univ (fun s => w (y s)) y a).2 ⟨hw1, hwa⟩) s
    rw [hdet c hc s] at h1
    rw [mul_right_cancel₀ hy h1]
    exact hw0 _ (mem_image_of_mem y (mem_univ s))
  · intro h
    rw [← hca]
    exact (convex_convexHull ℝ _).sum_mem (fun s _ => h s) hc1
      fun s _ => subset_convexHull ℝ _ (Set.mem_range_self s)

/-- For points that are not affinely independent the signs of the determinants do not describe the
convex hull: in dimension at least two there are `d + 1` points and a point outside of their convex
hull such that all these determinants are zero. -/
theorem exists_det_eq_zero_notMem_convexHull (hd : 2 ≤ d) :
    ∃ (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)),
      a ∉ convexHull ℝ (Set.range y) ∧ (Matrix.of fun s => homog (y s)).det = 0 ∧
      ∀ s, ((Matrix.of fun s => homog (y s)).updateRow s (homog a)).det = 0 := by
  refine ⟨fun _ => 0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_, ?_, fun s => ?_⟩
  · rw [Set.range_const, convexHull_singleton, Set.mem_singleton_iff]
    simp
  · exact Matrix.det_zero_of_row_eq (i := 0) (j := Fin.last d)
      (by simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega) rfl
  · obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin (d + 1), i ≠ j ∧ i ≠ s ∧ j ≠ s := by
      have h1 : 1 < #(univ.erase s) := by
        rw [card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h1
      exact ⟨i, j, hij, ne_of_mem_erase hi, ne_of_mem_erase hj⟩
    refine Matrix.det_zero_of_row_eq hij ?_
    rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hj]
    rfl

/-! ### The convex hull of `k` points -/

/-- The vertices of a fixed simplex of `ℝ^d`: the origin and the unit vectors. -/
def simplexVertex (d : ℕ) (s : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => if s = j.succ then 1 else 0

/-- The points `y i`, completed by the vertices of the fixed simplex: `τ s = some i` stands for the
point `y i`, and `τ s = none` for the vertex `s` of the simplex. -/
def completed (y : Fin k → EuclideanSpace ℝ (Fin d)) (τ : Fin (d + 1) → Option (Fin k))
    (s : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  (τ s).elim (simplexVertex d s) y

/-- The matrix of the homogeneous coordinates of the points `completed y τ`. -/
def completedMatrix (y : Fin k → EuclideanSpace ℝ (Fin d)) (τ : Fin (d + 1) → Option (Fin k)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun s => homog (completed y τ s)

theorem completedMatrix_apply (y : Fin k → EuclideanSpace ℝ (Fin d))
    (τ : Fin (d + 1) → Option (Fin k)) (s : Fin (d + 1)) :
    completedMatrix y τ s = homog ((τ s).elim (simplexVertex d s) y) := rfl

theorem det_completedMatrix_none (y : Fin k → EuclideanSpace ℝ (Fin d)) :
    (completedMatrix y fun _ => none).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine prod_eq_one fun s _ => ?_
    refine Fin.cases ?_ (fun j => ?_) s <;> simp [completedMatrix, completed, simplexVertex]
  · intro s j hsj
    change s < j at hsj
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hsj)
    simp [completedMatrix, completed, simplexVertex, hsj.ne]

/-- Affinely independent points can be completed to `d + 1` affinely independent points. -/
theorem exists_det_completedMatrix_ne_zero (y : Fin k → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin k)) (hI : LinearIndepOn ℝ (fun i => homog (y i)) (I : Set (Fin k))) :
    ∃ τ : Fin (d + 1) → Option (Fin k), (completedMatrix y τ).det ≠ 0 ∧
      (∀ s i, τ s = some i → i ∈ I) ∧ ∀ i ∈ I, ∃ s, τ s = some i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => none, by simp [det_completedMatrix_none], by simp, by simp⟩
  | insert i I hi ih =>
    rw [coe_insert, linearIndepOn_insert (by simpa using hi)] at hI
    obtain ⟨τ, hτ, h1, h2⟩ := ih hI.1
    set M := completedMatrix y τ with hM
    -- the point `y i` in the basis given by `τ`
    obtain ⟨c, hc⟩ : ∃ c : Fin (d + 1) → ℝ, homog (y i) = ∑ s, c s • M s :=
      exists_eq_sum_smul_row hτ _
    obtain ⟨s, hs, hcs⟩ : ∃ s, τ s = none ∧ c s ≠ 0 := by
      by_contra! hcon
      refine hI.2 ?_
      rw [hc]
      refine Submodule.sum_mem _ fun s _ => ?_
      cases h3 : τ s with
      | none => rw [hcon s h3, zero_smul]; exact Submodule.zero_mem _
      | some l =>
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h1 s l h3, ?_⟩)
        simp [hM, completedMatrix_apply, h3]
    refine ⟨Function.update τ s (some i), ?_, ?_, ?_⟩
    · have h3 : completedMatrix y (Function.update τ s (some i)) =
          M.updateRow s (homog (y i)) := by
        funext t
        by_cases hts : t = s
        · rw [hts, Matrix.updateRow_self]
          simp [completedMatrix_apply]
        · rw [Matrix.updateRow_ne hts]
          simp [hM, completedMatrix_apply, Function.update_of_ne hts]
      rw [h3, hc, Matrix.det_updateRow_sum]
      exact mul_ne_zero hcs hτ
    · intro t l htl
      by_cases hts : t = s
      · rw [hts, Function.update_self, Option.some.injEq] at htl
        exact htl ▸ mem_insert_self _ _
      · rw [Function.update_of_ne hts] at htl
        exact mem_insert_of_mem (h1 t l htl)
    · intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · exact ⟨s, Function.update_self _ _ _⟩
      · obtain ⟨t, ht⟩ := h2 l hl
        refine ⟨t, ?_⟩
        rw [Function.update_of_ne]
        · exact ht
        · rintro rfl
          rw [hs] at ht
          exact Option.some_ne_none _ ht.symm

/-- **The convex hull of `k` points described by signs.** A point `a` lies in the convex hull of the
points `y i` if and only if for some completion `τ` with nonzero determinant the barycentric
coordinates of `a` are nonnegative and vanish at the vertices of the fixed simplex. -/
theorem mem_convexHull_range_iff_exists_det (y : Fin k → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) :
    a ∈ convexHull ℝ (Set.range y) ↔ ∃ τ : Fin (d + 1) → Option (Fin k),
      (completedMatrix y τ).det ≠ 0 ∧ ∀ s,
        (((completedMatrix y τ).updateRow s (homog a)).det = 0 ∨ τ s ≠ none ∧
          SignType.sign ((completedMatrix y τ).updateRow s (homog a)).det =
            SignType.sign (completedMatrix y τ).det) := by
  classical
  constructor
  · intro ha
    rw [convexHull_eq_union] at ha
    simp only [Set.mem_iUnion] at ha
    obtain ⟨t, ht, hti, hat⟩ := ha
    have : Nonempty (Fin k) := by
      obtain ⟨p, hp⟩ := convexHull_nonempty_iff.1 ⟨a, hat⟩
      exact ⟨(ht hp).choose⟩
    -- choose one index for each point
    choose! f hf using fun p (hp : p ∈ t) => ht hp
    set I := t.image f with hI
    have hyI : ∀ i ∈ I, y i ∈ t ∧ f (y i) = i := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
      rw [hf p hp]
      exact ⟨hp, rfl⟩
    obtain ⟨w, hw0, hw1, hwa⟩ := mem_convexHull'.1 hat
    have hinj : Set.InjOn f t := fun p hp q hq h => by rw [← hf p hp, h, hf q hq]
    have hlin : LinearIndepOn ℝ (fun i => homog (y i)) (I : Set (Fin k)) := by
      rw [linearIndepOn_finset_iff]
      intro g hg i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
      rw [hI, sum_image hinj, sum_congr rfl fun q hq => by rw [hf q hq]] at hg
      have h1 : ∑ q : t, g (f q) = 0 := by
        rw [sum_coe_sort t fun q => g (f q)]
        have := congrFun hg 0
        simpa using this
      have h2 : ∑ q : t, g (f q) • (q : EuclideanSpace ℝ (Fin d)) = 0 := by
        rw [sum_coe_sort t fun q => g (f q) • q]
        ext j
        have := congrFun hg j.succ
        simpa using this
      refine hti univ (fun q => g (f q)) h1 ?_ ⟨p, hp⟩ (mem_univ _)
      rw [weightedVSub_eq_linear_combination _ h1, h2]
    obtain ⟨τ, hτ, h1, h2⟩ := exists_det_completedMatrix_ne_zero y I hlin
    refine ⟨τ, hτ, ?_⟩
    have hτinj : ∀ s s' i, τ s = some i → τ s' = some i → s = s' := by
      intro s s' i hs hs'
      by_contra hne
      refine hτ (Matrix.det_zero_of_row_eq hne ?_)
      simp [completedMatrix_apply, hs, hs']
    have hsum : homog a = ∑ s, ((τ s).elim 0 fun i => w (y i)) • completedMatrix y τ s := by
      have h3 : homog a = ∑ p ∈ t, w p • homog p :=
        (homog_eq_sum_iff t w (fun p => p) a).2 ⟨hw1, hwa⟩
      rw [h3]
      symm
      rw [← sum_filter_add_sum_filter_not univ (fun s => τ s = none), sum_eq_zero, zero_add]
      · choose! g hg using h2
        refine sum_bij' (fun s _ => (τ s).elim 0 y) (fun p _ => g (f p)) ?_ ?_ ?_ ?_ ?_
        · intro s hs
          obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hs).2
          simpa [hi] using (hyI i (h1 s i hi)).1
        · intro p hp
          have := hg (f p) (mem_image_of_mem f hp)
          simp [this]
        · intro s hs
          obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hs).2
          have h4 := hyI i (h1 s i hi)
          simp only [hi, Option.elim, h4.2]
          exact hτinj _ _ i (hg i (h1 s i hi)) hi
        · intro p hp
          have := hg (f p) (mem_image_of_mem f hp)
          simp [this, hf p hp]
        · intro s hs
          obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hs).2
          simp [completedMatrix_apply, hi]
      · intro s hs
        simp [(mem_filter.1 hs).2]
    intro s
    rw [hsum, Matrix.det_updateRow_sum, smul_eq_mul]
    cases hs : τ s with
    | none => exact Or.inl (by simp)
    | some i =>
      rcases (hw0 (y i) (hyI i (h1 s i hs)).1).eq_or_lt with h3 | h3
      · exact Or.inl (by simp [← h3])
      · refine Or.inr ⟨by simp, ?_⟩
        simp only [Option.elim]
        rw [sign_mul, sign_pos h3, one_mul]
  · rintro ⟨τ, hτ, h⟩
    set M := completedMatrix y τ with hM
    obtain ⟨c, hc⟩ : ∃ c : Fin (d + 1) → ℝ, homog a = ∑ s, c s • M s :=
      exists_eq_sum_smul_row hτ _
    have hdet : ∀ s, (M.updateRow s (homog a)).det = c s * M.det := fun s => by
      rw [hc, Matrix.det_updateRow_sum, smul_eq_mul]
    obtain ⟨hc1, hca⟩ := (homog_eq_sum_iff univ c (completed y τ) a).1 hc
    have h0 : ∀ s, c s = 0 ∨ τ s ≠ none ∧ 0 < c s := by
      intro s
      rcases h s with h1 | ⟨h1, h2⟩
      · rw [hdet] at h1
        exact Or.inl ((mul_eq_zero.1 h1).resolve_right hτ)
      · refine Or.inr ⟨h1, ?_⟩
        rw [hdet, sign_mul] at h2
        have h3 : SignType.sign M.det ≠ 0 := sign_ne_zero.2 hτ
        exact sign_eq_one_iff.1 (by
          revert h2 h3
          generalize SignType.sign (c s) = u
          generalize SignType.sign M.det = v
          revert u v
          decide)
    rw [← hca, ← sum_filter_add_sum_filter_not univ (fun s => τ s = none), sum_eq_zero, zero_add]
    · refine (convex_convexHull ℝ _).sum_mem (fun s _ => ?_) ?_ fun s hs => ?_
      · rcases h0 s with h1 | h1
        · exact h1.ge
        · exact h1.2.le
      · have h1 := sum_filter_add_sum_filter_not univ (fun s => τ s = none) c
        rwa [sum_eq_zero fun s hs => (h0 s).resolve_right fun h1 => h1.1 (mem_filter.1 hs).2,
          zero_add, hc1] at h1
      · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hs).2
        refine subset_convexHull ℝ _ ⟨i, ?_⟩
        simp [completed, hi]
    · intro s hs
      rw [(h0 s).resolve_right fun h1 => h1.1 (mem_filter.1 hs).2, zero_smul]

/-! ### The polynomials -/

/-- The homogeneous coordinates of the points `completed y τ` as polynomials in the coordinates of
the points `y i`. -/
def polyMatrix (d k : ℕ) (τ : Fin (d + 1) → Option (Fin k)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial (Fin k × Fin d) ℝ) :=
  Matrix.of fun s => Fin.cons 1 fun j =>
    (τ s).elim (C (simplexVertex d s j)) fun i => X (i, j)

/-- The homogeneous coordinates of a fixed point as constant polynomials. -/
def polyRow (k : ℕ) (a : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1) → MvPolynomial (Fin k × Fin d) ℝ :=
  Fin.cons 1 fun j => C (a j)

theorem eval_det_polyMatrix (y : Fin k → EuclideanSpace ℝ (Fin d))
    (τ : Fin (d + 1) → Option (Fin k)) :
    eval (fun p => y p.1 p.2) (polyMatrix d k τ).det = (completedMatrix y τ).det := by
  rw [RingHom.map_det]
  congr 1
  ext s j
  rw [completedMatrix_apply]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [polyMatrix]
  · cases h : τ s <;> simp [polyMatrix, h]

theorem eval_det_updateRow_polyMatrix (y : Fin k → EuclideanSpace ℝ (Fin d))
    (τ : Fin (d + 1) → Option (Fin k)) (s : Fin (d + 1)) (a : EuclideanSpace ℝ (Fin d)) :
    eval (fun p => y p.1 p.2) ((polyMatrix d k τ).updateRow s (polyRow k a)).det =
      ((completedMatrix y τ).updateRow s (homog a)).det := by
  rw [RingHom.map_det]
  congr 1
  ext t j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hts : t = s
  · rw [hts, Matrix.updateRow_self, Matrix.updateRow_self]
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [polyRow]
  · rw [Matrix.updateRow_ne hts, Matrix.updateRow_ne hts, completedMatrix_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [polyMatrix]
    · cases h : τ t <;> simp [polyMatrix, h]

/-- A determinant with constants in the first column and entries of degree at most one in the other
`d` columns has degree at most `d`. -/
theorem totalDegree_det_le {σ : Type*} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) (MvPolynomial σ ℝ))
    (h0 : ∀ s, (M s 0).totalDegree = 0) (h1 : ∀ s (j : Fin d), (M s j.succ).totalDegree ≤ 1) :
    M.det.totalDegree ≤ d := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun π _ => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  rw [Fin.sum_univ_succ, h0, zero_add]
  exact (sum_le_sum fun j _ => h1 _ j).trans (by simp)

theorem totalDegree_det_polyMatrix_le (τ : Fin (d + 1) → Option (Fin k)) :
    (polyMatrix d k τ).det.totalDegree ≤ d := by
  refine totalDegree_det_le _ (fun s => by simp [polyMatrix]) fun s j => ?_
  cases h : τ s <;> simp [polyMatrix, h]

theorem totalDegree_det_updateRow_polyMatrix_le (τ : Fin (d + 1) → Option (Fin k))
    (s : Fin (d + 1)) (a : EuclideanSpace ℝ (Fin d)) :
    ((polyMatrix d k τ).updateRow s (polyRow k a)).det.totalDegree ≤ d := by
  refine totalDegree_det_le _ (fun t => ?_) fun t j => ?_
  · by_cases hts : t = s
    · rw [hts, Matrix.updateRow_self]
      simp [polyRow]
    · rw [Matrix.updateRow_ne hts]
      simp [polyMatrix]
  · by_cases hts : t = s
    · rw [hts, Matrix.updateRow_self]
      simp [polyRow]
    · rw [Matrix.updateRow_ne hts]
      cases h : τ t <;> simp [polyMatrix, h]

/-- The polynomials whose signs determine the points of `A` in the convex hull of `k` points. -/
def hullPoly (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (Fin (d + 1) → Option (Fin k)) × Option (Fin (d + 1) × A) → MvPolynomial (Fin k × Fin d) ℝ
  | (τ, none) => (polyMatrix d k τ).det
  | (τ, some (s, a)) => ((polyMatrix d k τ).updateRow s (polyRow k a.1)).det

theorem card_hullPoly_index (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    Fintype.card ((Fin (d + 1) → Option (Fin k)) × Option (Fin (d + 1) × A)) =
      (k + 1) ^ (d + 1) * ((d + 1) * #A + 1) := by
  simp

/-- The number of subsets that `k`-vertex polytopes cut out of a finite set is at most the number of
sign patterns of the polynomials `hullPoly`. -/
theorem two_pow_card_le_ncard_signPatterns (hd : 1 ≤ d) (hk : 1 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : IsShattered (vertexPolytopes d k) A) :
    2 ^ #A ≤ (signPatterns (hullPoly k A)).ncard := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have : Infinite (EuclideanSpace ℝ (Fin d)) := Module.Free.infinite ℝ _
  -- each subset is cut out by the convex hull of a family of `k` points
  have h1 : ∀ B ∈ A.powerset, ∃ y : Fin k → EuclideanSpace ℝ (Fin d),
      ∀ a ∈ A, a ∈ convexHull ℝ (Set.range y) ↔ a ∈ B := by
    intro B hB
    obtain ⟨S, ⟨T, hT, rfl⟩, hS⟩ := isShattered_iff.1 hA B (mem_powerset.1 hB)
    rcases T.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset A
      refine ⟨fun _ => p, fun a ha => ?_⟩
      rw [← hS a ha, Set.range_const, convexHull_singleton, Set.mem_singleton_iff]
      simp only [coe_empty, convexHull_empty, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hp ha
    · have : Nonempty T := hne.to_subtype
      obtain ⟨g⟩ : Nonempty (T ↪ Fin k) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hT)
      refine ⟨fun i => (Function.invFun g i : T), fun a ha => ?_⟩
      rw [← hS a ha]
      have h2 : Set.range (fun i => ((Function.invFun g i : T) : EuclideanSpace ℝ (Fin d))) =
          T := by
        rw [show (fun i => ((Function.invFun g i : T) : EuclideanSpace ℝ (Fin d))) =
          Subtype.val ∘ Function.invFun g from rfl,
          Set.range_comp, (Function.invFun_surjective g.injective).range_eq, Set.image_univ]
        simp
      rw [h2]
  choose! y hy using h1
  let f : Finset (EuclideanSpace ℝ (Fin d)) →
      (Fin (d + 1) → Option (Fin k)) × Option (Fin (d + 1) × A) → SignType :=
    fun B i => SignType.sign (eval (fun p : Fin k × Fin d => y B p.1 p.2) (hullPoly k A i))
  have h2 : Set.InjOn f (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
    intro B hB B' hB' h
    have h3 : ∀ a ∈ A, a ∈ B ↔ a ∈ B' := by
      intro a ha
      rw [← hy B hB a ha, ← hy B' hB' a ha, mem_convexHull_range_iff_exists_det,
        mem_convexHull_range_iff_exists_det]
      refine exists_congr fun τ => ?_
      have h4 := congrFun h (τ, none)
      simp only [f, hullPoly, eval_det_polyMatrix] at h4
      refine and_congr ?_ (forall_congr' fun s => ?_)
      · rw [← sign_ne_zero, h4, sign_ne_zero]
      · have h5 := congrFun h (τ, some (s, ⟨a, ha⟩))
        simp only [f, hullPoly, eval_det_updateRow_polyMatrix] at h5
        rw [← sign_eq_zero_iff, h5, sign_eq_zero_iff, h4]
    ext a
    constructor
    · exact fun haB => (h3 a (mem_powerset.1 hB haB)).1 haB
    · exact fun haB => (h3 a (mem_powerset.1 hB' haB)).2 haB
  rw [← card_powerset, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f (fun B _ => ?_) h2 (Set.toFinite _)
  exact ⟨fun p => y B p.1 p.2, rfl⟩

/-! ### Collinear sets -/

/-- A collinear set that is shattered by a family of convex sets has at most two points. -/
theorem card_le_two_of_collinear {E : Type*} [AddCommGroup E] [Module ℝ E] {𝓕 : Set (Set E)}
    (h𝓕 : ∀ S ∈ 𝓕, Convex ℝ S) {A : Finset E} (hA : IsShattered 𝓕 A)
    (hc : Collinear ℝ (A : Set E)) : #A ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 h
  have key : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, y ≠ x → y ≠ z → ¬ Wbtw ℝ x y z := by
    intro x hx y hy z hz hyx hyz hw
    obtain ⟨S, hS, h1⟩ := isShattered_iff.1 hA {x, z} (by simp [insert_subset_iff, hx, hz])
    have h2 : y ∈ S := (h𝓕 S hS).segment_subset ((h1 x hx).2 (by simp)) ((h1 z hz).2 (by simp))
      (mem_segment_iff_wbtw.2 hw)
    simpa [hyx, hyz] using (h1 y hy).1 h2
  have h3 : Collinear ℝ ({a, b, c} : Set E) := hc.subset (by
    simp [Set.insert_subset_iff, ha, hb, hc'])
  rcases h3.wbtw_or_wbtw_or_wbtw with h4 | h4 | h4
  · exact key a ha b hb c hc' hab.symm hbc h4
  · exact key b hb c hc' a ha hbc.symm hac.symm h4
  · exact key c hc' a ha b hb hac hab h4

/-- For `k = 2` and for `d ≤ 1` at most two points are shattered. -/
theorem card_le_two_of_isShattered (h : k ≤ 2 ∨ d ≤ 1) {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : IsShattered (vertexPolytopes d k) A) : #A ≤ 2 := by
  classical
  refine card_le_two_of_collinear (𝓕 := vertexPolytopes d k) ?_ hA ?_
  · rintro _ ⟨T, -, rfl⟩
    exact convex_convexHull ℝ _
  rcases h with hk | hd
  · obtain ⟨S, ⟨T, hT, rfl⟩, hS⟩ := isShattered_iff.1 hA A subset_rfl
    have h1 : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin d))) := by
      rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simpa using collinear_empty ℝ (EuclideanSpace ℝ (Fin d))
      · obtain ⟨q, hq⟩ : ∃ q, T.erase p ⊆ {q} := by
          have h2 : #(T.erase p) ≤ 1 := by rw [card_erase_of_mem hp]; omega
          rcases (T.erase p).eq_empty_or_nonempty with h3 | ⟨q, hq⟩
          · exact ⟨p, by simp [h3]⟩
          · exact ⟨q, fun r hr => mem_singleton.2 (card_le_one.1 h2 r hr q hq)⟩
        refine (collinear_pair ℝ p q).subset fun r hr => ?_
        by_cases hrp : r = p
        · simp [hrp]
        · have := hq (mem_erase.2 ⟨hrp, hr⟩)
          simp [mem_singleton.1 this]
    have h2 : Collinear ℝ (SetLike.coe (affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))))) := by
      rwa [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan, ← collinear_iff_rank_le_one]
    exact h2.subset fun a ha => convexHull_subset_affineSpan _ ((hS a ha).2 ha)
  · rw [collinear_iff_finrank_le_one]
    exact (Submodule.finrank_le _).trans (by simpa using hd)

/-! ### The theorem -/

theorem mul_add_two_le_two_pow (hd : 2 ≤ d) : d * (d + 2) ≤ 2 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [pow_succ]
    nlinarith

/-- The numerical estimate. If `2 ^ t` is at most the bound for the number of sign patterns of the
`(k + 1) ^ (d + 1) * ((d + 1) * t + 1)` polynomials, then `t ≤ 8 d² k log₂ k`. -/
theorem lt_of_two_pow_le (hd : 2 ≤ d) (hk : 3 ≤ k) {t : ℕ}
    (h : (2 : ℝ) ^ t ≤ (32 * Real.exp 1 * d * ((k + 1 : ℕ) ^ (d + 1) * ((d + 1) * t + 1) : ℕ) /
      (k * d : ℕ)) ^ (k * d)) : (t : ℝ) ≤ 8 * d ^ 2 * k * Real.logb 2 k := by
  by_contra! hlt
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl1 := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  -- the logarithms of `k` and `k + 1`
  have hK : 3 / 2 * Real.log 2 ≤ Real.log k := by
    have h1 : Real.log (2 ^ 3) ≤ Real.log ((k : ℝ) ^ 2) :=
      Real.log_le_log (by norm_num) (by nlinarith)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK1 : Real.log (k + 1) ≤ 4 / 3 * Real.log k := by
    have h1 : Real.log (((k : ℝ) + 1) ^ 3) ≤ Real.log ((k : ℝ) ^ 4) := by
      refine Real.log_le_log (by positivity) ?_
      have h2 : (k : ℝ) ^ 4 = k ^ 3 * k := by ring
      nlinarith [pow_pos (by linarith : (0 : ℝ) < k) 3, pow_pos (by linarith : (0 : ℝ) < k) 2]
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  set K := Real.log k with hKdef
  have hKpos : 0 < K := by linarith
  have hkd : (0 : ℝ) < k * d := by positivity
  rw [Real.logb, ← hKdef] at hlt
  -- `u` is the number of points divided by `k d`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (t : ℝ) = k * d * u := ⟨t / (k * d), by field_simp⟩
  have hu1 : 8 * d * K < u * Real.log 2 := by
    rw [hu, mul_div_assoc'] at hlt
    rw [div_lt_iff₀ hl0] at hlt
    have h1 : (k * d : ℝ) * (8 * d * K) < k * d * (u * Real.log 2) := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hkd.le
  have hu0 : 0 < u := by
    by_contra! h0
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) (by linarith : (0 : ℝ) < d)) hKpos]
  have ht1 : (1 : ℝ) ≤ t := by
    have h1 : (0 : ℝ) < t := by rw [hu]; positivity
    exact_mod_cast h1
  -- the base of the power
  set Y := 32 * Real.exp 1 * d * ((k + 1 : ℕ) ^ (d + 1) * ((d + 1) * t + 1) : ℕ) / (k * d : ℕ)
    with hY
  have hY1 : Y ≤ 2 ^ 8 * Real.exp (u / 8) * ((k : ℝ) + 1) ^ (d + 1) * 2 ^ (d + 1) := by
    have h1 : Y = 32 * Real.exp 1 * (k + 1) ^ (d + 1) * ((d + 1) * t + 1) / k := by
      rw [hY]
      push_cast
      field_simp
    have h2 : ((d + 1) * t + 1 : ℝ) ≤ (d + 2) * t := by linarith
    have h3 : u ≤ 8 * Real.exp (u / 8 - 1) := by linarith [Real.add_one_le_exp (u / 8 - 1)]
    have h4 : (d * (d + 2) : ℝ) ≤ 2 ^ (d + 1) := by exact_mod_cast mul_add_two_le_two_pow hd
    have h5 : Real.exp (u / 8) = Real.exp 1 * Real.exp (u / 8 - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Y ≤ 32 * Real.exp 1 * (k + 1) ^ (d + 1) * ((d + 2) * t) / k := by rw [h1]; gcongr
      _ = 32 * Real.exp 1 * (k + 1) ^ (d + 1) * (d * (d + 2)) * u := by rw [hu]; field_simp
      _ ≤ 32 * Real.exp 1 * (k + 1) ^ (d + 1) * 2 ^ (d + 1) * (8 * Real.exp (u / 8 - 1)) := by
          gcongr
      _ = _ := by rw [h5]; ring
  have hY0 : 0 < Y := by
    rw [hY]
    have : 0 < k * d := by positivity
    positivity
  have h1 : t * Real.log 2 ≤ (k * d) * Real.log Y := by
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h2
    exact_mod_cast h2
  have h2 : Real.log Y ≤ 8 * Real.log 2 + u / 8 + (d + 1) * Real.log (k + 1) +
      (d + 1) * Real.log 2 := by
    refine (Real.log_le_log hY0 hY1).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    ring
  have h3 : u * Real.log 2 ≤ Real.log Y := by
    rw [hu, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 hkd
  have h4 : u / 8 ≤ 0.1804 * (u * Real.log 2) := by nlinarith
  have h5 : (d + 1) * Real.log (k + 1) ≤ (d + 1) * (4 / 3 * K) :=
    mul_le_mul_of_nonneg_left hK1 (by linarith)
  have h6 : 0 ≤ (5.2 * d - 1.4) * (K - 3 / 2 * Real.log 2) :=
    mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ (d - 2) * Real.log 2 := mul_nonneg (by linarith) hl0.le
  have h8 : 0 < d * K := by positivity
  nlinarith

/-- **The VC dimension of polytopes with at most `k` vertices.** Let `d ≥ 1` and `k ≥ 2`. Every
finite set of points of `ℝ^d` that is shattered by the polytopes with at most `k` vertices has at
most `8 d² k log₂ k` points (A. Kupavskii, *The VC-dimension of k-vertex d-polytopes*,
arXiv:2004.04841, the theorem on the upper bound; the paper states it without the condition
`k ≥ 2`, for which see `not_vcDimLE_zero_vertexPolytopes_one`). -/
theorem card_le_of_isShattered_vertexPolytopes (hd : 1 ≤ d) (hk : 2 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : IsShattered (vertexPolytopes d k) A) :
    (#A : ℝ) ≤ 8 * d ^ 2 * k * Real.logb 2 k := by
  by_cases h : k ≤ 2 ∨ d ≤ 1
  · have h1 : (#A : ℝ) ≤ 2 := by exact_mod_cast card_le_two_of_isShattered h hA
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : 1 ≤ Real.logb 2 k := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
      exact hk'
    have h3 : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd'
    nlinarith [mul_le_mul h3 hk' zero_le_two (by positivity)]
  · push Not at h
    refine lt_of_two_pow_le h.2 h.1 ?_
    have h1 := two_pow_card_le_ncard_signPatterns hd (by omega) hA
    have h2 := ncard_signPatterns_le (D := d) hd (hullPoly k A) (by
      rintro ⟨τ, _ | ⟨s, a⟩⟩
      · exact totalDegree_det_polyMatrix_le τ
      · exact totalDegree_det_updateRow_polyMatrix_le τ s a) (by
      rw [card_hullPoly_index]
      calc Fintype.card (Fin k × Fin d) = k * d := by simp
        _ ≤ (k + 1) * (k + 1) ^ d :=
            Nat.mul_le_mul (by omega) (Nat.lt_pow_self (by omega)).le
        _ = (k + 1) ^ (d + 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega))
    rw [card_hullPoly_index, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
    exact le_trans (by exact_mod_cast h1) h2

/-- **The VC dimension of polytopes with at most `k` vertices**, in terms of the predicate
`VCDimLE`: for `d ≥ 1` and `k ≥ 2` the dimension is at most `8 d² k log₂ k`. -/
theorem vcDimLE_vertexPolytopes (hd : 1 ≤ d) (hk : 2 ≤ k) :
    VCDimLE (vertexPolytopes d k) ⌊8 * d ^ 2 * k * Real.logb 2 k⌋₊ :=
  vcDimLE_iff.2 fun _ hA => Nat.le_floor (card_le_of_isShattered_vertexPolytopes hd hk hA)

/-- For `k = 1` and `d ≥ 1` the family of the polytopes with at most one vertex shatters a point, so
its dimension is not zero. The number `8 d² k log₂ k` is zero in this case. -/
theorem not_vcDimLE_zero_vertexPolytopes_one (hd : 1 ≤ d) : ¬ VCDimLE (vertexPolytopes d 1) 0 := by
  classical
  intro h
  have h1 : IsShattered (vertexPolytopes d 1) {(0 : EuclideanSpace ℝ (Fin d))} := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [isShattered_iff]
    intro B hB
    rcases subset_singleton_iff.1 hB with rfl | rfl
    · obtain ⟨p, hp⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
      exact ⟨_, ⟨{p}, by simp, rfl⟩, by simp [hp.symm]⟩
    · exact ⟨_, ⟨{0}, by simp, rfl⟩, by simp⟩
  have h2 := vcDimLE_iff.1 h _ h1
  simp at h2

end TopComb.VCDimension
