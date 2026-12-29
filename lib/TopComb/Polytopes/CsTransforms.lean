module

public import TopComb.Polytopes.CsNeighborly
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Transforms of centrally symmetric polytopes

Let `v i`, `i ∈ ι`, be `m = n + d` vectors that span `ℝᵈ`. The *cs-transform* of McMullen and
Shephard of the points `± v i` consists of the points `± w i` in `ℝⁿ`, where the `w i` are the rows
of a matrix whose columns form a basis of the space of the linear dependences of `v`. So the vectors
`(⟪w i, u⟫)`, `u ∈ ℝⁿ`, are the linear dependences (`IsCsTransform`).
`IsNeighborlyCsTransform w d k` says that `w` is the cs-transform of the points `± v i` for a
`k`-neighborly centrally symmetric polytope of dimension `d` with the `2 m` vertices `± v i`.

* `TopComb.Polytopes.isNeighborlyCsTransform_iff_not_isDominant`: **the lemma of Linial and Novik**.
  This is the case if and only if the family `w` has no dominant sets of `k` elements
  (`IsDominant`).
* `TopComb.Polytopes.isNeighborlyCsTransform_iff_image_subset_interior`: **the characterization by
  projections**. Let `L ⊆ ℝᵐ` be the space of the vectors `(⟪w i, u⟫)`. The condition holds if and
  only if the orthogonal projection to `L` maps the convex hull `signedHypersimplex` of the vectors
  with `k` entries `± 1` and `m - k` entries `0` into the interior, relative to `L`, of the
  projection of the cube `[-1/2, 1/2]ᵐ`.

## References

* J. Pfeifle, *An explicit construction for neighborly centrally symmetric polytopes*,
  arXiv:math/0606748.
* N. Linial, I. Novik, *How neighborly can a centrally symmetric polytope be?*, Discrete Comput.
  Geom. 36 (2006).
* P. McMullen, G. C. Shephard, *Diagrams for centrally symmetric polytopes*, Mathematika 15 (1968).
-/

@[expose] public section

noncomputable section

open Set Convex Module TopComb.VectorConfiguration
open scoped RealInnerProductSpace

namespace TopComb.Polytopes

variable {ι : Type*} [Fintype ι]

/-! ### Transforms -/

section Definitions

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- The family `w` is a **cs-transform** of the family of the points `± v i`: the families of the
values of the linear functionals on `w` are the linear dependences of `v`. For a spanning family `w`
in `ℝⁿ` this says that the coordinates of the `w i` form a matrix whose columns are a basis of the
space of the linear dependences (P. McMullen and G. C. Shephard). -/
def IsCsTransform (v : ι → E) (w : ι → W) : Prop := values ℝ w = dependences ℝ v

/-- The family `w` is a cs-transform of the points `± v i` for a `k`-neighborly centrally symmetric
polytope of dimension `d` with the vertices `± v i`; their number is `2 m` for `m` vectors. -/
def IsNeighborlyCsTransform (w : ι → W) (d k : ℕ) : Prop :=
  ∃ v : ι → Fin d → ℝ, IsCsTransform v w ∧ affineDim (csHull v) = d ∧
    ((csHull v).extremePoints ℝ).ncard = 2 * Fintype.card ι ∧ IsCsNeighborly (csHull v) k

/-- The dimension of the space of the values is the dimension of the span. -/
theorem finrank_values (w : ι → W) :
    finrank ℝ (values ℝ w) = finrank ℝ (Submodule.span ℝ (range w)) := by
  rw [← OrientedMatroid.rank_ofSubmodule, ← OrientedMatroid.ofVectors_eq_ofSubmodule,
    OrientedMatroid.rank_ofVectors]

/-- **Every spanning family of `n + d` vectors in a space of dimension `n` is a cs-transform** of a
spanning family in `ℝᵈ`. -/
theorem exists_isCsTransform {w : ι → W} {d : ℕ}
    (hw : Submodule.span ℝ (range w) = ⊤) (hd : Fintype.card ι = finrank ℝ W + d) :
    ∃ v : ι → Fin d → ℝ, IsCsTransform v w ∧ Submodule.span ℝ (range v) = ⊤ := by
  have h1 : finrank ℝ (Dual ℝ (dependences ℝ w)) = finrank ℝ (Fin d → ℝ) := by
    have h2 := finrank_dependences_add (K := ℝ) w
    rw [hw, finrank_top, hd] at h2
    rw [Subspace.dual_finrank_eq, finrank_fin_fun]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ h1
  refine ⟨e.toLinearMap ∘ dualConfiguration ℝ w, ?_, ?_⟩
  · rw [IsCsTransform, dependences_comp _ e.injective, dependences_dualConfiguration]
  · rw [range_comp, ← Submodule.map_span, span_dualConfiguration, Submodule.map_top,
      LinearEquiv.range]

/-- A cs-transform of a polytope of dimension `d` with `n + d` pairs of vertices spans `ℝⁿ`. -/
theorem IsCsTransform.span_eq_top [FiniteDimensional ℝ W] {v : ι → E} {w : ι → W} {d : ℕ}
    (h : IsCsTransform v w) (hv : affineDim (csHull v) = d)
    (hd : Fintype.card ι = finrank ℝ W + d) : Submodule.span ℝ (range w) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  have h1 := finrank_dependences_add (K := ℝ) v
  rw [← h, finrank_values, ← affineDim_csHull v, hv] at h1
  omega

/-- A spanning family `w` is a transform of a `k`-neighborly polytope if and only if its values have
no dominant sets of `k` coordinates. -/
theorem isNeighborlyCsTransform_iff_isSpread {w : ι → W} {d k : ℕ}
    (hw : Submodule.span ℝ (range w) = ⊤) (hd : Fintype.card ι = finrank ℝ W + d) (hk : 1 ≤ k)
    (hkι : k ≤ Fintype.card ι) : IsNeighborlyCsTransform w d k ↔ IsSpread (values ℝ w) k := by
  constructor
  · rintro ⟨v, hv, -, h⟩
    rw [hv]
    exact (isCsNeighborly_csHull_iff hk hkι).1 h
  · intro h
    obtain ⟨v, hv, hspan⟩ := exists_isCsTransform hw hd
    rw [hv] at h
    refine ⟨v, hv, ?_, (isCsNeighborly_csHull_iff hk hkι).2 h⟩
    rw [affineDim_csHull, hspan, finrank_top, finrank_fin_fun]

end Definitions

section Dominant

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A set `I` of indices is **dominant** for the family `w` if for some `u ≠ 0` the sum of the
numbers `|⟪w i, u⟫|` for `i ∈ I` is at least one half of the sum for all indices (N. Linial and
I. Novik). -/
def IsDominant (w : ι → W) (I : Finset ι) : Prop :=
  ∃ u : W, u ≠ 0 ∧ (1 / 2) * ∑ j, |⟪w j, u⟫| ≤ ∑ i ∈ I, |⟪w i, u⟫|

variable [FiniteDimensional ℝ W]

omit [Fintype ι] in
/-- The values of the linear functionals on `w` are the families of the inner products. -/
theorem mem_values_iff_inner {w : ι → W} {x : ι → ℝ} :
    x ∈ values ℝ w ↔ ∃ u : W, ∀ i, ⟪w i, u⟫ = x i := by
  rw [mem_values]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(InnerProductSpace.toDual ℝ W).symm f.toContinuousLinearMap, fun i => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hf i
  · rintro ⟨u, hu⟩
    exact ⟨(innerₛₗ ℝ u), fun i => by rw [← hu, real_inner_comm]; rfl⟩

omit [Fintype ι] [FiniteDimensional ℝ W] in
theorem eq_zero_of_inner_eq_zero {w : ι → W} (hw : Submodule.span ℝ (range w) = ⊤) {u : W}
    (hu : ∀ i, ⟪w i, u⟫ = 0) : u = 0 := by
  have h : ∀ y ∈ Submodule.span ℝ (range w), ⟪y, u⟫ = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hu i
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  exact inner_self_eq_zero.1 (h u (hw ▸ Submodule.mem_top))

theorem isSpread_values_iff {w : ι → W} (hw : Submodule.span ℝ (range w) = ⊤) {k : ℕ} :
    IsSpread (values ℝ w) k ↔ ∀ I : Finset ι, I.card = k → ¬ IsDominant w I := by
  constructor
  · rintro h I hI ⟨u, hu, hle⟩
    have := h (fun i => ⟪w i, u⟫) (mem_values_iff_inner.2 ⟨u, fun _ => rfl⟩)
      (fun h0 => hu (eq_zero_of_inner_eq_zero hw (congrFun h0))) I hI
    linarith
  · intro h x hx hx0 I hI
    obtain ⟨u, hu⟩ := mem_values_iff_inner.1 hx
    by_contra hcon
    refine h I hI ⟨u, ?_, ?_⟩
    · rintro rfl
      exact hx0 (funext fun i => by rw [← hu, inner_zero_right, Pi.zero_apply])
    · simp only [hu]
      linarith

/-- **The lemma of Linial and Novik** (Lemma 2 of arXiv:math/0606748, Lemma 3.1 of their paper). A
family of `m = n + d` points `w i` of `ℝⁿ` is a cs-transform of the vertex set of a `k`-neighborly
centrally symmetric polytope of dimension `d` with `2 m` vertices if and only if it has no dominant
subsets of size `k`. Here `1 ≤ k ≤ m`. -/
theorem isNeighborlyCsTransform_iff_not_isDominant {w : ι → W} {d k : ℕ}
    (hd : Fintype.card ι = finrank ℝ W + d) (hk : 1 ≤ k) (hkι : k ≤ Fintype.card ι) :
    IsNeighborlyCsTransform w d k ↔ ∀ I : Finset ι, I.card = k → ¬ IsDominant w I := by
  constructor
  · intro h
    have hw : Submodule.span ℝ (range w) = ⊤ := by
      obtain ⟨v, hv, hv', -⟩ := h
      exact hv.span_eq_top hv' hd
    exact (isSpread_values_iff hw).1 ((isNeighborlyCsTransform_iff_isSpread hw hd hk hkι).1 h)
  · intro h
    -- if the vectors do not span the space, then every set is dominant
    have hw : Submodule.span ℝ (range w) = ⊤ := by
      by_contra hne
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun h => hne ((Submodule.span ℝ (range w)).orthogonal_eq_bot_iff.1 h))
      obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hkι
      refine h I hI ⟨u, hu0, ?_⟩
      have h1 : ∀ i, ⟪w i, u⟫ = 0 := fun i => hu _ (Submodule.subset_span ⟨i, rfl⟩)
      simp [h1]
    exact (isNeighborlyCsTransform_iff_isSpread hw hd hk hkι).2 ((isSpread_values_iff hw).2 h)

end Dominant

/-! ### Projections -/

variable (ι) in
/-- The polytope `E(m, k)`: the convex hull of the vectors with entries `0` and `± 1` and with
exactly `k` entries that are not zero. The reflections in the coordinate hyperplanes generate it
from the hypersimplex. -/
def signedHypersimplex (k : ℕ) : Set (EuclideanSpace ℝ ι) :=
  convexHull ℝ {x | (∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) ∧
    (Finset.univ.filter fun i => x i ≠ 0).card = k}

variable (ι) in
/-- The cube `[-a, a]ᵐ`. -/
def symmetricCube (a : ℝ) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, |x i| ≤ a}

section Projection

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The space `L` of the vectors `(⟪w i, u⟫)` for `u ∈ ℝⁿ`: the image of the linear map whose matrix
has the rows `w i`. -/
def innerValues (w : ι → W) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  LinearMap.range ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => (innerₛₗ ℝ (w i) : W →ₗ[ℝ] ℝ))

omit [Fintype ι] in
theorem mem_innerValues {w : ι → W} {x : EuclideanSpace ℝ ι} :
    x ∈ innerValues w ↔ ∃ u : W, ∀ i, ⟪w i, u⟫ = x i := by
  rw [innerValues, LinearMap.mem_range]
  refine exists_congr fun u => ⟨?_, fun h => ?_⟩
  · rintro rfl i
    rfl
  · ext i
    exact h i

omit [Fintype ι] in
theorem convex_symmetricCube (a : ℝ) : Convex ℝ (symmetricCube ι a) := by
  intro x hx y hy s t hs ht hst i
  have h := abs_add_le (s * x i) (t * y i)
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at h
  calc |(s • x + t • y) i| ≤ s * |x i| + t * |y i| := h
    _ ≤ s * a + t * a := add_le_add (mul_le_mul_of_nonneg_left (hx i) hs)
        (mul_le_mul_of_nonneg_left (hy i) ht)
    _ = a := by rw [← add_mul, hst, one_mul]

theorem mem_interior_symmetricCube {a : ℝ} {x : EuclideanSpace ℝ ι} (h : ∀ i, |x i| < a) :
    x ∈ interior (symmetricCube ι a) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ ι | ∀ i, |x i| < a} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hsub : {x : EuclideanSpace ℝ ι | ∀ i, |x i| < a} ⊆ symmetricCube ι a :=
    fun y hy i => (hy i).le
  exact interior_maximal hsub hopen h

/-- **The condition on dominant sets in terms of projections.** -/
theorem isSpread_iff_image_subset_interior {U : Submodule ℝ (ι → ℝ)}
    {L : Submodule ℝ (EuclideanSpace ℝ ι)} (hL : ∀ x, x ∈ L ↔ (fun i => x i) ∈ U) {k : ℕ} :
    IsSpread U k ↔ L.orthogonalProjectionOnto '' signedHypersimplex ι k ⊆
      interior (L.orthogonalProjectionOnto '' symmetricCube ι (1 / 2)) := by
  classical
  have hinner : ∀ x y : EuclideanSpace ℝ ι, ⟪x, y⟫ = ∑ i, x i * y i := fun x y => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro h
    rw [signedHypersimplex, ← ContinuousLinearMap.coe_coe, LinearMap.image_convexHull]
    refine convexHull_min ?_ ((convex_symmetricCube _).linear_image _).interior
    rintro _ ⟨e, ⟨he, hek⟩, rfl⟩
    obtain ⟨g, hg, hge⟩ := isSpread_iff_exists_dotProduct_eq.1 h (fun i => e i) he hek
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 g
    have hz : L.orthogonalProjectionOnto e = L.orthogonalProjectionOnto z := by
      rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.mem_orthogonal]
      intro x hx
      rw [inner_sub_right, real_inner_comm, real_inner_comm z, sub_eq_zero, hinner, hinner]
      exact (hge _ ((hL x).1 hx)).symm
    change L.orthogonalProjectionOnto e ∈ _
    rw [hz]
    have hopen : IsOpenMap L.orthogonalProjectionOnto :=
      L.orthogonalProjectionOnto.toLinearMap.isOpenMap_of_finiteDimensional
        fun x => ⟨x, L.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
    refine hopen.image_interior_subset _ ⟨z, mem_interior_symmetricCube hg, rfl⟩
  · intro h x hx hx0 I hI
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hy : y ∈ L := (hL y).2 hx
    let e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i =>
      if i ∈ I then (if 0 ≤ x i then 1 else -1) else 0
    have hei : ∀ i, e i = if i ∈ I then (if 0 ≤ x i then 1 else -1) else 0 := fun _ => rfl
    have he : e ∈ signedHypersimplex ι k := by
      refine subset_convexHull ℝ _ ⟨fun i => ?_, ?_⟩
      · rw [hei]
        split_ifs <;> simp
      · rw [← hI]
        congr 1
        ext i
        rw [Finset.mem_filter, hei]
        split_ifs <;> simp_all
    have hey : ⟪e, y⟫ = ∑ i ∈ I, |x i| := by
      rw [hinner, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by
        rw [hei, ite_eq_right hi, zero_mul]]
      refine Finset.sum_congr rfl fun i hi => ?_
      change e i * x i = _
      rw [hei, ite_eq_left hi]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h0)]
    -- the projection of the cube contains a point beyond the projection of `e` in direction `y`
    have hmem := h (mem_image_of_mem _ he)
    have hcont : Continuous fun t : ℝ => L.orthogonalProjectionOnto e + t • (⟨y, hy⟩ : L) := by
      fun_prop
    have hmem' : L.orthogonalProjectionOnto e + (0 : ℝ) • (⟨y, hy⟩ : L) ∈
        interior (L.orthogonalProjectionOnto '' symmetricCube ι (1 / 2)) := by
      rwa [zero_smul, add_zero]
    have hev := (hcont.tendsto 0).eventually (isOpen_interior.mem_nhds hmem')
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    obtain ⟨z, hz, hzt⟩ := interior_subset ht
    have h1 : ⟪z, y⟫ = ⟪e, y⟫ + t * ⟪y, y⟫ := by
      have h2 : ∀ a : EuclideanSpace ℝ ι, ⟪a, y⟫ = ⟪L.orthogonalProjectionOnto a, (⟨y, hy⟩ : L)⟫ :=
        fun a => (L.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨y, hy⟩ a).symm
      rw [h2 z, hzt, inner_add_left, ← h2 e, real_inner_smul_left]
      rfl
    have h3 : ⟪z, y⟫ ≤ (∑ i, |x i|) / 2 := by
      rw [hinner, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      calc |z i| * |y i| ≤ 1 / 2 * |y i| := mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
        _ = |x i| / 2 := by change 1 / 2 * |x i| = _; ring
    have h4 : 0 < ⟪y, y⟫ := real_inner_self_pos.2 fun h0 => hx0 (funext fun i =>
      congrArg (fun a : EuclideanSpace ℝ ι => a i) h0)
    have h5 := mul_pos (mem_Ioi.1 ht0) h4
    linarith

/-- **The characterization by projections.** Let `w i` be `m = n + d` points that span `ℝⁿ`, let `L`
be the `n`-dimensional subspace of `ℝᵐ` that is the image of the linear map whose matrix has the
rows `w i`, and let `1 ≤ k ≤ m`. The set of the points `± w i` is a cs-transform of a `k`-neighborly
centrally symmetric polytope of dimension `d` with `2 m` vertices if and only if the orthogonal
projection to `L` maps `E(m, k)` into the interior, relative to `L`, of the projection of the cube
`[-1/2, 1/2]ᵐ`. This is Proposition 3 of arXiv:math/0606748, there with the projection of the cube
in place of its interior. -/
theorem isNeighborlyCsTransform_iff_image_subset_interior [FiniteDimensional ℝ W] {w : ι → W}
    {d k : ℕ} (hw : Submodule.span ℝ (range w) = ⊤) (hd : Fintype.card ι = finrank ℝ W + d)
    (hk : 1 ≤ k) (hkι : k ≤ Fintype.card ι) :
    IsNeighborlyCsTransform w d k ↔
      (innerValues w).orthogonalProjectionOnto '' signedHypersimplex ι k ⊆
        interior ((innerValues w).orthogonalProjectionOnto '' symmetricCube ι (1 / 2)) := by
  rw [isNeighborlyCsTransform_iff_isSpread hw hd hk hkι]
  exact isSpread_iff_image_subset_interior fun x => by
    rw [mem_innerValues, mem_values_iff_inner]

end Projection

end TopComb.Polytopes
