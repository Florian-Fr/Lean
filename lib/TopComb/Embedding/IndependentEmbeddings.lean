module

public import PaperLib.Topology.Dimension.NobelingPontryagin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Embeddings with affinely independent points

A subset `A` of a real vector space is *`k`-independent* if any at most `k + 2` points of `A` are
affinely independent. If `A` has more than `k + 1` points, this says that no `k + 2` different
points of `A` lie in an affine subspace of dimension `k`. Such sets were
studied by K. Borsuk, *On the k-independent subsets of the Euclidean space and of the Hilbert
space*, Bull. Acad. Polon. Sci. Cl. III 5 (1957), 351-356.

* `TopComb.IsIndependentSet`: `k`-independent sets.
* `TopComb.IsIndependentSet.exists_isClosedEmbedding_sdiff`: Borsuk's theorem. If `A ⊆ ℝ^n` is
  compact and `k`-independent and an open set `U` contains `k` different points of `A`, then
  `A \ U` embeds into `ℝ^(n-k)`.
* `TopComb.exists_independent_embedding_norm_sub_lt`: let `X` be a compact metrizable space of
  covering dimension at most `n`. Every continuous map `X → ℝ^((k+2)n+k+1)` can be approximated by
  embeddings with `k`-independent image. The case `k = 0` is the embedding theorem of K. Menger,
  G. Nöbeling and L. S. Pontryagin in `ℝ^(2n+1)`.
* `TopComb.exists_isEmbedding_linearIndependent`: every separable metrizable space `X` has an
  embedding into the Hilbert space `ℓ²` for which the images of all points of `X` are linearly
  independent. In particular the image is `k`-independent for every `k`.

**Proofs.** In Borsuk's theorem let `W` be the direction of the affine hull of the `k` points. The
projection along `W` from one of the points, followed by normalization, is an injective map of
`A \ U` to a sphere of dimension `n - k`, and no two images are antipodal. So the image misses a
point of the sphere. For the second theorem, the maps for which any `l` points with pairwise
distances at least `δ` have affinely independent images form an open set for each `l ≤ k + 2`. It is
dense: a partition of unity for a cover of small mesh and order `n + 1` and points `p i` in general
position close to values of the given map give a map `x ↦ ∑ φ i x • p i`. For `l` points at
distances at least `δ`, the sets of indices with nonzero coefficients are disjoint, and together
they have at most `l (n + 1) ≤ N + 1` elements, where `N = (k + 2) n + k + 1`. The Baire category
theorem finishes the proof. For the last theorem, `X` lies in the Hilbert cube, and the coordinates
in `ℓ²` are the monomials in the coordinates of the cube, multiplied by a sequence of positive
numbers that tends to zero. A linear relation between the images of finitely many points is a
relation between the values of all polynomials at these points, and some polynomial vanishes at all
but one of them.
-/

@[expose] public section

noncomputable section

open Set Topology Metric BoundedContinuousFunction TopologicalSpace
open scoped ENNReal

namespace TopComb

/-- A subset of a real vector space is **`k`-independent** if any at most `k + 2` points of it are
affinely independent. -/
def IsIndependentSet {E : Type*} [AddCommGroup E] [Module ℝ E] (k : ℕ) (A : Set E) : Prop :=
  ∀ s : Finset E, (s : Set E) ⊆ A → s.card ≤ k + 2 → AffineIndependent ℝ ((↑) : s → E)

theorem IsIndependentSet.mono {E : Type*} [AddCommGroup E] [Module ℝ E] {k l : ℕ} {A B : Set E}
    (hA : IsIndependentSet k A) (hlk : l ≤ k) (hBA : B ⊆ A) : IsIndependentSet l B :=
  fun s hs hc => hA s (hs.trans hBA) (hc.trans (by omega))

/-- If a map sends any at most `k + 2` different points to affinely independent points, its image
is `k`-independent. -/
theorem isIndependentSet_range {E X : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ} {f : X → E}
    (h : ∀ l ≤ k + 1, ∀ x : Fin (l + 1) → X, Function.Injective x → AffineIndependent ℝ (f ∘ x)) :
    IsIndependentSet k (range f) := by
  intro s hs hc
  obtain hs0 | ⟨l, hl⟩ : s.card = 0 ∨ ∃ l, s.card = l + 1 := by
    cases h : s.card with
    | zero => exact .inl rfl
    | succ l => exact .inr ⟨l, rfl⟩
  · have : IsEmpty s := by rw [Finset.card_eq_zero.mp hs0]; infer_instance
    exact affineIndependent_of_subsingleton ℝ _
  · let e : s ≃ Fin (l + 1) := s.equivFinOfCardEq hl
    choose g hg using fun y : s => hs y.2
    have hgi : Function.Injective g := fun y z hyz =>
      Subtype.ext ((hg y).symm.trans ((congrArg f hyz).trans (hg z)))
    have h1 := h l (by omega) (g ∘ e.symm) (hgi.comp e.symm.injective)
    have h2 := h1.comp_embedding e.toEmbedding
    convert h2 using 1
    funext y
    simp [hg]

/-- At most `k + 2` different points of a `k`-independent set form an affinely independent
family. -/
theorem IsIndependentSet.affineIndependent {E : Type*} [AddCommGroup E] [Module ℝ E] {k l : ℕ}
    {A : Set E} (hA : IsIndependentSet k A) {p : Fin l → E} (hp : Function.Injective p)
    (hpA : ∀ i, p i ∈ A) (hl : l ≤ k + 2) : AffineIndependent ℝ p := by
  classical
  have h := hA (Finset.univ.image p) (by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hpA i) (by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    exact hl)
  let e : Fin l ↪ (Finset.univ.image p : Finset E) :=
    ⟨fun i => ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩,
      fun i j h => hp (congrArg Subtype.val h)⟩
  exact h.comp_embedding e

/-- In a `k`-independent set, a point does not lie in the affine hull of at most `k + 1` other
points. -/
theorem IsIndependentSet.notMem_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    {A : Set E} (hA : IsIndependentSet k A) {x : E} (hx : x ∈ A) {T : Finset E}
    (hT : (T : Set E) ⊆ A) (hc : T.card ≤ k + 1) (hxT : x ∉ T) :
    x ∉ affineSpan ℝ (T : Set E) := by
  classical
  have h := hA (insert x T) (by rw [Finset.coe_insert]; exact insert_subset hx hT)
    ((Finset.card_insert_le x T).trans (by omega))
  have h1 := h.notMem_affineSpan_sdiff ⟨x, Finset.mem_insert_self x T⟩ univ
  convert h1 using 3
  ext y
  constructor
  · intro hy
    have hyx : y ≠ x := fun h => hxT (h ▸ hy)
    exact ⟨⟨y, Finset.mem_insert_of_mem hy⟩, ⟨mem_univ _, fun h => hyx
      (congrArg Subtype.val (mem_singleton_iff.mp h))⟩, rfl⟩
  · rintro ⟨⟨z, hz⟩, ⟨-, hne⟩, rfl⟩
    exact (Finset.mem_insert.mp hz).resolve_left fun h => hne (Subtype.ext h)

/-- Let `T` be a set of at most `k` points of a `k`-independent set `A` and let `a ∈ T`. The
projection along the direction of the affine hull of `T` from `a` does not identify different points
`x`, `y` of `A` with `x ∉ T` up to a factor. -/
theorem IsIndependentSet.sub_smul_notMem_vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {A : Set E} (hA : IsIndependentSet k A) {T : Finset E} (hT : (T : Set E) ⊆ A)
    (hc : T.card ≤ k) {a x y : E} (ha : a ∈ T) (hx : x ∈ A) (hy : y ∈ A) (hxT : x ∉ T)
    (hxy : x ≠ y) (c : ℝ) : x - a - c • (y - a) ∉ vectorSpan ℝ (T : Set E) := by
  classical
  intro hw
  refine hA.notMem_affineSpan (T := insert y T) hx ?_ ?_ ?_ ?_
  · rw [Finset.coe_insert]
    exact insert_subset hy hT
  · exact (Finset.card_insert_le _ _).trans (by omega)
  · rw [Finset.mem_insert, not_or]
    exact ⟨hxy, hxT⟩
  · have hsub : (T : Set E) ⊆ (insert y T : Finset E) :=
      Finset.coe_subset.mpr (Finset.subset_insert _ _)
    have h1 : x - a - c • (y - a) ∈ (affineSpan ℝ ((insert y T : Finset E) : Set E)).direction := by
      rw [direction_affineSpan]
      exact vectorSpan_mono ℝ hsub hw
    have haS := subset_affineSpan ℝ _ (hsub (Finset.mem_coe.mpr ha))
    have hyS := subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self y T))
    have h2 := AffineSubspace.vadd_mem_of_mem_direction (Submodule.add_mem _ h1
      (Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction hyS haS))) haS
    simpa using h2

/-- **Borsuk's embedding theorem for independent sets** (K. Borsuk, *On the k-independent subsets of
the Euclidean space and of the Hilbert space*, Bull. Acad. Polon. Sci. Cl. III 5 (1957), 351-356).
Let `A` be a compact `k`-independent subset of `ℝ^n` and let `U` be an open set that contains `k`
different points of `A`. Then `A \ U` is homeomorphic to a subset of `ℝ^(n-k)`. -/
theorem IsIndependentSet.exists_isClosedEmbedding_sdiff {n k : ℕ}
    {A U : Set (EuclideanSpace ℝ (Fin n))} (hA : IsIndependentSet k A) (hAc : IsCompact A)
    (hU : IsOpen U) {p : Fin k → EuclideanSpace ℝ (Fin n)} (hp : Function.Injective p)
    (hpA : ∀ i, p i ∈ A ∩ U) :
    ∃ f : ↥(A \ U) → EuclideanSpace ℝ (Fin (n - k)), IsClosedEmbedding f := by
  classical
  have hcomp : CompactSpace ↥(A \ U) := isCompact_iff_compactSpace.mp (hAc.diff hU)
  obtain hE | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty ↥(A \ U)
  · exact ⟨fun _ => 0, continuous_const.isClosedEmbedding fun x => hE.elim x⟩
  cases k with
  | zero =>
    rw [Nat.sub_zero]
    exact ⟨Subtype.val, continuous_subtype_val.isClosedEmbedding Subtype.val_injective⟩
  | succ m =>
  let T : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image p
  have hTr : (T : Set (EuclideanSpace ℝ (Fin n))) = range p := by simp [T]
  have hpT : ∀ i, p i ∈ T := fun i => Finset.mem_image_of_mem p (Finset.mem_univ i)
  have hTA : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ A := by
    rw [hTr]
    rintro _ ⟨i, rfl⟩
    exact (hpA i).1
  have hTc : T.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hTU : ∀ x : ↥(A \ U), (x : EuclideanSpace ℝ (Fin n)) ∉ T := fun x hx => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    exact x.2.2 (hi ▸ (hpA i).2)
  let W := vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin n)))
  -- the projection from the points `p i` does not identify points up to a factor
  have h1 : ∀ (x y : ↥(A \ U)) (c : ℝ), x ≠ y →
      (x : EuclideanSpace ℝ (Fin n)) - p 0 - c • ((y : EuclideanSpace ℝ (Fin n)) - p 0) ∉ W :=
    fun x y c hxy => hA.sub_smul_notMem_vectorSpan hTA hTc.le (hpT 0) x.2.1 y.2.1 (hTU x)
      (fun h => hxy (Subtype.ext h)) c
  have h0 : ∀ x : ↥(A \ U), (x : EuclideanSpace ℝ (Fin n)) - p 0 ∉ W := fun x hx => by
    refine hA.sub_smul_notMem_vectorSpan hTA hTc.le (hpT 0) x.2.1 (hpA 0).1 (hTU x)
      (fun h => hTU x (h ▸ hpT 0)) 0 ?_
    rwa [zero_smul, sub_zero]
  have hfin : Module.finrank ℝ W = m := by
    have hAI : AffineIndependent ℝ p :=
      hA.affineIndependent hp (fun i => (hpA i).1) (by omega)
    change Module.finrank ℝ (vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin n)))) = m
    rw [hTr]
    exact hAI.finrank_vectorSpan (Fintype.card_fin _)
  let g : ↥(A \ U) → Wᗮ := fun x =>
    Wᗮ.orthogonalProjectionOnto ((x : EuclideanSpace ℝ (Fin n)) - p 0)
  have hgc : Continuous g :=
    Wᗮ.orthogonalProjectionOnto.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hker : ∀ v, Wᗮ.orthogonalProjectionOnto v = 0 → v ∈ W := fun v hv => by
    have := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
    rwa [Submodule.orthogonal_orthogonal] at this
  have hg0 : ∀ x, g x ≠ 0 := fun x hx => h0 x (hker _ hx)
  have hg1 : ∀ x y c, g x = c • g y → x = y := fun x y c h => by
    by_contra hxy
    refine h1 x y c hxy (hker _ ?_)
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr h
  have hdim : Module.finrank ℝ Wᗮ = (n - (m + 1)) + 1 := by
    have h2 := W.finrank_add_finrank_orthogonal
    rw [hfin, finrank_euclideanSpace_fin] at h2
    have h3 : Module.finrank ℝ Wᗮ ≠ 0 := fun h => by
      have := Module.finrank_zero_iff.mp h
      exact hg0 x₀ (Subsingleton.elim _ _)
    omega
  have : Fact (Module.finrank ℝ Wᗮ = (n - (m + 1)) + 1) := ⟨hdim⟩
  let q : ↥(A \ U) → Metric.sphere (0 : Wᗮ) 1 := fun x => ⟨‖g x‖⁻¹ • g x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg0 x))]⟩
  have hqc : Continuous q := Continuous.subtype_mk
    ((hgc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hg0 x)).smul hgc) _
  have hq : ∀ x y (c : ℝ), (q x : Wᗮ) = c • (q y : Wᗮ) → x = y := fun x y c h => by
    refine hg1 x y (‖g x‖ * c * ‖g y‖⁻¹) ?_
    have h2 := congrArg (fun v => ‖g x‖ • v) h
    simp only [q, smul_smul] at h2
    rwa [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hg0 x)), one_smul, ← mul_assoc] at h2
  -- the image does not contain the antipode of the image of `x₀`
  have hmiss : ∀ x, q x ∈ (stereographic' (n - (m + 1)) (-q x₀)).source := fun x => by
    rw [stereographic'_source]
    intro h
    have h2 : (q x : Wᗮ) = (-1 : ℝ) • (q x₀ : Wᗮ) := by
      rw [mem_singleton_iff.mp h, neg_one_smul]
      rfl
    have h3 := hq x x₀ (-1) h2
    rw [h3, neg_one_smul] at h2
    have h4 : (q x₀ : Wᗮ) = 0 := by
      have h6 : (2 : ℝ) • (q x₀ : Wᗮ) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h2]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h6).resolve_left two_ne_zero
    have h5 := mem_sphere_zero_iff_norm.mp (q x₀).2
    rw [h4, norm_zero] at h5
    exact zero_ne_one h5
  refine ⟨fun x => stereographic' (n - (m + 1)) (-q x₀) (q x), Continuous.isClosedEmbedding ?_ ?_⟩
  · exact (stereographic' (n - (m + 1)) (-q x₀)).continuousOn.comp_continuous hqc hmiss
  · intro x y hxy
    have h2 := (stereographic' (n - (m + 1)) (-q x₀)).injOn (hmiss x) (hmiss y) hxy
    exact hq x y 1 (by rw [h2, one_smul])

/-! ### Compact spaces of finite dimension -/

/-- Affine independence is an open condition. -/
theorem isOpen_setOf_affineIndependent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : IsOpen {x : Fin (k + 1) → E | AffineIndependent ℝ x} := by
  have h : Continuous fun (x : Fin (k + 1) → E) (i : {i : Fin (k + 1) // i ≠ 0}) =>
      x i - x 0 := by fun_prop
  have h1 := (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E)
    (ι := {i : Fin (k + 1) // i ≠ 0})).preimage h
  convert h1 using 1
  ext x
  exact affineIndependent_iff_linearIndependent_vsub ℝ x 0

/-- **Convex combinations with disjoint supports.** Let `p` be in general position in `ℝ^N` and let
`w j` be weights with sum `1` that vanish off pairwise disjoint finite sets `s j`. If these sets
have at most `N + 1` elements together, the points `∑ i, w j i • p i` are affinely independent. -/
theorem affineIndependent_sum_smul {N : ℕ} {ι J : Type*} [Fintype ι] [Fintype J]
    {p : ι → EuclideanSpace ℝ (Fin N)} (hp : EuclideanSpace.InGeneralPosition p)
    {w : J → ι → ℝ} {s : J → Finset ι} (hw : ∀ j, ∑ i, w j i = 1)
    (hs : ∀ j i, w j i ≠ 0 → i ∈ s j) (hd : Pairwise (Function.onFun Disjoint s))
    (hc : ∑ j, (s j).card ≤ N + 1) : AffineIndependent ℝ fun j => ∑ i, w j i • p i := by
  classical
  refine (affineIndependent_iff_of_fintype ℝ _).mpr fun c hc0 hc1 j₀ => ?_
  rw [Finset.univ.weightedVSub_eq_linear_combination hc0] at hc1
  let S : Finset ι := Finset.univ.biUnion s
  let a : ι → ℝ := fun i => ∑ j, c j * w j i
  have ha0 : ∀ i, i ∉ S → a i = 0 := fun i hi => Finset.sum_eq_zero fun j _ => by
    have : w j i = 0 := by_contra fun h =>
      hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs j i h⟩)
    rw [this, mul_zero]
  have hsum : ∑ i ∈ S, a i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ha0 i hi, Finset.sum_comm]
    simpa only [← Finset.mul_sum, hw, mul_one] using hc0
  have hsum' : ∑ i ∈ S, a i • p i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [ha0 i hi, zero_smul]]
    simp only [a, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simpa only [← Finset.smul_sum] using hc1
  have hAI := hp.affineIndependent (s := S) (Finset.card_biUnion_le.trans hc)
  have hzero : ∀ i ∈ S, a i = 0 := by
    have h := affineIndependent_iff.mp hAI Finset.univ (fun i : S => a i)
      ((Finset.sum_coe_sort S a).trans hsum)
      ((Finset.sum_coe_sort S (f := fun i => a i • p i)).trans hsum')
    exact fun i hi => h ⟨i, hi⟩ (Finset.mem_univ _)
  -- only the summand of `j₀` contributes on `s j₀`
  have hj : ∀ i, c j₀ * w j₀ i = 0 := fun i => by
    by_cases hi : i ∈ s j₀
    · rw [← hzero i (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, hi⟩)]
      refine (Fintype.sum_eq_single (f := fun j => c j * w j i) j₀ fun j hne => ?_).symm
      have : w j i = 0 := by_contra fun h => Finset.disjoint_left.mp (hd hne) (hs j i h) hi
      rw [this, mul_zero]
    · rw [by_contra fun h => hi (hs j₀ i h), mul_zero]
  calc c j₀ = c j₀ * ∑ i, w j₀ i := by rw [hw, mul_one]
    _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => hj i

section Baire

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The maps for which any `k + 1` points with pairwise distances at least `δ` have affinely
independent images. -/
def separatedIndependent (X : Type*) [MetricSpace X] (N k : ℕ) (δ : ℝ) :
    Set (X →ᵇ EuclideanSpace ℝ (Fin N)) :=
  {f | ∀ x : Fin (k + 1) → X, (∀ i j, i ≠ j → δ ≤ dist (x i) (x j)) → AffineIndependent ℝ (f ∘ x)}

theorem isOpen_separatedIndependent (N k : ℕ) (δ : ℝ) :
    IsOpen (separatedIndependent X N k δ) := by
  let B : Set ((X →ᵇ EuclideanSpace ℝ (Fin N)) × (Fin (k + 1) → X)) :=
    {q | (∀ i j, i ≠ j → δ ≤ dist (q.2 i) (q.2 j)) ∧ ¬ AffineIndependent ℝ (q.1 ∘ q.2)}
  have hB : IsClosed B := by
    refine IsClosed.and ?_ ?_
    · have h : ∀ i j : Fin (k + 1), IsClosed {q : (X →ᵇ EuclideanSpace ℝ (Fin N)) ×
          (Fin (k + 1) → X) | i ≠ j → δ ≤ dist (q.2 i) (q.2 j)} := fun i j => by
        by_cases hij : i = j
        · simp [hij]
        · simp only [ne_eq, hij, not_false_eq_true, forall_const]
          exact isClosed_le continuous_const (by fun_prop)
      simpa only [ofPred_forall] using isClosed_iInter fun i => isClosed_iInter fun j => h i j
    · have hc : Continuous fun q : (X →ᵇ EuclideanSpace ℝ (Fin N)) × (Fin (k + 1) → X) =>
          q.1 ∘ q.2 := continuous_pi fun i =>
        ContinuousEval.continuous_eval.comp
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
      exact ((isOpen_setOf_affineIndependent k).preimage hc).isClosed_compl
  have h := (isClosedMap_fst_of_compactSpace (X := X →ᵇ EuclideanSpace ℝ (Fin N))
    (Y := Fin (k + 1) → X) B hB).isOpen_compl
  convert h using 1
  ext f
  constructor
  · rintro hf ⟨⟨g, x⟩, ⟨h1, h2⟩, rfl⟩
    exact h2 (hf x h1)
  · intro hf x hx
    by_contra h2
    exact hf ⟨(f, x), ⟨hx, h2⟩, rfl⟩

/-- On a compact metric space of covering dimension at most `n`, the maps of
`TopComb.separatedIndependent` are dense if the target has dimension at least `(k + 1) n + k`. -/
theorem dense_separatedIndependent {n k N : ℕ} (hdim : HasCoveringDimLE X n)
    (hN : (k + 1) * n + k ≤ N) {δ : ℝ} (hδ : 0 < δ) : Dense (separatedIndependent X N k δ) := by
  classical
  rw [Metric.dense_iff]
  intro f ε hε
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨f, Metric.mem_ball_self hε, fun x => hX.elim (x 0)⟩
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by positivity)
  obtain ⟨r, U, hUo, hUc, hUm, hUd⟩ :=
    hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mp hdim (min δ δ₁) (lt_min hδ hδ₁)
  let p₀ : Fin r → EuclideanSpace ℝ (Fin N) :=
    fun i => if h : (U i).Nonempty then f h.some else f hX.some
  obtain ⟨p, hp, hpd⟩ :=
    EuclideanSpace.exists_inGeneralPosition_dist_lt p₀ (by positivity : 0 < ε / 3)
  have hbound : ∀ i, ∀ y ∈ U i, ‖p i - f y‖ ≤ 2 * ε / 3 := fun i y hy => by
    have hne : (U i).Nonempty := ⟨y, hy⟩
    have h1 : p₀ i = f hne.some := dite_eq_left hne
    have h2 : dist (f hne.some) (f y) < ε / 3 :=
      huc ((hUd i hne.some hne.some_mem y hy).trans_le (min_le_right _ _))
    have h3 := dist_triangle (p i) (p₀ i) (f y)
    rw [← dist_eq_norm]
    have h4 := hpd i
    rw [h1] at h3 h4
    linarith
  let g : X →ᵇ EuclideanSpace ℝ (Fin N) := BoundedContinuousFunction.mkOfCompact
    ⟨openCoverNerveMap U p, continuous_openCoverNerveMap hUo hUc p⟩
  have hg : dist g f < ε :=
    ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ 2 * ε / 3)).mpr fun x => by
      rw [dist_eq_norm]
      exact norm_openCoverNerveMap_sub_le hUo hUc hbound x).trans_lt (by linarith)
  refine ⟨g, Metric.mem_ball.mpr hg, fun x hx => ?_⟩
  refine affineIndependent_sum_smul hp (w := fun j i => openCoverPartition U i (x j))
    (s := fun j => Finset.univ.filter fun i => x j ∈ U i)
    (fun j => sum_openCoverPartition hUo hUc (x j)) (fun j i h => ?_) (fun j j' hne => ?_) ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, by_contra fun hi => h ?_⟩
    exact (openCoverPartition_eq_zero_iff hUo hUc).mpr hi
  · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    have := hUd i _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hi').2
    exact ((hx j j' hne).trans_lt this).not_ge (min_le_left _ _)
  · have h : ∀ j, (Finset.univ.filter fun i => x j ∈ U i).card ≤ n + 1 := fun j => by
      rw [← Set.ncard_coe_finset]
      simpa using hUm (x j)
    refine (Finset.sum_le_sum fun j _ => h j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    linarith

end Baire

/-- **Embeddings with `k`-independent image** (compare K. Borsuk, *On the k-independent subsets of
the Euclidean space and of the Hilbert space*, Bull. Acad. Polon. Sci. Cl. III 5 (1957), 351-356).
Let `X` be a compact metrizable space of covering dimension at most `n` and let
`N ≥ (k + 2) n + k + 1`. For every continuous map `f₀ : X → ℝ^N` and `ε > 0` there is an embedding
`f` with `‖f x - f₀ x‖ < ε` for all `x` such that any at most `k + 2` points of its image are
affinely independent. -/
theorem exists_independent_embedding_norm_sub_lt {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [CompactSpace X] {n k N : ℕ} (hdim : HasCoveringDimLE X n)
    (hN : (k + 2) * n + (k + 1) ≤ N) {f₀ : X → EuclideanSpace ℝ (Fin N)} (hf₀ : Continuous f₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ f : X → EuclideanSpace ℝ (Fin N), IsClosedEmbedding f ∧
      (∀ x, ‖f x - f₀ x‖ < ε) ∧ IsIndependentSet k (range f) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hNl : ∀ l : Fin (k + 2), ((l : ℕ) + 1) * n + l ≤ N := fun l => by
    have h1 : ((l : ℕ) + 1) * n ≤ (k + 2) * n := Nat.mul_le_mul_right n l.2
    omega
  have hd : Dense (⋂ q : Fin (k + 2) × ℕ, separatedIndependent X N q.1 (((q.2 : ℝ) + 1)⁻¹)) :=
    dense_iInter_of_isOpen (fun q => isOpen_separatedIndependent _ _ _)
      fun q => dense_separatedIndependent hdim (hNl q.1) (by positivity)
  obtain ⟨F, hFb, hF⟩ := hd.inter_open_nonempty
    (Metric.ball (BoundedContinuousFunction.mkOfCompact ⟨f₀, hf₀⟩) ε) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hε)
  have hind : ∀ l ≤ k + 1, ∀ x : Fin (l + 1) → X, Function.Injective x →
      AffineIndependent ℝ (F ∘ x) := by
    intro l hl x hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i j, i ≠ j → ((m : ℝ) + 1)⁻¹ ≤ dist (x i) (x j) := by
      have h : ∀ q : Fin (l + 1) × Fin (l + 1), ∃ m : ℕ, ∀ m' ≥ m, q.1 ≠ q.2 →
          ((m' : ℝ) + 1)⁻¹ ≤ dist (x q.1) (x q.2) := fun q => by
        by_cases hq : q.1 = q.2
        · exact ⟨0, fun _ _ h => absurd hq h⟩
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr (hx.ne hq))
          refine ⟨m, fun m' hm' _ => le_trans ?_ hm.le⟩
          rw [← one_div]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm')
      choose m hm using h
      exact ⟨Finset.univ.sup m, fun i j hij =>
        hm (i, j) _ (Finset.le_sup (f := m) (Finset.mem_univ (i, j))) hij⟩
    exact mem_iInter.mp hF (⟨l, by omega⟩, m) x hm
  have hinj : Function.Injective F := by
    intro a b hab
    by_contra hne
    have h1 := (hind 1 (by omega) ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])).injective
    exact absurd (h1 (a₁ := 0) (a₂ := 1) hab) (by decide)
  refine ⟨F, F.continuous.isClosedEmbedding hinj, fun x => ?_, isIndependentSet_range hind⟩
  rw [← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (Metric.mem_ball.mp hFb)

/-- Every compact metrizable space of covering dimension at most `n` is homeomorphic to a
`k`-independent subset of `ℝ^((k+2)n+k+1)`. -/
theorem exists_independent_embedding {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] {n k : ℕ} (hdim : HasCoveringDimLE X n) :
    ∃ f : X → EuclideanSpace ℝ (Fin ((k + 2) * n + (k + 1))), IsClosedEmbedding f ∧
      IsIndependentSet k (range f) :=
  let ⟨f, hf, _, h⟩ := exists_independent_embedding_norm_sub_lt hdim le_rfl
    (f₀ := fun _ => 0) continuous_const zero_lt_one
  ⟨f, hf, h⟩

/-! ### The Hilbert space -/

/-- The Hilbert space `ℓ²` of square summable real sequences. -/
abbrev HilbertSequenceSpace : Type := lp (fun _ : ℕ => ℝ) 2

/-- The numbering of the monomials in countably many variables. -/
def monomialEquiv : (ℕ →₀ ℕ) ≃ ℕ := (nonempty_equiv_of_countable).some

/-- The monomial with number `m` at a point of the Hilbert cube, multiplied by `2 ^ (-m)`. -/
def monomialCoord (u : ℕ → unitInterval) (m : ℕ) : ℝ :=
  (1 / 2) ^ m * (monomialEquiv.symm m).prod fun j e => (u j : ℝ) ^ e

theorem norm_monomialCoord_le (u : ℕ → unitInterval) (m : ℕ) :
    ‖monomialCoord u m‖ ≤ (1 / 2) ^ m := by
  have h1 : ∀ j ∈ (monomialEquiv.symm m).support,
      0 ≤ (u j : ℝ) ^ (monomialEquiv.symm m j) := fun j _ => pow_nonneg (u j).2.1 _
  have h2 : 0 ≤ (monomialEquiv.symm m).prod fun j e => (u j : ℝ) ^ e := Finset.prod_nonneg h1
  rw [monomialCoord, Real.norm_of_nonneg (mul_nonneg (by positivity) h2)]
  exact mul_le_of_le_one_right (by positivity)
    (Finset.prod_le_one₀ h1 fun j _ => pow_le_one₀ (u j).2.1 (u j).2.2)

/-- The map of the Hilbert cube to `ℓ²` whose coordinates are the weighted monomials. -/
def monomialMap (u : ℕ → unitInterval) : HilbertSequenceSpace :=
  ⟨monomialCoord u, by
    refine memℓp_gen (Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)))
    have h : ((1 : ℝ) / 4) ^ m = ((1 / 2) ^ m) ^ (2 : ℕ) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h, ENNReal.toReal_ofNat, Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_monomialCoord_le u m) 2⟩

theorem monomialMap_apply (u : ℕ → unitInterval) (m : ℕ) :
    monomialMap u m = monomialCoord u m := rfl

theorem continuous_monomialMap : Continuous monomialMap := by
  have h : ∀ u, monomialMap u = ∑' m, lp.single 2 m (monomialCoord u m) := fun u =>
    (lp.hasSum_single (by norm_num) (monomialMap u)).tsum_eq.symm
  rw [show monomialMap = fun u => ∑' m, lp.single 2 m (monomialCoord u m) from funext h]
  refine continuous_tsum (u := fun m => (1 / 2 : ℝ) ^ m) (fun m => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun m u => ?_
  · refine (lp.isometry_single m).continuous.comp (continuous_const.mul ?_)
    exact continuous_finsetProd _ fun j _ =>
      (continuous_subtype_val.comp (continuous_apply j)).pow _
  · rw [lp.norm_single (by norm_num)]
    exact norm_monomialCoord_le u m

/-- The coordinates of the Hilbert cube are multiples of coordinates of `monomialMap`. -/
theorem coord_eq_mul_monomialMap (u : ℕ → unitInterval) (j : ℕ) :
    (u j : ℝ) = 2 ^ monomialEquiv (Finsupp.single j 1) *
      monomialMap u (monomialEquiv (Finsupp.single j 1)) := by
  rw [monomialMap_apply, monomialCoord, ← mul_assoc, ← mul_pow, Equiv.symm_apply_apply]
  norm_num

/-- The monomial map of the Hilbert cube is an embedding. -/
theorem isEmbedding_monomialMap : IsEmbedding monomialMap := by
  let r : HilbertSequenceSpace → ℕ → ℝ := fun y j => 2 ^ monomialEquiv (Finsupp.single j 1) *
    y (monomialEquiv (Finsupp.single j 1))
  have hr : Continuous r := continuous_pi fun j => continuous_const.mul
    ((continuous_apply _).comp lp.uniformContinuous_coe.continuous)
  have h : r ∘ monomialMap = fun u j => (u j : ℝ) := by
    funext u j
    exact (coord_eq_mul_monomialMap u j).symm
  refine .of_comp continuous_monomialMap hr ?_
  rw [h]
  exact IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal

/-- The images of the points of the Hilbert cube under the monomial map are linearly
independent. -/
theorem linearIndependent_monomialMap : LinearIndependent ℝ monomialMap := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc u₀ hu₀ => ?_
  -- the relation holds for the values of all polynomials
  have hpoly : ∀ P : MvPolynomial ℕ ℝ,
      ∑ u ∈ s, c u * MvPolynomial.eval (fun j => (u j : ℝ)) P = 0 := by
    intro P
    have hmon : ∀ d : ℕ →₀ ℕ, ∑ u ∈ s, c u * d.prod (fun j e => (u j : ℝ) ^ e) = 0 := fun d => by
      have h1 := congrArg (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (monomialEquiv d)) hc
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h1
      have h2 : ∀ u, lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (monomialEquiv d) (monomialMap u) =
          (1 / 2) ^ monomialEquiv d * d.prod fun j e => (u j : ℝ) ^ e := fun u => by
        change monomialCoord u (monomialEquiv d) = _
        rw [monomialCoord, Equiv.symm_apply_apply]
      simp only [h2, mul_left_comm (c _), ← Finset.mul_sum] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    simp only [MvPolynomial.eval_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    simp only [mul_left_comm (c _), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hmon d)
  -- a polynomial that vanishes at all points of `s` except `u₀`
  have hsep : ∀ u, u ≠ u₀ → ∃ j, u j ≠ u₀ j := fun u hu => Function.ne_iff.mp hu
  choose! j hj using hsep
  let P : MvPolynomial ℕ ℝ :=
    ∏ u ∈ s.erase u₀, (MvPolynomial.X (j u) - MvPolynomial.C (u (j u) : ℝ))
  have h := hpoly P
  have hP : ∀ v : ℕ → unitInterval, MvPolynomial.eval (fun i => (v i : ℝ)) P =
      ∏ u ∈ s.erase u₀, ((v (j u) : ℝ) - u (j u)) := fun v => by simp [P, map_prod]
  rw [Finset.sum_eq_single_of_mem u₀ hu₀ fun v hv hne => by
    rw [hP, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hv⟩) (sub_self _), mul_zero]] at h
  refine (mul_eq_zero.mp h).resolve_right ?_
  rw [hP]
  refine Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr fun h => ?_
  exact hj u (Finset.ne_of_mem_erase hu) (Subtype.ext h.symm)

/-- **Linearly independent embeddings into the Hilbert space** (compare K. Borsuk, *On the
k-independent subsets of the Euclidean space and of the Hilbert space*, Bull. Acad. Polon. Sci.
Cl. III 5 (1957), 351-356). Every separable metrizable space has an embedding into `ℓ²` such that
the images of its points are linearly independent. -/
theorem exists_isEmbedding_linearIndependent (X : Type*) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] : ∃ f : X → HilbertSequenceSpace, IsEmbedding f ∧ LinearIndependent ℝ f := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨F, hF⟩ := PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨monomialMap ∘ F, isEmbedding_monomialMap.comp hF,
    linearIndependent_monomialMap.comp F hF.injective⟩

/-- The image of an embedding with linearly independent points is `k`-independent for every `k`. -/
theorem isIndependentSet_range_of_linearIndependent {E X : Type*} [AddCommGroup E] [Module ℝ E]
    {f : X → E} (hf : LinearIndependent ℝ f) (k : ℕ) : IsIndependentSet k (range f) :=
  isIndependentSet_range fun _ _ _ hx => hf.affineIndependent.comp_embedding ⟨_, hx⟩

end TopComb
