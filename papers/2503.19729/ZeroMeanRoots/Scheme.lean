module

public import ZeroMeanRoots.SignChange
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.Algebra.ConstMulAction
public import TopComb.Volovikov.FreeRepresentation
public import TopComb.Volovikov.Representation

@[expose] public section

/-!
# The configuration space / test map scheme (Lemmas 3.1, 3.3, 3.4)

For a compact space `X` with its Borel σ-algebra and a set `𝓕` of subsets of `X`, the metric
thickening `P(X, 𝓕)` is the space of probability measures supported in some `A ∈ 𝓕`, with the
topology of weak convergence (`thickening`). For `γ : X → ℝ^n` the test map is
`Γ μ = ∫ γ dμ` (`meanMap`).

* `lemma_3_1`, `lemma_3_1_zero`: `Γ` has a zero on `P(X, 𝓕)` if and only if some `A ∈ 𝓕` has every
  `x ↦ ⟪a, γ x⟫` changing sign on it (having a zero on it, when the members of `𝓕` are
  connected).
* `continuous_meanMap`, `meanMap_map`: `Γ` is continuous, and equivariant for the push-forward
  action when `γ` is equivariant for a linear action.
* `lemma_3_3` (free linear actions, by Dold's theorem) and `lemma_3_3_elementary` (linear actions
  of elementary abelian groups without nonzero fixed vectors, by Volovikov's theorem): if
  `P(X, 𝓕)` is `(n − 1)`-connected, then all `x ↦ ⟪a, γ x⟫` have a zero on a common `A ∈ 𝓕`.
* `lemma_3_4`: the same conclusion when there is an equivariant map `Y → P(X, 𝓕)` but no
  equivariant map `Y → ℝ^n ∖ {0}`.
-/

noncomputable section

namespace ZeroMeanRoots

open Set MeasureTheory Module

variable {X : Type*} [MeasurableSpace X]

/-- The probability measure `∑_{x ∈ s} w x • δ_x` for weights `w ≥ 0` on `s` with sum one. -/
def finsetMeasure (s : Finset X) (w : X → ℝ) : Measure X :=
  ∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x

theorem isProbabilityMeasure_finsetMeasure {s : Finset X} {w : X → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    (hw1 : ∑ x ∈ s, w x = 1) : IsProbabilityMeasure (finsetMeasure s w) := by
  constructor
  simp only [finsetMeasure, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, hw1, ENNReal.ofReal_one]

variable [TopologicalSpace X]

/-- The metric thickening `P(X, 𝓕)`: the probability measures on `X` supported in some `A ∈ 𝓕`
(`μ(X ∖ A) = 0`), as a subspace of `ProbabilityMeasure X` with the topology of weak
convergence. -/
def thickening [OpensMeasurableSpace X] (𝓕 : Set (Set X)) : Set (ProbabilityMeasure X) :=
  {μ | ∃ A ∈ 𝓕, (μ : Measure X) Aᶜ = 0}

/-- The test map `Γ μ = ∫ γ dμ`. -/
def meanMap {n : ℕ} (γ : X → V n) (μ : ProbabilityMeasure X) : V n :=
  ∫ x, γ x ∂(μ : Measure X)

section Integrable

variable [CompactSpace X] [OpensMeasurableSpace X]

theorem integrable_of_continuous_of_compact {n : ℕ} {γ : X → V n} (hγ : Continuous γ)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable γ μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨γ, hγ⟩).integrable μ

end Integrable

theorem finsetMeasure_compl [OpensMeasurableSpace X] {s : Finset X} {w : X → ℝ} {A : Set X}
    (hA : IsClosed A) (hsA : ↑s ⊆ A) : finsetMeasure s w Aᶜ = 0 := by
  simp only [finsetMeasure, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Measure.dirac_apply' _ hA.isOpen_compl.measurableSet,
    indicator_of_notMem (show x ∉ Aᶜ from fun h => h (hsA hx)), mul_zero]

theorem integral_finsetMeasure [OpensMeasurableSpace X] {n : ℕ} {γ : X → V n}
    (hγ : Continuous γ) {s : Finset X} {w : X → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∫ x, γ x ∂(finsetMeasure s w) = ∑ x ∈ s, w x • γ x := by
  have hsm : StronglyMeasurable γ := hγ.stronglyMeasurable
  rw [finsetMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_smul_measure, integral_dirac' _ _ hsm, ENNReal.toReal_ofReal (hw x hx)]
  · intro x _
    exact (integrable_dirac' hsm eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

variable [OpensMeasurableSpace X]

/-- **Lemma 3.1** of arXiv:2503.19729. Let `X` be compact, `γ : X → ℝ^n` continuous, and `𝓕` a set
of closed subsets of `X`. Then `Γ μ = ∫ γ dμ` has a zero on `P(X, 𝓕)` if and only if there is an
`A ∈ 𝓕` on which every `f_a = ⟪a, γ ·⟫` changes sign. -/
theorem lemma_3_1 [CompactSpace X] {n : ℕ} {γ : X → V n} (hγ : Continuous γ) {𝓕 : Set (Set X)}
    (h𝓕 : ∀ A ∈ 𝓕, IsClosed A) :
    (∃ μ ∈ thickening 𝓕, meanMap γ μ = 0) ↔
      ∃ A ∈ 𝓕, ∀ a : V n, ChangesSign (fun x => inner ℝ a (γ x)) A := by
  constructor
  · rintro ⟨μ, ⟨A, hA, hμA⟩, hμ⟩
    refine ⟨A, hA, (lemma_2_9 hγ (h𝓕 A hA)).1 ?_⟩
    -- the mean of `γ` lies in the closed convex set `conv γ(A)`
    have hcpt : IsCompact (convexHull ℝ (γ '' A)) :=
      ((h𝓕 A hA).isCompact.image hγ).convexHull
    rw [← hμ]
    refine Convex.integral_mem (convex_convexHull ℝ _) hcpt.isClosed ?_
      (integrable_of_continuous_of_compact hγ _)
    have hae : ∀ᵐ x ∂(μ : Measure X), x ∈ A := measure_eq_zero_iff_ae_notMem.1 hμA |>.mono
      fun x hx => by simpa using hx
    exact hae.mono fun x hx => subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  · rintro ⟨A, hA, hsign⟩
    obtain ⟨s, w, hsA, -, hw, hw1, hwγ⟩ :=
      exists_finset_of_zero_mem_convexHull γ ((lemma_2_9 hγ (h𝓕 A hA)).2 hsign)
    have := isProbabilityMeasure_finsetMeasure (fun x hx => (hw x hx).le) hw1
    refine ⟨⟨finsetMeasure s w, this⟩, ⟨A, hA, finsetMeasure_compl (h𝓕 A hA) hsA⟩, ?_⟩
    show ∫ x, γ x ∂(finsetMeasure s w) = 0
    rw [integral_finsetMeasure hγ fun x hx => (hw x hx).le, hwγ]

/-- **Lemma 3.1** of arXiv:2503.19729, second part: if moreover every `A ∈ 𝓕` is connected, then
`Γ` has a zero on `P(X, 𝓕)` if and only if there is an `A ∈ 𝓕` on which every `f_a` has a zero. -/
theorem lemma_3_1_zero [CompactSpace X] {n : ℕ} {γ : X → V n} (hγ : Continuous γ)
    {𝓕 : Set (Set X)} (h𝓕 : ∀ A ∈ 𝓕, IsClosed A) (hconn : ∀ A ∈ 𝓕, IsPreconnected A) :
    (∃ μ ∈ thickening 𝓕, meanMap γ μ = 0) ↔
      ∃ A ∈ 𝓕, ∀ a : V n, ∃ x ∈ A, inner ℝ a (γ x) = 0 := by
  rw [lemma_3_1 hγ h𝓕]
  refine exists_congr fun A => and_congr_right fun hA => forall_congr' fun a => ?_
  constructor
  · rintro ⟨x, hx, y, hy, hx0, hy0⟩
    -- the intermediate value theorem on the connected set `A`
    have hc : ContinuousOn (fun x => inner ℝ a (γ x)) A :=
      (continuous_const.inner hγ).continuousOn
    obtain ⟨z, hz, hz0⟩ := (hconn A hA).intermediate_value hy hx hc ⟨hy0, hx0⟩
    exact ⟨z, hz, hz0⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨x, hx, x, hx, hx0.ge, hx0.le⟩

/-! ### Continuity and equivariance of `Γ` -/

theorem continuous_meanMap [CompactSpace X] {n : ℕ} {γ : X → V n} (hγ : Continuous γ) :
    Continuous (meanMap γ) := by
  have h : meanMap γ = fun μ : ProbabilityMeasure X =>
      (WithLp.toLp 2 fun i => ∫ x, γ x i ∂(μ : Measure X) : V n) := by
    funext μ
    ext i
    rw [meanMap]
    exact ((EuclideanSpace.proj i : V n →L[ℝ] ℝ).integral_comp_comm
      (integrable_of_continuous_of_compact hγ _)).symm
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun x => γ x i, (EuclideanSpace.proj i : V n →L[ℝ] ℝ).continuous.comp hγ⟩ : C(X, ℝ))

/-- `Γ(g · μ) = g · Γ(μ)` for the push-forward `g · μ` and a linear action on `ℝ^n`. -/
theorem meanMap_map [CompactSpace X] [BorelSpace X] {G : Type*} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ} (ρ : Representation ℝ G (V n)) {γ : X → V n}
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x)) (g : G)
    (μ : ProbabilityMeasure X) :
    meanMap γ (μ.map (fun x => g • x)) = ρ g (meanMap γ μ) := by
  have hm : Measurable fun x : X => g • x := (continuous_const_smul g).measurable
  rw [meanMap, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hγ.aestronglyMeasurable]
  simp_rw [hγe]
  exact (LinearMap.toContinuousLinearMap (ρ g)).integral_comp_comm
    (integrable_of_continuous_of_compact hγ _)

section Action

variable [BorelSpace X] {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
  {𝓕 : Set (Set X)}

theorem map_smul_mem_thickening (h𝓕 : ∀ A ∈ 𝓕, IsClosed A)
    (hinv : ∀ (g : G), ∀ A ∈ 𝓕, (fun x => g • x) '' A ∈ 𝓕) (g : G) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ thickening 𝓕) : μ.map (fun x => g • x) ∈ thickening 𝓕 := by
  obtain ⟨A, hA, hμA⟩ := hμ
  refine ⟨_, hinv g A hA, ?_⟩
  have hm : Measurable fun x : X => g • x := (continuous_const_smul g).measurable
  have hcl : IsClosed ((fun x => g • x) '' A) := (Homeomorph.smul g).isClosedMap A (h𝓕 A hA)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable hm.aemeasurable
    hcl.isOpen_compl.measurableSet]
  convert hμA using 2
  ext x
  simp only [mem_preimage, mem_compl_iff, mem_image, not_exists, not_and]
  constructor
  · intro h hx
    exact h x hx rfl
  · intro h y hy hyx
    exact h ((smul_left_cancel_iff g).1 hyx ▸ hy)

/-- The push-forward action `g · μ = (x ↦ g • x)_* μ` of `G` on `P(X, 𝓕)`, for a `G`-invariant
set `𝓕` of closed sets. -/
@[instance_reducible]
def thickeningAction (h𝓕 : ∀ A ∈ 𝓕, IsClosed A)
    (hinv : ∀ (g : G), ∀ A ∈ 𝓕, (fun x => g • x) '' A ∈ 𝓕) : MulAction G (thickening 𝓕) where
  smul g μ := ⟨μ.1.map (fun x => g • x), map_smul_mem_thickening h𝓕 hinv g μ.2⟩
  one_smul μ := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    show Measure.map (fun x : X => (1 : G) • x) μ.1 = μ.1
    simp [Measure.map_id']
  mul_smul g h μ := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    have hg : Measurable fun x : X => g • x := (continuous_const_smul g).measurable
    have hh : Measurable fun x : X => h • x := (continuous_const_smul h).measurable
    show Measure.map (fun x : X => (g * h) • x) μ.1 =
      Measure.map (fun x : X => g • x) (Measure.map (fun x : X => h • x) μ.1)
    rw [Measure.map_map hg hh]
    simp [Function.comp_def, mul_smul]

theorem continuousConstSMul_thickeningAction (h𝓕 : ∀ A ∈ 𝓕, IsClosed A)
    (hinv : ∀ (g : G), ∀ A ∈ 𝓕, (fun x => g • x) '' A ∈ 𝓕) :
    letI := thickeningAction h𝓕 hinv
    ContinuousConstSMul G (thickening 𝓕) :=
  letI := thickeningAction h𝓕 hinv
  ⟨fun g => ((ProbabilityMeasure.continuous_map (continuous_const_smul g)).comp
    continuous_subtype_val).subtype_mk _⟩

end Action

/-! ### Lemmas 3.3 and 3.4 -/

section Lemmas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}
  {ρ : Representation ℝ G (V n)} {γ : X → V n} {𝓕 : Set (Set X)}

/-- **Lemma 3.3** of arXiv:2503.19729, for a free linear action (by Dold's theorem). Let a
nontrivial finite group `G` act on the compact space `X` and linearly on `ℝ^n`, freely on
`ℝ^n ∖ {0}`, let `γ : X → ℝ^n` be continuous and `G`-equivariant, and let `𝓕` be a `G`-invariant
set of closed connected subsets of `X`. If `P(X, 𝓕)` is `(n − 1)`-connected, then there is an
`A ∈ 𝓕` on which every `f_a = ⟪a, γ ·⟫` has a zero. -/
theorem lemma_3_3 [Finite G] [Nontrivial G] (hfree : ∀ (g : G) (v : V n), v ≠ 0 → ρ g v = v → g = 1)
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    (h𝓕 : ∀ A ∈ 𝓕, IsClosed A) (hconn : ∀ A ∈ 𝓕, IsPreconnected A)
    (hinv : ∀ (g : G), ∀ A ∈ 𝓕, (fun x => g • x) '' A ∈ 𝓕)
    (hP : TopologicalSpace.IsNConnected (n - 1) (thickening 𝓕)) :
    ∃ A ∈ 𝓕, ∀ a : V n, ∃ x ∈ A, inner ℝ a (γ x) = 0 := by
  let := thickeningAction h𝓕 hinv
  have := continuousConstSMul_thickeningAction h𝓕 hinv
  obtain ⟨μ, hμ⟩ := TopComb.exists_eq_zero_of_freeRepresentation ρ hfree
    (by rw [finrank_euclideanSpace_fin]; omega) hP
    ((continuous_meanMap hγ).comp continuous_subtype_val)
    (fun g μ => by simp only [Function.comp_apply]; exact meanMap_map ρ hγ hγe g μ.1)
  exact (lemma_3_1_zero hγ h𝓕 hconn).1 ⟨μ.1, μ.2, hμ⟩

/-- **Lemma 3.3** of arXiv:2503.19729, for a linear action of an elementary abelian `p`-group
without nonzero fixed vectors (by Volovikov's theorem). The group `G = (ℤ/p)^k` is encoded as a
finite commutative group of exponent `p`. -/
theorem lemma_3_3_elementary {p : ℕ} [Fact p.Prime] [Finite G] (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1) (hfix : ∀ v : V n, (∀ g, ρ g v = v) → v = 0)
    (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    (h𝓕 : ∀ A ∈ 𝓕, IsClosed A) (hconn : ∀ A ∈ 𝓕, IsPreconnected A)
    (hinv : ∀ (g : G), ∀ A ∈ 𝓕, (fun x => g • x) '' A ∈ 𝓕)
    (hP : TopologicalSpace.IsNConnected (n - 1) (thickening 𝓕)) :
    ∃ A ∈ 𝓕, ∀ a : V n, ∃ x ∈ A, inner ℝ a (γ x) = 0 := by
  let := thickeningAction h𝓕 hinv
  have := continuousConstSMul_thickeningAction h𝓕 hinv
  obtain ⟨μ, hμ⟩ := TopComb.exists_eq_zero_of_representation hcomm hexp ρ hfix
    (by rwa [finrank_euclideanSpace_fin])
    ((continuous_meanMap hγ).comp continuous_subtype_val)
    (fun g μ => by simp only [Function.comp_apply]; exact meanMap_map ρ hγ hγe g μ.1)
  exact (lemma_3_1_zero hγ h𝓕 hconn).1 ⟨μ.1, μ.2, hμ⟩

/-- **Lemma 3.4** of arXiv:2503.19729. Let `G` act on the compact space `X` and linearly on
`ℝ^n`, let `γ : X → ℝ^n` be continuous and `G`-equivariant, and let `𝓕` be a set of closed
connected subsets of `X`. If there is a `G`-equivariant map `φ : Y → P(X, 𝓕)` (for the
push-forward action) but no `G`-equivariant map `Y → ℝ^n ∖ {0}`, then there is an `A ∈ 𝓕` on
which every `f_a = ⟪a, γ ·⟫` has a zero. -/
theorem lemma_3_4 (hγ : Continuous γ) (hγe : ∀ (g : G) x, γ (g • x) = ρ g (γ x))
    (h𝓕 : ∀ A ∈ 𝓕, IsClosed A) (hconn : ∀ A ∈ 𝓕, IsPreconnected A)
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] (φ : Y → thickening 𝓕) (hφ : Continuous φ)
    (hφe : ∀ (g : G) y, (φ (g • y) : ProbabilityMeasure X) = (φ y).1.map (fun x => g • x))
    (hY : ¬ ∃ ψ : Y → V n, Continuous ψ ∧ (∀ (g : G) y, ψ (g • y) = ρ g (ψ y)) ∧
      ∀ y, ψ y ≠ 0) :
    ∃ A ∈ 𝓕, ∀ a : V n, ∃ x ∈ A, inner ℝ a (γ x) = 0 := by
  refine (lemma_3_1_zero hγ h𝓕 hconn).1 ?_
  by_contra h0
  refine hY ⟨fun y => meanMap γ (φ y).1, (continuous_meanMap hγ).comp
    (continuous_subtype_val.comp hφ), fun g y => ?_, fun y hy => h0 ⟨_, (φ y).2, hy⟩⟩
  show meanMap γ (φ (g • y)).1 = ρ g (meanMap γ (φ y).1)
  rw [hφe, meanMap_map ρ hγ hγe]

end Lemmas

end ZeroMeanRoots
