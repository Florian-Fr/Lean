module

public import TopComb.Smooth.HaarAverage
public import TopComb.TransformationGroups.OrthogonalAction
public import TopComb.TransformationGroups.SmoothApproximation.LinearTube
public import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth maps on closed sets and equivariant approximation in representations

A map `φ : M → N` of manifolds is smooth on a subset `A` if near every point of `A` some smooth map
agrees with `φ` on `A` (G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic
Press, 1972, Theorem VI.4.2, p. 317, and its proof). For a map to an orthogonal representation `ℝᵐ`
of the compact Lie group `G` the approximation by smooth equivariant maps is obtained by averaging.

* `IsSmoothOnSet`: the map is smooth on a subset;
* `exists_contMDiff_approx_eqOn_of_isSmoothOnSet`: approximation by smooth maps to a normed space,
  relative to a closed set on which the map is smooth;
* `equivariantAverage`: the average `x ↦ ∫ g λ(g⁻¹ x) dg`;
* `exists_equivariant_contMDiff_approx`: equivariant smooth approximation of an equivariant map
  `M → ℝᵐ`, relative to a closed invariant set on which the map is smooth.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Filter MeasureTheory TauCeti

open scoped ContDiff Manifold

namespace TopComb

section SmoothOnSet

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP)
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

/-- **Smooth on a subset.** The map `φ : M → N` is smooth on the subset `A` of `M` if every point of
`A` has a neighbourhood `V` with a smooth map `V → N` that agrees with `φ` on `A ∩ V`. -/
def IsSmoothOnSet (A : Set M) (φ : M → N) : Prop :=
  ∀ x ∈ A, ∃ V ∈ 𝓝 x, ∃ f : M → N, ContMDiffOn IM IN ∞ f V ∧ EqOn f φ (A ∩ V)

variable {IM IN IP}

/-- A map that is smooth near the points of `A` is smooth on `A`. -/
theorem isSmoothOnSet_of_contMDiffOn {A V : Set M} {φ : M → N} (hV : V ∈ 𝓝ˢ A)
    (hφ : ContMDiffOn IM IN ∞ φ V) : IsSmoothOnSet IM IN A φ := fun x hx ↦
  ⟨V, mem_nhdsSet_iff_forall.1 hV x hx, φ, hφ, fun _ _ ↦ rfl⟩

/-- Every map is smooth on the empty set. -/
theorem isSmoothOnSet_empty (φ : M → N) : IsSmoothOnSet IM IN ∅ φ := fun _ hx ↦ hx.elim

/-- The composite of a map that is smooth on `A` with a smooth map is smooth on `A`. -/
theorem IsSmoothOnSet.comp {A : Set M} {φ : M → N} (hφ : IsSmoothOnSet IM IN A φ) {θ : N → P}
    (hθ : ContMDiff IN IP ∞ θ) : IsSmoothOnSet IM IP A (θ ∘ φ) := fun x hx ↦ by
  obtain ⟨V, hV, f, hf, hfφ⟩ := hφ x hx
  exact ⟨V, hV, θ ∘ f, hθ.comp_contMDiffOn hf, fun y hy ↦ congrArg θ (hfφ hy)⟩

/-- A map that agrees with `φ` on `A` and is smooth near the points of the closed set `K` is smooth
on `A ∪ K` if `φ` is smooth on `A`. -/
theorem IsSmoothOnSet.union {A K V : Set M} {φ ψ : M → N} (hφ : IsSmoothOnSet IM IN A φ)
    (h : EqOn ψ φ A) (hK : IsClosed K) (hV : V ∈ 𝓝ˢ K) (hψ : ContMDiffOn IM IN ∞ ψ V) :
    IsSmoothOnSet IM IN (A ∪ K) ψ := fun x hx ↦ by
  by_cases hxK : x ∈ K
  · exact ⟨V, mem_nhdsSet_iff_forall.1 hV x hxK, ψ, hψ, fun _ _ ↦ rfl⟩
  · obtain ⟨V', hV', f, hf, hfφ⟩ := hφ x (hx.resolve_right hxK)
    refine ⟨V' ∩ Kᶜ, inter_mem hV' (hK.isOpen_compl.mem_nhds hxK), f, hf.mono inter_subset_left,
      fun y hy ↦ ?_⟩
    have hyA : y ∈ A := hy.1.resolve_right hy.2.2
    exact (hfφ ⟨hyA, hy.2.1⟩).trans (h hyA).symm

/-- **Smooth approximation relative to a closed set.** Let `f : M → F` be a map to a normed space
that is smooth on the closed set `A`. For every `δ > 0` there is a smooth map `M → F` with distance
less than `δ` from `f` that agrees with `f` on `A`. -/
theorem exists_contMDiff_approx_eqOn_of_isSmoothOnSet [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
    [SigmaCompactSpace M] [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : Continuous f) {A : Set M} (hA : IsClosed A)
    (hfA : IsSmoothOnSet IM 𝓘(ℝ, F) A f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : M → F, ContMDiff IM 𝓘(ℝ, F) ∞ l ∧ (∀ x, dist (l x) (f x) < δ) ∧ EqOn l f A := by
  let t : M → Set F := fun x ↦ Metric.ball (f x) δ ∩ {y | x ∈ A → y = f x}
  have ht (x) : Convex ℝ (t x) :=
    (convex_ball _ _).inter (convex_singleton _).setOfPred_const_imp
  obtain ⟨l, hl⟩ := exists_contMDiffMap_forall_mem_convex_of_local IM (n := ⊤) ht fun x ↦ by
    by_cases hx : x ∈ A
    · obtain ⟨V, hV, h, hh, hhf⟩ := hfA x hx
      have h1 : ContinuousAt h x := (hh.contMDiffAt hV).continuousAt
      have h2 : h x = f x := hhf ⟨hx, mem_of_mem_nhds hV⟩
      have h3 : ∀ᶠ y in 𝓝 x, dist (h y) (f y) < δ :=
        (h1.dist hf.continuousAt).eventually_lt continuousAt_const (by rw [h2, dist_self]; exact hδ)
      exact ⟨V ∩ {y | dist (h y) (f y) < δ}, inter_mem hV h3, h, hh.mono inter_subset_left,
        fun y hy ↦ ⟨hy.2, fun hyA ↦ hhf ⟨hyA, hy.1⟩⟩⟩
    · have h3 : ∀ᶠ y in 𝓝 x, dist (f x) (f y) < δ :=
        (continuousAt_const.dist hf.continuousAt).eventually_lt continuousAt_const
          (by rw [dist_self]; exact hδ)
      exact ⟨{y | dist (f x) (f y) < δ} ∩ Aᶜ, inter_mem h3 (hA.isOpen_compl.mem_nhds hx),
        fun _ ↦ f x, contMDiffOn_const, fun y hy ↦ ⟨hy.1, fun hyA ↦ (hy.2 hyA).elim⟩⟩
  exact ⟨l, l.contMDiff, fun x ↦ (hl x).1, fun x hx ↦ (hl x).2 hx⟩

end SmoothOnSet

section Average

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [MulAction G M] {m : ℕ}

/-- **Equivariant averages** (Bredon, *Introduction to Compact Transformation Groups*, p. 318). The
average `x ↦ ∫ g λ(g⁻¹ x) dg` of a map `λ` to an orthogonal representation `ρ` of `G`, over the
normalized Haar measure. -/
def equivariantAverage (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
    (l : M → EuclideanSpace ℝ (Fin m)) (x : M) : EuclideanSpace ℝ (Fin m) :=
  letI := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  ∫ g, orthogonalOp ρ g (l (g⁻¹ • x)) ∂haarProb G

variable (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- The average over any Borel structure given as an instance. -/
theorem equivariantAverage_apply [MeasurableSpace G] [BorelSpace G]
    (l : M → EuclideanSpace ℝ (Fin m)) (x : M) :
    equivariantAverage ρ l x = ∫ g, orthogonalOp ρ g (l (g⁻¹ • x)) ∂haarProb G := by
  rcases ‹BorelSpace G› with ⟨h⟩
  subst h
  rfl

/-- At a point `x` with `g λ(g⁻¹ x) = v` for all `g` the average has the value `v`. -/
theorem equivariantAverage_eq_of_forall {l : M → EuclideanSpace ℝ (Fin m)} {x : M}
    {v : EuclideanSpace ℝ (Fin m)} (h : ∀ g : G, orthogonalOp ρ g (l (g⁻¹ • x)) = v) :
    equivariantAverage ρ l x = v := by
  borelize G
  rw [equivariantAverage_apply]
  simp only [h]
  simp

variable [TopologicalSpace M] [ContinuousSMul G M]

/-- The average of a map is equivariant. -/
theorem equivariantAverage_smul (hρ : Continuous ρ) {l : M → EuclideanSpace ℝ (Fin m)}
    (hl : Continuous l) (h : G) (x : M) :
    equivariantAverage ρ l (h • x) = orthogonalOp ρ h (equivariantAverage ρ l x) := by
  borelize G
  have h1 : Continuous fun g : G ↦ orthogonalOp ρ g (l (g⁻¹ • x)) :=
    (continuous_orthogonalOp ρ hρ).clm_apply (by fun_prop)
  rw [equivariantAverage_apply, equivariantAverage_apply,
    ← (orthogonalOp ρ h).integral_comp_comm (integrable_haarProb h1),
    ← integral_mul_left_eq_self (fun g ↦ orthogonalOp ρ g (l (g⁻¹ • h • x))) h]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  change orthogonalOp ρ (h * g) (l ((h * g)⁻¹ • h • x)) = _
  rw [orthogonalOp_mul_apply, smul_smul, mul_inv_rev, inv_mul_cancel_right]

/-- **Averages stay close.** If the map `λ` has distance at most `δ` from the equivariant map `f`,
so does its average. -/
theorem dist_equivariantAverage_le (hρ : Continuous ρ) {l f : M → EuclideanSpace ℝ (Fin m)}
    (hlc : Continuous l) (hf : ∀ (g : G) x, f (g • x) = orthogonalOp ρ g (f x)) {δ : ℝ}
    (hl : ∀ x, dist (l x) (f x) ≤ δ) (x : M) : dist (equivariantAverage ρ l x) (f x) ≤ δ := by
  borelize G
  have h1 : Continuous fun g : G ↦ orthogonalOp ρ g (l (g⁻¹ • x)) :=
    (continuous_orthogonalOp ρ hρ).clm_apply (by fun_prop)
  have h2 : (∫ _ : G, f x ∂haarProb G) = f x := by simp
  have h3 (g : G) : ‖orthogonalOp ρ g (l (g⁻¹ • x)) - f x‖ ≤ δ := by
    have h4 : f x = orthogonalOp ρ g (f (g⁻¹ • x)) := by rw [← hf, smul_inv_smul]
    rw [h4, ← map_sub, ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ g),
      ← dist_eq_norm]
    exact hl _
  have h5 : equivariantAverage ρ l x - f x =
      (∫ g, orthogonalOp ρ g (l (g⁻¹ • x)) ∂haarProb G) - ∫ _ : G, f x ∂haarProb G := by
    rw [equivariantAverage_apply, h2]
  rw [dist_eq_norm, h5,
    ← integral_sub (integrable_haarProb h1) (integrable_haarProb continuous_const)]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ h3)).trans ?_
  simp

end Average

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] {m : ℕ}

include I in
/-- The average of a smooth map is smooth. -/
theorem contMDiff_equivariantAverage {ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ}
    (hρ : Continuous ρ) {l : M → EuclideanSpace ℝ (Fin m)}
    (hl : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ l) :
    ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (equivariantAverage ρ l) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  borelize G
  have h1 : ContMDiff (IM.prod I) IM ∞ fun p : M × G ↦ p.2⁻¹ • p.1 :=
    (contMDiff_smul (I := I) (I' := IM) (n := ∞) (G := G) (M := M)).comp
      (((contMDiff_inv I ∞).comp contMDiff_snd).prodMk contMDiff_fst)
  have h2 (T : G → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (hT : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (uncurry T)) : ContMDiff (IM.prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
          (uncurry fun (x : M) (g : G) ↦ T g (l (g⁻¹ • x))) :=
    hT.comp (contMDiff_snd.prodMk (hl.comp h1))
  have h5 := h2 (fun g ↦ orthogonalOp ρ g)
    (contMDiff_contRepresentation_smul I (orthogonalContRep ρ) (continuous_orthogonalContRep hρ))
  have h6 := contMDiff_integral_haar (n := ⊤) (μ := haarProb G) h5
  exact h6.congr fun x ↦ equivariantAverage_apply ρ l x

variable [FiniteDimensional ℝ EM] [SigmaCompactSpace M] [T2Space M]

include I in
/-- **Equivariant smooth approximation in representations** (Bredon, *Introduction to Compact
Transformation Groups*, p. 318). Let `f : M → ℝᵐ` be an equivariant map to an orthogonal
representation of the compact Lie group `G` that is smooth on the closed invariant set `A`. For
every `δ > 0` there is a smooth equivariant map `μ : M → ℝᵐ` with distance less than `δ` from `f`
that agrees with `f` on `A`. -/
theorem exists_equivariant_contMDiff_approx {ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ}
    (hρ : Continuous ρ) {f : M → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = orthogonalOp ρ g (f x)) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    (hfA : IsSmoothOnSet IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) A f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : M → EuclideanSpace ℝ (Fin m), ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ μ ∧
      (∀ (g : G) x, μ (g • x) = orthogonalOp ρ g (μ x)) ∧ (∀ x, dist (μ x) (f x) < δ) ∧
        EqOn μ f A := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  obtain ⟨l, hl, hlf, hlA⟩ :=
    exists_contMDiff_approx_eqOn_of_isSmoothOnSet hf hA hfA (half_pos hδ)
  refine ⟨equivariantAverage ρ l, contMDiff_equivariantAverage I hρ hl,
    equivariantAverage_smul ρ hρ hl.continuous, fun x ↦
      (dist_equivariantAverage_le ρ hρ hl.continuous hfe (fun x ↦ (hlf x).le) x).trans_lt
        (half_lt_self hδ),
    fun x hx ↦ equivariantAverage_eq_of_forall ρ fun g ↦ ?_⟩
  rw [hlA (hAi g⁻¹ x hx), ← hfe, smul_inv_smul]

end Smooth

end TopComb
