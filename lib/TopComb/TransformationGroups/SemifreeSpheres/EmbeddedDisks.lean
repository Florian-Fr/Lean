module

public import TopComb.TransformationGroups.SemifreeSpheres.OrthogonalSphere
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Embedded closed disks

A smooth immersion of the closed ball `Dᵏ`, as a manifold with boundary, into a compact manifold
extends to a smooth map on an open neighbourhood of the ball (`exists_ball_extension`): the manifold
is embedded in a Euclidean space, the map is extended there, and a smooth retraction of a tubular
neighbourhood leads back. Two embedded disks that meet exactly in their boundary spheres therefore
give a twisted sphere in the sense of `IsTwistedSphere` (`exists_isTwistedSphere`). Conversely the
closed unit ball in a chart is a smoothly embedded closed ball (`isSmoothEmbedding_chart_symm`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric TauCeti EuclideanGeometry
open scoped ContDiff Manifold

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-! ### Extension of an embedded disk -/

section Extension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N]

/-- **Extension of an immersed closed disk.** A smooth immersion of `Dᵏ`, `k ≥ 1`, into a compact
manifold is the restriction of a map of `ℝᵏ` that is smooth on an open neighbourhood of `Dᵏ` and has
an injective differential at each point of `Dᵏ`. -/
theorem exists_ball_extension {k : ℕ} [NeZero k] {i : Ball k → N} (hi : ContMDiff (𝓡∂ k) J ∞ i)
    (himm : ∀ y, Injective (mfderiv (𝓡∂ k) J i y)) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin k))) (d : EuclideanSpace ℝ (Fin k) → N), IsOpen Ω ∧
      closedBall 0 1 ⊆ Ω ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J ∞ d Ω ∧
      (∀ y : Ball k, d y = i y) ∧ ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1,
        Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J d y) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  have : Nonempty N := ⟨i ⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨m, e, he, hem, hed⟩ := exists_embedding_euclidean_of_compact (I := J) (M := N)
  let ε : SmoothEmbedding J 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ N (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨e, he⟩, he.isImmersion_of_injective_mfderiv (by simp) hed, hem.isEmbedding⟩
  obtain ⟨W, hW, hεW, -, ρ, hρ, hρe⟩ := ε.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  replace hρe (x : N) : ρ (e x) = x := hρe x
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ e (i (toClosedBall p.2)))
      (univ ×ˢ closedBall 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (he.comp hi).comp_contMDiffOn
      (contMDiffOn_toClosedBall.comp contDiff_snd.contMDiff.contMDiffOn fun p hp ↦ hp.2)
  obtain ⟨f, hf, hfi⟩ := exists_contDiff_extension_closedBall h1
  have hG : ContDiff ℝ ∞ fun y ↦ f (0, y) := hf.comp (contDiff_prodMk_right _)
  have hGi (y : Ball k) : f (0, y) = e (i y) := by rw [hfi 0 y y.2, toClosedBall_coe]
  have hΩ : IsOpen ((fun y ↦ f (0, y)) ⁻¹' W) := hW.preimage hG.continuous
  have hsub : closedBall 0 1 ⊆ (fun y ↦ f (0, y)) ⁻¹' W := fun y hy ↦ by
    change f (0, y) ∈ W
    rw [hGi ⟨y, hy⟩]
    exact hεW (mem_range_self (f := e) _)
  have hd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J ∞ (fun y ↦ ρ (f (0, y)))
      ((fun y ↦ f (0, y)) ⁻¹' W) := hρ.comp hG.contMDiff.contMDiffOn fun _ hy ↦ hy
  have hdi (y : Ball k) : ρ (f (0, y)) = i y := by rw [hGi, hρe]
  refine ⟨_, fun y ↦ ρ (f (0, y)), hΩ, hsub, hd, hdi, fun y hy ↦ ?_⟩
  let y' : Ball k := ⟨y, hy⟩
  let e := subtypeValClosedBallTangentEquiv (n := k) y'
  have h2 := ((hd.contMDiffAt (hΩ.mem_nhds (hsub hy))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp y' ((contMDiff_subtypeVal_closedBall
      (E := EuclideanSpace ℝ (Fin k)) (n := k) (k := ∞)).mdifferentiable (by simp) y').hasMFDerivAt
  have h3 : (fun y ↦ ρ (f (0, y))) ∘ Subtype.val = i := funext hdi
  rw [h3] at h2
  have h4 := hasMFDerivAt_unique h2 (hi.mdifferentiable (by simp) y').hasMFDerivAt
  have h5 (w : TangentSpace (𝓡∂ k) y') : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J
      (fun y ↦ ρ (f (0, y))) y (e w) = mfderiv (𝓡∂ k) J i y' w := by
    rw [← h4]
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J (fun y ↦ ρ (f (0, y))) y)
      (DFunLike.congr_fun (subtypeValClosedBallTangentEquiv_toContinuousLinearMap (n := k) y') w)
  intro v v' hv
  obtain ⟨w, rfl⟩ := e.surjective v
  obtain ⟨w', rfl⟩ := e.surjective v'
  rw [h5, h5] at hv
  exact congrArg e (himm y' hv)

variable [MulAction Circle N]

/-- **Two embedded disks form a twisted sphere.** If the fixed point set is the union of two smooth
embedded disks `i₀` and `i₁` of dimension `k ≥ 1` whose intersection is the boundary sphere of each
of them, it is a twisted sphere in the sense of `IsTwistedSphere`. -/
theorem exists_isTwistedSphere {k : ℕ} [NeZero k] {i₀ i₁ : Ball k → N}
    (h₀ : IsSmoothEmbedding (𝓡∂ k) J ∞ i₀) (h₁ : IsSmoothEmbedding (𝓡∂ k) J ∞ i₁)
    (hfix : ∀ x, (∀ g : Circle, g • x = x) ↔ x ∈ range i₀ ∪ range i₁)
    (hm₀ : range i₀ ∩ range i₁ = i₀ '' {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1})
    (hm₁ : range i₀ ∩ range i₁ = i₁ '' {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1}) :
    ∃ (Ω₀ Ω₁ : Set (EuclideanSpace ℝ (Fin k))) (d₀ d₁ : EuclideanSpace ℝ (Fin k) → N),
      IsTwistedSphere J Ω₀ Ω₁ d₀ d₁ ∧ (∀ y : Ball k, d₀ y = i₀ y) ∧ ∀ y : Ball k, d₁ y = i₁ y := by
  obtain ⟨Ω₀, d₀, ho₀, hs₀, hd₀, he₀, hi₀⟩ := exists_ball_extension h₀.contMDiff
    fun y ↦ h₀.isImmersion.mfderiv_injective (by simp) y
  obtain ⟨Ω₁, d₁, ho₁, hs₁, hd₁, he₁, hi₁⟩ := exists_ball_extension h₁.contMDiff
    fun y ↦ h₁.isImmersion.mfderiv_injective (by simp) y
  have him {d : EuclideanSpace ℝ (Fin k) → N} {i : Ball k → N} (h : ∀ y : Ball k, d y = i y) :
      d '' closedBall 0 1 = range i := by
    rw [image_eq_range]
    exact congrArg range (funext h)
  have hinj {d : EuclideanSpace ℝ (Fin k) → N} {i : Ball k → N} (h : ∀ y : Ball k, d y = i y)
      (hi : Injective i) : InjOn d (closedBall 0 1) := fun y hy y' hy' h1 ↦
    congrArg Subtype.val (hi ((h ⟨y, hy⟩).symm.trans (h1.trans (h ⟨y', hy'⟩))))
  refine ⟨Ω₀, Ω₁, d₀, d₁, ⟨⟨ho₀, hs₀, hd₀, hinj he₀ h₀.isEmbedding.injective, hi₀, fun y hy ↦ ?_⟩,
    ⟨ho₁, hs₁, hd₁, hinj he₁ h₁.isEmbedding.injective, hi₁, fun y hy ↦ ?_⟩, fun x hx ↦ ?_,
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩, he₀, he₁⟩
  · exact (hfix _).2 (.inl (he₀ ⟨y, hy⟩ ▸ mem_range_self _))
  · exact (hfix _).2 (.inr (he₁ ⟨y, hy⟩ ▸ mem_range_self _))
  · rw [him he₀, him he₁]
    exact (hfix x).1 hx
  · rw [him he₁, he₀ ⟨y, hy⟩]
    refine Iff.trans ?_ (h₀.isEmbedding.injective.mem_set_image (a := ⟨y, hy⟩)
      (s := {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1}))
    rw [← hm₀]
    exact ⟨fun h ↦ ⟨mem_range_self _, h⟩, fun h ↦ h.2⟩
  · rw [him he₀, he₁ ⟨y, hy⟩]
    refine Iff.trans ?_ (h₁.isEmbedding.injective.mem_set_image (a := ⟨y, hy⟩)
      (s := {y | ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1}))
    rw [← hm₁]
    exact ⟨fun h ↦ ⟨h, mem_range_self _⟩, fun h ↦ h.1⟩

omit [J.Boundaryless] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] [FiniteDimensional ℝ E] in
/-- **Two fixed points form a twisted sphere** of dimension `0`. -/
theorem isTwistedSphere_of_fixedPoints {x₀ x₁ : N} (h01 : x₀ ≠ x₁)
    (hfix : ∀ x : N, (∀ g : Circle, g • x = x) ↔ x = x₀ ∨ x = x₁) :
    IsTwistedSphere J univ univ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x₀) fun _ ↦ x₁ := by
  have hc (x : N) (hx : x = x₀ ∨ x = x₁) :
      FixedCell J univ (fun _ : EuclideanSpace ℝ (Fin 0) ↦ x) :=
    ⟨isOpen_univ, subset_univ _, contMDiffOn_const, fun _ _ _ _ _ ↦ Subsingleton.elim _ _,
      fun _ _ v w _ ↦ Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w,
      fun _ _ ↦ (hfix x).2 hx⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  refine ⟨hc x₀ (.inl rfl), hc x₁ (.inr rfl), fun x hx ↦ ?_, fun y hy ↦ ⟨?_, fun h ↦ ?_⟩,
    fun y hy ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · exact ((hfix x).1 hx).imp (fun h ↦ ⟨0, h0, h.symm⟩) fun h ↦ ⟨0, h0, h.symm⟩
  · rintro ⟨_, _, h⟩
    exact absurd h.symm h01
  · simp [Subsingleton.elim y 0] at h
  · rintro ⟨_, _, h⟩
    exact absurd h h01
  · simp [Subsingleton.elim y 0] at h

end Extension

/-! ### The closed unit ball in a chart -/

/-- The inversion used by the charts of the closed ball, as a partial homeomorphism. -/
def inversionChart {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun := inversion c √2
  invFun := inversion c √2
  source := {c}ᶜ
  target := {c}ᶜ
  map_source' _ hy := (inversion_eq_center (by positivity)).not.2 hy
  map_target' _ hy := (inversion_eq_center (by positivity)).not.2 hy
  left_inv' _ _ := inversion_inversion _ (by positivity) _
  right_inv' _ _ := inversion_inversion _ (by positivity) _
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_const.inversion continuousOn_const continuousOn_id fun _ h ↦ h
  continuousOn_invFun := continuousOn_const.inversion continuousOn_const continuousOn_id fun _ h ↦ h

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = n)]

/-- **The closed unit ball in a chart** is a smoothly embedded closed ball, as a manifold with
boundary. -/
theorem isSmoothEmbedding_chart_symm {χ : OpenPartialHomeomorph M V}
    (hχ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, V) (𝓡 n) ∞ χ.symm χ.target) (ht : closedBall 0 1 ⊆ χ.target) :
    IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞ fun y : closedBall (0 : V) 1 ↦ χ.symm y := by
  constructor
  · rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
    intro y
    obtain ⟨φ, hφ, -⟩ := exists_chartAt_closedBall_eq (n := n) y
    let c : EuclideanSpace ℝ (Fin n) := -EuclideanSpace.single 0 1
    let ψ := (χ.transHomeomorph φ.toHomeomorph).trans (inversionChart c)
    have hψs {x : M} : x ∈ ψ.source ↔ x ∈ χ.source ∧ φ (χ x) ≠ c := Iff.rfl
    have hsrc {z : closedBall (0 : V) 1} : z ∈ (closedBallChart φ).source ↔ φ z ≠ c := by
      rw [closedBallChart_source, mem_ofPred_eq]
    have hinv : ContDiffOn ℝ ∞ (inversion c √2) {c}ᶜ :=
      contDiffOn_const.inversion contDiffOn_const contDiffOn_id fun _ h ↦ h
    have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := by
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn (I := 𝓡 n) (n := ∞) ψ ?_ ?_
      · exact hinv.contMDiffOn.comp (φ.contDiff.contMDiff.comp_contMDiffOn
          (hχ.mono fun x hx ↦ (hψs.1 hx).1)) fun x hx ↦ (hψs.1 hx).2
      · exact hχ'.comp (φ.symm.contDiff.contMDiff.comp_contMDiffOn
          (hinv.contMDiffOn.mono fun x hx ↦ hx.1)) fun x hx ↦ hx.2
    refine IsImmersionAt.mk_of_charts (F := PUnit.{1}) (.prodUnique ℝ _ _) (closedBallChart φ) ψ
      (hsrc.2 hφ)
      (hψs.2 ⟨χ.map_target (ht y.2), by rwa [χ.right_inv (ht y.2)]⟩)
      (IsManifold.maximalAtlas_subset_of_le le_top (IsManifold.subset_maximalAtlas
        (atlas_closedBall (E := V) (n := n) ▸ mem_range_self φ))) hψ
      (fun z hz ↦ hψs.2 ⟨χ.map_target (ht z.2), by
        rw [χ.right_inv (ht z.2)]
        exact hsrc.1 hz⟩) fun u hu ↦ ?_
    rw [OpenPartialHomeomorph.extend_target', closedBallChart_target, image_univ] at hu
    obtain ⟨w, rfl⟩ := hu
    change inversion c √2 (φ (χ (χ.symm ((closedBallChart φ).symm ((𝓡∂ n).symm ((𝓡∂ n) w)))))) = _
    rw [ModelWithCorners.left_inv, χ.right_inv (ht (Subtype.prop _)),
      closedBallChart_symm_apply_coe, φ.apply_symm_apply, inversion_inversion _ (by positivity)]
    rfl
  · exact χ.symm.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion ht)

end TopComb.SemifreeSpheres
