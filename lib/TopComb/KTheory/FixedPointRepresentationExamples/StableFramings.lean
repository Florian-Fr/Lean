module

public import TopComb.TransformationGroups.FixedPointRepresentationsProducts

@[expose] public section

/-!
# Stable framings of the tangent bundle

Let `M` be a manifold modelled on `E` and let `V` and `W` be finite-dimensional real vector spaces.
`TopComb.HasFraming I M V W` says that there are linear isomorphisms `T_x M ⊕ V → W`, `x ∈ M`,
which depend continuously on `x`.

* `TopComb.HasFraming.isStablyTrivial`, `TopComb.exists_hasFraming`: the tangent bundle of `M` is
  stably trivial if and only if there is such a family with `V = ℝᵐ` and `W = ℝⁿ`;
* `TopComb.HasFraming.of_isLocalDiffeomorph`: the pull-back along a local diffeomorphism;
* `TopComb.HasFraming.congr`, `TopComb.HasFraming.prod`: change of the vector spaces.
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TopComb

open LinearBundle

/-- **Framings**: linear isomorphisms `T_x M ⊕ V → W` which depend continuously on `x ∈ M`. -/
def HasFraming {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop :=
  ∃ θ : ∀ x : M, TangentSpace I x × V →ₗ[ℝ] W, (∀ x, Bijective (θ x)) ∧
    Continuous fun q : TangentBundle I M × V => θ q.1.proj (q.1.2, q.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A manifold with a framing `T_x M ⊕ ℝᵐ ≅ W` has a stably trivial tangent bundle. -/
theorem HasFraming.isStablyTrivial [FiniteDimensional ℝ W] {m : ℕ}
    (h : HasFraming I M (Fin m → ℝ) W) : (tangentBundleOf I M).IsStablyTrivial := by
  obtain ⟨θ, hb, hθ⟩ := h
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let D := tangentBundleOf I M
  let P := TopVectorBundle.product ℝ M (Fin m → ℝ)
  let φ := TopVectorBundle.productHomeomorph ℝ M (Fin m → ℝ)
  let ψ := TopVectorBundle.productHomeomorph ℝ M W
  let Φ : D.Total ≃ₜ TangentBundle I M :=
    TopVectorBundle.ofVectorBundleHomeomorph ℝ E (TangentSpace I : M → Type)
  let T : D.whitneySum P ⟶ TopVectorBundle.product ℝ M W :=
    { app := θ
      continuous_total := by
        have h1 : Continuous fun e : (D.whitneySum P).Total => θ e.proj e.2 :=
          hθ.comp ((Φ.continuous.comp (D.continuous_whitneyFst P)).prodMk
            (continuous_snd.comp (φ.continuous.comp (D.continuous_whitneySnd P))))
        exact ψ.symm.continuous.comp ((D.whitneySum P).continuous_proj.prodMk h1) }
  exact ⟨m, finrank ℝ W, ⟨TopVectorBundle.isoOfBijective T hb ≪≫
    TopVectorBundle.productIso (.ofFinrankEq (by simp))⟩⟩

/-- A manifold with a stably trivial tangent bundle has a framing `T_x M ⊕ ℝᵐ ≅ ℝⁿ`. -/
theorem exists_hasFraming (h : (tangentBundleOf I M).IsStablyTrivial) :
    ∃ m n : ℕ, HasFraming I M (Fin m → ℝ) (Fin n → ℝ) := by
  obtain ⟨m, n, ⟨i⟩⟩ := h
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let D := tangentBundleOf I M
  let P := TopVectorBundle.product ℝ M (Fin m → ℝ)
  let φ := TopVectorBundle.productHomeomorph ℝ M (Fin m → ℝ)
  let ψ := TopVectorBundle.productHomeomorph ℝ M (Fin n → ℝ)
  let Φ : D.Total ≃ₜ TangentBundle I M :=
    TopVectorBundle.ofVectorBundleHomeomorph ℝ E (TangentSpace I : M → Type)
  refine ⟨m, n, fun x => i.hom.app x, fun x => ?_, ?_⟩
  · exact TopVectorBundle.bijective_app_of_isIso i.hom x
  · have h1 : Continuous fun q : TangentBundle I M × (Fin m → ℝ) =>
        (⟨q.1.proj, (q.1.2, q.2)⟩ : (D.whitneySum P).Total) := by
      have h2 : Continuous fun q : TangentBundle I M × (Fin m → ℝ) => q.1.proj :=
        (FiberBundle.continuous_proj E (TangentSpace I : M → Type)).comp continuous_fst
      exact TopVectorBundle.continuous_whitneySum_mk (E := D) (F := P) h2
        (Φ.symm.continuous.comp continuous_fst)
        (φ.symm.continuous.comp (h2.prodMk continuous_snd))
    exact continuous_snd.comp (ψ.continuous.comp (i.hom.continuous_total.comp h1))

section Change

variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] in
/-- Change of the vector spaces of a framing by isomorphisms. -/
theorem HasFraming.congr (h : HasFraming I M V W) (e : V' ≃ₗ[ℝ] V) (f : W ≃ₗ[ℝ] W') :
    HasFraming I M V' W' := by
  obtain ⟨θ, hb, hθ⟩ := h
  refine ⟨fun x => f.toLinearMap ∘ₗ θ x ∘ₗ LinearMap.prodMap .id e.toLinearMap, fun x => ?_, ?_⟩
  · exact f.bijective.comp ((hb x).comp (bijective_id.prodMap e.bijective))
  · exact f.toLinearMap.continuous_of_finiteDimensional.comp (hθ.comp (continuous_fst.prodMk
      (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V'] in
/-- The sum of a framing with the identity of a vector space. -/
theorem HasFraming.prod (h : HasFraming I M V W) : HasFraming I M (V × V') (W × V') := by
  obtain ⟨θ, hb, hθ⟩ := h
  refine ⟨fun x => (θ x ∘ₗ LinearMap.prodMap .id (LinearMap.fst ℝ V V')).prod
    (LinearMap.snd ℝ V V' ∘ₗ LinearMap.snd ℝ _ _), fun x => ⟨fun a b hab => ?_, fun w => ?_⟩, ?_⟩
  · have h0 := Prod.ext_iff.1 hab
    have h1 : (a.1, a.2.1) = (b.1, b.2.1) := (hb x).1 h0.1
    have h2 : a.2.2 = b.2.2 := h0.2
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext (Prod.ext_iff.1 h1).2 h2)
  · obtain ⟨a, ha⟩ := (hb x).2 w.1
    exact ⟨(a.1, a.2, w.2), Prod.ext ha rfl⟩
  · exact (hθ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)

end Change

omit [FiniteDimensional ℝ E] in
/-- The pull-back of a framing along a local diffeomorphism. -/
theorem HasFraming.of_isLocalDiffeomorph {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] (h : HasFraming I M V W)
    {f : M' → M} (hf : IsLocalDiffeomorph I' I ∞ f) : HasFraming I' M' V W := by
  obtain ⟨θ, hb, hθ⟩ := h
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := .of_le (n := ∞) (by simp)
  refine ⟨fun x => θ (f x) ∘ₗ LinearMap.prodMap (mfderiv I' I f x).toLinearMap .id, fun x => ?_, ?_⟩
  · have h1 : Bijective (mfderiv I' I f x) := by
      rw [← hf.mfderivToContinuousLinearEquiv_coe (by simp) x]
      exact ContinuousLinearEquiv.bijective _
    exact (hb _).comp (h1.prodMap bijective_id)
  · exact hθ.comp ((((hf.contMDiff.continuous_tangentMap (by simp)).comp continuous_fst)).prodMk
      continuous_snd)

end TopComb
