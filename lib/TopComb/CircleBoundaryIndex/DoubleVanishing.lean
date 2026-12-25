module

public import TopComb.CircleBoundaryIndex.DoubleFraming
public import TopComb.CircleBoundaryIndex.DoubleIndex
public import TopComb.CircleBoundaryIndex.FramedOrientation
public import TopComb.CircleBoundaryIndex.StableClutching

@[expose] public section

/-!
# Manifolds whose double is framed

Let `Y` be a closed manifold with a framing of `Y ∖ y₀`. If the square of the clutching map of the
framing is null-homotopic after stabilization, then `Y # Y` has a framing. So twice the index of `Y`
is zero (`TopComb.IsBallComparison.cupIndex_eq_zero_of_stable`).
-/

noncomputable section

open Set Metric Function Topology Module TauCeti Manifold TopologicalSpace
open TopComb.FramedManifolds

open scoped ContDiff Manifold RealInnerProductSpace

namespace TopComb

variable {q : ℕ} {Y V W : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (q + 2))) Y]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : EuclideanSpace ℝ (Fin (q + 2)) → Y} {he : IsOpenEmbedding e}

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

/-- **Manifolds with framed double.** If the square of the clutching map of a framing of `Y ∖ y₀` is
null-homotopic on the unit sphere,
then the index of `Y` is zero. -/
theorem IsBallComparison.cupIndex_eq_zero [Nontrivial V]
    {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) x × V →ₗ[ℝ] W}
    {L : nonzeroOpens (EuclideanSpace ℝ (Fin (q + 2))) →
      (EuclideanSpace ℝ (Fin (q + 2)) × V) ≃ₗ[ℝ] W} (h : IsBallComparison he θ L)
    (hθ : IsFraming θ) (hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ e)
    {u : EuclideanSpace ℝ (Fin (q + 2))} (hu : ‖u‖ = 1) (hu₀ : u ≠ 0)
    (hh : ((h.clutching hu₀).comp (unitSphereIncl _) *
      (h.clutching hu₀).comp (unitSphereIncl _)).Homotopic 1) {m : ℕ} (hm : m + m = q + 2)
    (hm₁ : 1 < m) (hm₂ : Even m) (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) : cupIndex hm μ = 0 := by
  let y₀ : sphere (0 : 𝔼) 1 := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  let ρ : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := (ℝ ∙ u)ᗮ.reflection
  let c := puncturedCollar he y₀
  let c' := c.twist (sphereHomeomorph ρ)
  have h₁ : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (c.neck c' rfl) c.collarSet :=
    contMDiffOn_neck he hd y₀ ρ
  have h₂ : ContMDiffOn 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (c.neck c' rfl).symm c'.collarSet :=
    contMDiffOn_neck he hd y₀ ρ.symm
  obtain ⟨Z, _, _, s₁, s₂, hT, hC, hM, o₁, o₂, d₁, d₂, hc, hs⟩ :=
    c.exists_gluing_of_neck c' rfl h₁ h₂
  have hF := h.hasFraming_double hθ hd (by simp) y₀ hu hu₀ hh o₁ o₂ d₁ d₂ hc hs
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_hasFraming hF
  have : FiniteDimensional ℝ (AbsH ℝ Z m) := finiteDimensional_absH ℝ Z 𝔼 m
  obtain ⟨μ', hμ'⟩ := exists_cupIndex_double he y₀ hu₀ o₁ o₂ hc hs hm hm₁ μ
  have h3 := cupIndex_eq_zero_of_framing (E := 𝔼) (by simp) hm₂ (by omega) hm hF μ'
  linarith

/-- **Stabilization.** Let `γ(v) = L_{v/2} L_{-u/2}⁻¹` and let `Q` be a further vector space. If the
square of the family `γ ⊕ 1 ⊕ 1` of automorphisms of `W ⊕ W ⊕ Q` is null-homotopic on the unit
sphere, then the index of `Y` is zero. -/
theorem IsBallComparison.cupIndex_eq_zero_of_stable [Nontrivial V]
    {θ : ∀ x : punctured e, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) x × V →ₗ[ℝ] W}
    {L : nonzeroOpens (EuclideanSpace ℝ (Fin (q + 2))) →
      (EuclideanSpace ℝ (Fin (q + 2)) × V) ≃ₗ[ℝ] W} (h : IsBallComparison he θ L)
    (hθ : IsFraming θ) (hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ e)
    {u : EuclideanSpace ℝ (Fin (q + 2))} (hu : ‖u‖ = 1) (hu₀ : u ≠ 0)
    {γ : C({v : EuclideanSpace ℝ (Fin (q + 2)) // v ≠ 0}, (W →L[ℝ] W)ˣ)}
    (hγ : ∀ v z, (γ v : W →L[ℝ] W)
      (L ⟨(1 / 2 : ℝ) • -u, smul_ne_zero (by norm_num) (neg_ne_zero.2 hu₀)⟩ z) =
        L ⟨(1 / 2 : ℝ) • (v : EuclideanSpace ℝ (Fin (q + 2))),
          smul_ne_zero (by norm_num) v.2⟩ z)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (hh : ((isContinuousFamily_singleFamily Q (γ.comp (unitSphereIncl _))).units *
      (isContinuousFamily_singleFamily Q (γ.comp (unitSphereIncl _))).units).Homotopic 1)
    {m : ℕ} (hm : m + m = q + 2) (hm₁ : 1 < m) (hm₂ : Even m) (μ : AbsH ℝ Y (q + 2) →ₗ[ℝ] ℝ) :
    cupIndex hm μ = 0 := by
  -- the stabilized framing
  let S : ((𝔼 × V) →ₗ[ℝ] W) → (𝔼 × (V × (W × Q))) →ₗ[ℝ] ((W × W) × Q) := fun F ↦
    ((F ∘ₗ .prodMap .id (.fst ℝ V (W × Q))).prod
      (.fst ℝ W Q ∘ₗ .snd ℝ V (W × Q) ∘ₗ .snd ℝ 𝔼 _)).prod
        (.snd ℝ W Q ∘ₗ .snd ℝ V (W × Q) ∘ₗ .snd ℝ 𝔼 _)
  have hS : ∀ F : (𝔼 × V) →ₗ[ℝ] W, Bijective F → Bijective (S F) := fun F hF ↦ by
    constructor
    · rintro ⟨ξ, w, a, c⟩ ⟨ξ', w', a', c'⟩ h
      have h1 : F (ξ, w) = F (ξ', w') := congrArg (fun p ↦ p.1.1) h
      have h2 : a = a' := congrArg (fun p ↦ p.1.2) h
      have h3 : c = c' := congrArg (fun p ↦ p.2) h
      have h4 := hF.1 h1
      rw [Prod.mk.injEq] at h4
      rw [h2, h3, h4.1, h4.2]
    · rintro ⟨⟨b, a⟩, c⟩
      obtain ⟨⟨ξ, w⟩, rfl⟩ := hF.2 b
      exact ⟨(ξ, w, a, c), rfl⟩
  let θ' (x : punctured e) : TangentSpace 𝓘(ℝ, 𝔼) x × (V × (W × Q)) →ₗ[ℝ] ((W × W) × Q) := S (θ x)
  let L' (v : nonzeroOpens 𝔼) := LinearEquiv.ofBijective (S (L v)) (hS _ (L v).bijective)
  have hθ' : IsFraming θ' := by
    have : IsManifold 𝓘(ℝ, 𝔼) 1 (punctured e) := .of_le (n := ∞) (by simp)
    refine ⟨fun x ↦ hS _ (hθ.1 x), ?_⟩
    exact ((hθ.2.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have h' : IsBallComparison he θ' L' := by
    refine ⟨?_, fun v ξ w ↦ ?_⟩
    · exact ((h.isContinuousFamily.continuous.comp (by fun_prop :
        Continuous fun p : nonzeroOpens 𝔼 × (𝔼 × (V × (W × Q))) ↦ (p.1, p.2.1, p.2.2.1))).prodMk
          (by fun_prop)).prodMk (by fun_prop)
    · exact congrArg (fun b ↦ ((b, w.2.1), w.2.2)) (h.apply_mfderiv v ξ w.1)
  -- the clutching map is conjugate to the family
  let Ψ := L' ⟨(1 / 2 : ℝ) • -u, smul_ne_zero (by norm_num) (neg_ne_zero.2 hu₀)⟩
  have hΨ₁ : Continuous Ψ := Ψ.toLinearMap.continuous_of_finiteDimensional
  have hΨ₂ : Continuous Ψ.symm := Ψ.symm.toLinearMap.continuous_of_finiteDimensional
  let κ : C((((W × W) × Q) →L[ℝ] ((W × W) × Q))ˣ,
      ((𝔼 × (V × (W × Q))) →L[ℝ] (𝔼 × (V × (W × Q))))ˣ) :=
    IsContinuousFamily.units (L := fun g ↦ (Ψ.trans (unitsFamily (.id _) g)).trans Ψ.symm) <|
      hΨ₂.comp ((isContinuousFamily_unitsFamily (.id _)).continuous.comp
        (continuous_fst.prodMk (hΨ₁.comp continuous_snd)))
  have hκ : ∀ a b, κ (a * b) = κ a * κ b := fun a b ↦
    Units.ext <| ContinuousLinearMap.ext fun z ↦ by
      exact congrArg (fun p ↦ Ψ.symm ((a : ((W × W) × Q) →L[ℝ] ((W × W) × Q)) p))
        (Ψ.apply_symm_apply ((b : ((W × W) × Q) →L[ℝ] ((W × W) × Q)) (Ψ z))).symm
  have hκ₁ : κ 1 = 1 := Units.ext <| ContinuousLinearMap.ext fun z ↦ Ψ.symm_apply_apply z
  let σ := (isContinuousFamily_singleFamily Q (γ.comp (unitSphereIncl 𝔼))).units
  have key : (h'.clutching hu₀).comp (unitSphereIncl 𝔼) = κ.comp σ :=
    ContinuousMap.ext fun y ↦ Units.ext <| ContinuousLinearMap.ext fun z ↦ by
      refine congrArg Ψ.symm ?_
      exact congrArg (fun b ↦ ((b, z.2.2.1), z.2.2.2)) (hγ (unitSphereIncl 𝔼 y) (z.1, z.2.1)).symm
  refine h'.cupIndex_eq_zero hθ' hd hu hu₀ ?_ hm hm₁ hm₂ μ
  rw [key]
  have h1 : κ.comp σ * κ.comp σ = κ.comp (σ * σ) := ContinuousMap.ext fun y ↦ (hκ _ _).symm
  have h2 : κ.comp (1 : C(sphere (0 : 𝔼) 1, _)) = 1 := ContinuousMap.ext fun _ ↦ hκ₁
  rw [h1, ← h2]
  exact (ContinuousMap.Homotopic.refl κ).comp hh

end TopComb
