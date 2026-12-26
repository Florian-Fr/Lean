module

public import TopComb.IndexClasses.FiniteFibres
public import TopComb.IndexClasses.NormalFramings
public import TopComb.IndexClasses.SectionCycles
public import TopComb.IndexClasses.SmoothZeroSets

@[expose] public section

/-!
# Framings of the zero sets of transverse maps

Let `Z` be the zero set of a transverse map to the Thom space of a thickened bundle `η` over `K`. A
trivialization of `η` over a subset of `K` gives a stable framing of the part of `Z` over this
subset (`TopComb.IndexClasses.hasFraming_of_trivialization`).
-/

noncomputable section

open Set Function Topology Module Filter Manifold
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry

open scoped ContDiff Manifold

namespace TopComb.IndexClasses

variable {X K F H M V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] {η : OrBundle K} {c : C(X, ThomSpace η.thick.P)}

/-- The point of the base under a point of the zero set. -/
def baseFst (η : OrBundle K) (c : C(X, ThomSpace η.thick.P)) : C(finiteSet c, K) :=
  (ContinuousMap.fst : C(K × OpBall η.E, K)).comp (baseMap c)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Framings from trivializations.** Let `j : M → X` be an immersion into the zero set of a
transverse map `c` to the Thom space of the thickened bundle `η`, and let `Ψₐ : V → η_{f(a)}` be a
continuous family of injective linear maps, for a map `f : M → K` such that the projections of `η`
at `f(a)` and at the point of `K` under `j(a)` are near. If `dim M + dim V = dim X`, then `TM ⊕ V`
is trivial. -/
theorem hasFraming_of_trivialization (hc : IsTransverse c) {j : M → X}
    (hj : ContMDiff I 𝓘(ℝ, X) ∞ j) (hi : ∀ a, Injective (mfderiv I 𝓘(ℝ, X) j a))
    (hjZ : ∀ a, j a ∈ zeroSet c) {f : M → K}
    (hf : ∀ a, dist (η.P (f a)) (η.P (baseFst η c ⟨j a, (hjZ a).1⟩)) < 1) {Ψ : M → V →L[ℝ] η.E}
    (hΨ : Continuous Ψ) (hΨi : ∀ a, Injective (Ψ a)) (hΨf : ∀ a v, η.P (f a) (Ψ a v) = Ψ a v)
    (hd : finrank ℝ F + finrank ℝ V = finrank ℝ X) : HasFraming I M V X := by
  let b : C(M, K × OpBall η.E) :=
    (baseMap c).comp ⟨fun a ↦ ⟨j a, (hjZ a).1⟩, hj.continuous.subtype_mk _⟩
  have hb (a) : (c (j a)).proj = thickProj η.P (b a) := (apply_baseMap c ⟨j a, (hjZ a).1⟩).symm
  let S (x : X) : η.E := (c x).vec
  have hS (x) (hx : x ∈ finiteSet c) : HasFDerivAt S (fderiv ℝ S x) x :=
    ((hc.contDiffAt_vec x hx).differentiableAt (by simp)).hasFDerivAt
  have hS' : ContinuousOn (fderiv ℝ S) (finiteSet c) := ContDiffOn.continuousOn_fderiv_of_isOpen
    (n := ∞) (fun x hx ↦ (hc.contDiffAt_vec x hx).contDiffWithinAt) (isOpen_finiteSet c) (by simp)
  let A (a : M) : X →L[ℝ] η.E := (thickProj η.P (b a)).comp (fderiv ℝ S (j a))
  have hA : Continuous A := ((thickProj η.P).continuous.comp b.continuous).clm_comp
    (hS'.comp_continuous hj.continuous fun a ↦ (hjZ a).1)
  let Φ (a : M) : V →L[ℝ] η.E := (((b a).2 : η.E →L[ℝ] η.E).comp (η.P (b a).1)).comp (Ψ a)
  have hΦ : Continuous Φ := ((continuous_subtype_val.comp (continuous_snd.comp
    b.continuous)).clm_comp (η.P.continuous.comp (continuous_fst.comp b.continuous))).clm_comp hΨ
  refine hasFraming_of_family (A := A) (Φ := Φ) hj hi hA (fun a v ↦ ?_) hΦ (fun a ↦ ?_)
    (fun a v ↦ ?_) hd
  · have h₁ : S ∘ j = fun _ ↦ 0 := funext fun a ↦ (hjZ a).2
    have h₂ : mfderiv I 𝓘(ℝ, η.E) (S ∘ j) a = 0 := by
      rw [h₁]
      exact mfderiv_const
    rw [mfderiv_comp a (hS _ (hjZ a).1).differentiableAt.mdifferentiableAt
      (hj.mdifferentiable (by simp) a), mfderiv_eq_fderiv] at h₂
    have h₃ : fderiv ℝ S (j a) (mfderiv I 𝓘(ℝ, X) j a v) = 0 :=
      congrArg (fun T : TangentSpace I a →L[ℝ] η.E ↦ T v) h₂
    exact (congrArg (thickProj η.P (b a)) h₃).trans (map_zero _)
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h₁ : η.P (b a).1 (Ψ a v) = 0 := by
      rw [← OpBall.inv_apply (b a).2 (η.P (b a).1 (Ψ a v))]
      exact (congrArg (OpBall.inv (b a).2) hv).trans (map_zero _)
    have h₂ : Ψ a v = 0 := eq_zero_of_dist_lt_one (by rw [dist_comm]; exact hf a) (hΨf a v) h₁
    exact hΨi a (h₂.trans (map_zero _).symm)
  · have h₀ : thickProj η.P (b a) (Φ a v) = Φ a v := by
      change ((b a).2 : η.E →L[ℝ] η.E) (η.P (b a).1 (OpBall.inv (b a).2
        (((b a).2 : η.E →L[ℝ] η.E) (η.P (b a).1 (Ψ a v))))) = _
      rw [OpBall.inv_apply]
      exact congrArg _ (congrArg (fun T : η.E →L[ℝ] η.E ↦ T (Ψ a v)) (η.idem (b a).1))
    obtain ⟨ξ, hξ⟩ := hc.transverse (j a) (hjZ a) (Φ a v)
    have h₁ (w : η.E) : (c (j a)).proj w = thickProj η.P (b a) w :=
      congrArg (fun T : η.E →L[ℝ] η.E ↦ T w) (hb a)
    exact ⟨ξ, (h₁ _).symm.trans (hξ.trans ((h₁ _).trans h₀))⟩

/-- The rank of the bundles of the family of involutions. -/
theorem finrank_of_involution (ξ : OrBundle K) {V : Submodule ℝ ξ.E} {x : K} {U : ξ.E →L[ℝ] ξ.E}
    (h₁ : ∀ v ∈ V, ξ.P x (U v) = U v) (h₂ : ∀ z, ξ.P x z = z → U z ∈ V) (h₃ : ∀ v, U (U v) = v) :
    finrank ℝ V = ξ.rk := by
  rw [← ξ.finrank_range x]
  have h₄ (z : ξ.E) (hz : z ∈ (ξ.P x : ξ.E →ₗ[ℝ] ξ.E).range) : ξ.P x z = z := by
    obtain ⟨w, rfl⟩ := hz
    exact congrArg (fun T : ξ.E →L[ℝ] ξ.E ↦ T w) (ξ.idem x)
  exact LinearEquiv.finrank_eq
    { toFun := fun v ↦ ⟨U v, U v, h₁ v v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add U _ _)
      map_smul' := fun a v ↦ Subtype.ext (map_smul U _ _)
      invFun := fun z ↦ ⟨U z, h₂ z (h₄ z z.2)⟩
      left_inv := fun v ↦ Subtype.ext (h₃ _)
      right_inv := fun z ↦ Subtype.ext (h₃ _) }

end TopComb.IndexClasses
