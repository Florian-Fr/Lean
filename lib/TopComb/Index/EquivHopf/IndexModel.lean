module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Changing the model space of a local index

Local homology transport is intrinsic. A continuous linear equivalence
transports compact convex sets in a chart to compact convex sets in the
other model. Thus a homological orientation can be read in either model,
and the local index has the same value. This allows successive normal
splittings in Kushkuley and Balanov, Chapter 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology TauCeti Module

namespace TopComb.EquivHopf

variable {M E F : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F M]
  {n : ℕ}

private theorem transport_changeModel (e : E ≃L[ℝ] F)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E n f =
    localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M F n f := by
  refine eq_localHomologyTransport (E := F) _ n (fun {_ _} p =>
    localHomologyTransport (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) M E n p)
    (fun _ _ => localHomologyTransport_comp _ _ _ _ _ _) ?_ f
  intro φ K hK hc hφ a b γ hγ
  let ψ : OpenPartialHomeomorph M E := φ.trans e.symm.toHomeomorph.toOpenPartialHomeomorph
  have hK' : Convex ℝ (e.symm '' K) := hK.linear_image e.symm.toLinearEquiv.toLinearMap
  have hψ : e.symm '' K ⊆ ψ.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_univ _, show e (e.symm v) ∈ φ.target from by simpa using hφ hv⟩
  have he : ψ.symm '' (e.symm '' K) = φ.symm '' K := by
    rw [image_image]
    have heq : ψ.symm ∘ e.symm = φ.symm :=
      funext fun z => congrArg φ.symm (e.apply_symm_apply z)
    exact congrArg (fun g : F → M => g '' K) heq
  have hγ' : ∀ t, γ t ∈ ψ.symm '' (e.symm '' K) := by rwa [he]
  have h := localHomologyRestriction_comp_localHomologyTransport
    (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ψ hK'
    (hc.image e.symm.continuous) hψ γ hγ' n
  generalize ψ.symm '' (e.symm '' K) = U at he hγ' h
  subst U
  exact h

/-- Read an orientation in a second model of the same dimension. -/
def changeOrientationModel (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F M]
    (s : HomologicalOrientation M E n) (h : finrank ℝ E = finrank ℝ F) :
    HomologicalOrientation M F n where
  toFun x := s x
  localOrientationTransport_toFun' {x y} f := by
    apply Subtype.ext
    rw [coe_localOrientationTransport,
      ← transport_changeModel (ContinuousLinearEquiv.ofFinrankEq h) f,
      ← coe_localOrientationTransport, s.localOrientationTransport_apply]

/-- Local classes do not change when passing to the other model. -/
theorem changeOrientationModel_apply (s : HomologicalOrientation M E n)
    (h : finrank ℝ E = finrank ℝ F) (x : M) :
    changeOrientationModel F s h x = s x := rfl

variable {N A B : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [ChartedSpace A N]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [ChartedSpace B N]

/-- The local index is unchanged by a change of both models. -/
theorem localIndex_changeOrientationModel
    (s : HomologicalOrientation M E n) (t : HomologicalOrientation N A n)
    (h : finrank ℝ E = finrank ℝ F) (k : finrank ℝ A = finrank ℝ B)
    (ha : finrank ℝ A = n) (f : C(M, N)) (x : M) :
    (changeOrientationModel F s h).localIndex (changeOrientationModel B t k) f x =
      s.localIndex t f x := by
  by_cases hx : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x
  · obtain ⟨U, hu, ho, hxU⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hx)
    have hU (z) (hz : z ∈ U) (hz' : f z = f x) : z = x := by_contra fun h => hu z hz h hz'
    rw [(changeOrientationModel F s h).localIndex_eq_iff
      (changeOrientationModel B t k) (k.symm.trans ha) f rfl ho hxU hU]
    exact s.localHomologyMap_restrict_localOrientationEquiv_symm t f rfl ho hxU hU
  · have hx' : ∃ᶠ z in 𝓝[≠] x, f z = f x := hx
    rw [HomologicalOrientation.localIndex_of_frequently_eq _ _ f hx',
      s.localIndex_of_frequently_eq t f hx']

end TopComb.EquivHopf
