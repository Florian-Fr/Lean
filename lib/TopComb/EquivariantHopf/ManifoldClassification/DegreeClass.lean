module

public import TopComb.EquivariantHopf.ExtensionClasses.ManifoldPairs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# The degree of a map and the class of its target

Let `M` and `N` be closed connected oriented manifolds of dimension `n`. The degree of a map
`f : M → N` is defined by `f_*[M] = deg f · [N]` in integral homology. A map induces the class
`f^* z ∈ Hⁿ(M; ℤ)` for a generator `z` of `Hⁿ(N; ℤ)`. Two maps have the same degree if and only if
they induce the same class.

* `TopComb.integralEvaluation_injective`: the evaluation `Hⁿ(M; ℤ) → Hom(Hₙ(M; ℤ), ℤ)` is
  injective for a closed connected oriented manifold of dimension `n`. By Poincaré duality both
  groups are infinite cyclic, and by the universal coefficient theorem the map is onto.
* `TopComb.degree_eq_iff_integralPullback_eq`: degrees and classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology Module AlgebraicTopology

namespace TopComb

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

section Coefficients

/-- The isomorphism of `ℤ` with the coefficients of the fundamental classes on homology. -/
def liftHomology (n : ℕ) (X : TopCat.{0}) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).obj X ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso).app X

theorem liftHomology_naturality (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map f ≫ (liftHomology n Y).hom =
      (liftHomology n X).hom ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map f :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso.hom).naturality f

end Coefficients

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (O : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

/-- The fundamental class with the coefficients `ℤ`. -/
def integralFundamentalClass :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).obj (TopCat.of M) :=
  (liftHomology n (TopCat.of M)).inv (O.fundamentalClass hn)

theorem liftHomology_integralFundamentalClass :
    (liftHomology n (TopCat.of M)).hom (integralFundamentalClass O hn) = O.fundamentalClass hn :=
  ConcreteCategory.congr_hom (liftHomology n (TopCat.of M)).inv_hom_id _

theorem exists_eq_zsmul_integralFundamentalClass [ConnectedSpace M]
    (w : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).obj (TopCat.of M)) :
    ∃ c : ℤ, w = c • integralFundamentalClass O hn := by
  obtain ⟨c, hc⟩ := O.exists_eq_zsmul_fundamentalClass hn ((liftHomology n (TopCat.of M)).hom w)
  refine ⟨c, ((ConcreteCategory.isIso_iff_bijective
    (liftHomology n (TopCat.of M)).hom).1 inferInstance).1 ?_⟩
  rw [map_zsmul, liftHomology_integralFundamentalClass]
  exact hc

/-- There is a homomorphism `Hₙ(M; ℤ) → ℤ` with the value `1` on the fundamental class. -/
theorem exists_hom_integralFundamentalClass [ConnectedSpace M] :
    ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).obj (TopCat.of M) ⟶ Z,
      g (integralFundamentalClass O hn) = (1 : ℤ) := by
  refine ⟨(liftHomology n (TopCat.of M)).hom ≫
    ModuleCat.ofHom (O.fundamentalClassEquiv hn).symm.toLinearMap, ?_⟩
  change (O.fundamentalClassEquiv hn).symm
    ((liftHomology n (TopCat.of M)).hom (integralFundamentalClass O hn)) = 1
  rw [liftHomology_integralFundamentalClass, LinearEquiv.symm_apply_eq,
    HomologicalOrientation.fundamentalClassEquiv_apply, one_smul]

/-- The evaluation of a class of degree `n` on the fundamental class. -/
def integralEvaluation (v : integralCohomology M n) : ℤ :=
  (TopCat.of M).singularKronecker (R := Z) (M := Z) ℤ n v (integralFundamentalClass O hn)

theorem integralEvaluation_zsmul (c : ℤ) (v : integralCohomology M n) :
    integralEvaluation O hn (c • v) = c * integralEvaluation O hn v := by
  rw [integralEvaluation, map_zsmul]
  rfl

/-- **Classes of the top degree are determined by their values on the fundamental class**, for a
closed connected oriented manifold. -/
theorem integralEvaluation_injective [ConnectedSpace M] :
    Function.Injective (integralEvaluation O hn) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let p := pointCohomologyClass O hn x
  obtain ⟨f, hf⟩ := exists_addMonoidHom_pointCohomologyClass O hn (fun _ => (1 : ℤ))
    fun _ _ _ => rfl
  have key (v : integralCohomology M n) : v = f v • p := by
    have h := addMonoidHom_ext_pointCohomologyClass O hn (f := AddMonoidHom.id _)
      (g := (AddMonoidHom.mk' (fun c : ℤ => c • p) fun a b => add_zsmul p a b).comp f) fun y => by
        change pointCohomologyClass O hn y = f (pointCohomologyClass O hn y) • p
        rw [hf, one_smul]
        exact pointCohomologyClass_eq_of_joined O hn (PathConnectedSpace.joined y x)
    exact DFunLike.congr_fun h v
  obtain ⟨g, hg⟩ := exists_hom_integralFundamentalClass O hn
  obtain ⟨v, hv⟩ := (TopCat.of M).singularKronecker_surjective Z Z n g
  have h₁ : integralEvaluation O hn v = 1 := by
    rw [integralEvaluation, hv]
    exact hg
  have h₂ : integralEvaluation O hn p ≠ 0 := fun h => by
    rw [key v, integralEvaluation_zsmul, h, mul_zero] at h₁
    exact zero_ne_one h₁
  intro u w h
  rw [key u, key w, integralEvaluation_zsmul, integralEvaluation_zsmul] at h
  rw [key u, key w, mul_right_cancel₀ h₂ h]

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (O' : HomologicalOrientation N F n) (hn' : finrank ℝ F = n)

/-- The value of `f^* v` on `[M]` is the degree of `f` times the value of `v` on `[N]`. -/
theorem integralEvaluation_integralPullback [PreconnectedSpace N] (f : C(M, N))
    (v : integralCohomology N n) : integralEvaluation O hn (integralPullback f n v) =
      O.degree O' hn f * integralEvaluation O' hn' v := by
  have h₁ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map (TopCat.ofHom f)
      (integralFundamentalClass O hn) = O.degree O' hn f • integralFundamentalClass O' hn' := by
    refine ((ConcreteCategory.isIso_iff_bijective
      (liftHomology n (TopCat.of N)).hom).1 inferInstance).1 ?_
    have h := ConcreteCategory.congr_hom (liftHomology_naturality n (TopCat.ofHom f))
      (integralFundamentalClass O hn)
    rw [map_zsmul, liftHomology_integralFundamentalClass]
    refine h.trans (Eq.trans ?_ (O.mapFundamentalClass_eq_degree_smul O' hn hn' f))
    rw [O.mapFundamentalClass_def hn f, ← liftHomology_integralFundamentalClass O hn]
    rfl
  have h₂ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality (R := Z) (M := Z)
    (TopCat.ofHom f) ℤ n v) (integralFundamentalClass O hn)
  refine h₂.trans ?_
  change (TopCat.of N).singularKronecker (R := Z) (M := Z) ℤ n v (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) n).obj Z).map (TopCat.ofHom f) (integralFundamentalClass O hn)) = _
  rw [h₁, map_zsmul]
  rfl

include hn' in
/-- **Degrees and classes.** Two maps between closed connected oriented manifolds of dimension `n`
have the same degree if and only if they induce the same class of a generator of the `n`-th
cohomology group of the target. -/
theorem degree_eq_iff_integralPullback_eq [ConnectedSpace M] [ConnectedSpace N]
    (z : CohomologyOrientation N n) (f g : C(M, N)) :
    O.degree O' hn f = O.degree O' hn g ↔
      integralPullback f n z.generator = integralPullback g n z.generator := by
  have h0 : integralEvaluation O' hn' z.generator ≠ 0 := fun h => by
    have h₁ : z.generator = 0 := integralEvaluation_injective O' hn' (h.trans (by
      rw [integralEvaluation, map_zero]
      rfl))
    have h₂ := congrArg z h₁
    rw [map_zero, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply] at h₂
    exact one_ne_zero h₂
  rw [← (integralEvaluation_injective O hn).eq_iff, integralEvaluation_integralPullback O hn O' hn',
    integralEvaluation_integralPullback O hn O' hn', mul_left_inj' h0]

end TopComb
