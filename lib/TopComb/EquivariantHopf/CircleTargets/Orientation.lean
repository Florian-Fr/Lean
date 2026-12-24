module

public import TopComb.EquivariantHopf.CircleTargets.HurewiczTarget
public import TopComb.GCW.HopfTheorem.MapDegree

/-!
# Spaces with an infinite cyclic first homotopy group

Let `V` be a nonempty `(n - 1)`-connected space with `πₙ V ≅ ℤ`, `n ≥ 1`. For `n ≥ 2` the library
derives from the Hurewicz and universal coefficient theorems that `Hⁿ(V; ℤ) ≅ ℤ` and that evaluation
on a generator is an isomorphism `Hₙ(V; ℤ) ≅ ℤ`. We prove the same for all `n ≥ 1`. For `n = 1` the
hypothesis says that `V` is path connected with infinite cyclic fundamental group; it need not be
homotopy equivalent to a circle.

* `TopComb.CyclicTarget`: the properties used, for `n = m + 1`; `TopComb.CyclicTarget.of_homotopy`.
* `TopComb.CyclicTarget.pull_orientationEvaluation`,
  `TopComb.CyclicTarget.isIso_orientationEvaluation`,
  `TopComb.CyclicTarget.nonempty_cohomologyOrientation`.

T. tom Dieck, *Transformation Groups*, p. 126, (4.10)(iii).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace TopComb

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

/-- A target `V` for the obstruction theory in degree `n = m + 1` with `Hₙ(V; ℤ) ≅ ℤ` and projective
group `Hₙ₋₁(V; ℤ)`. -/
structure CyclicTarget (V : Type) [TopologicalSpace V] (m : ℕ) : Prop where
  /-- The Hurewicz properties. -/
  hurewicz : HurewiczTarget V (m + 1)
  /-- The homology in degree `n - 1` is projective. -/
  projective : Projective (homology Z (TopCat.of V) m)
  /-- The homology in degree `n` is infinite cyclic. -/
  cyclic : Nonempty (homology Z (TopCat.of V) (m + 1) ≅ Z)

namespace CyclicTarget

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {m : ℕ}

/-- The degree zero homology of a path connected space is projective. -/
theorem projective_homology_zero [PathConnectedSpace V] :
    Projective (homology Z (TopCat.of V) 0) := by
  have : Projective Z := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)
  exact Projective.of_iso (asIso (TopCat.singularHomology₀ε (TopCat.of V) Z)).symm this

/-- **(4.10)(iii), n(K) ≥ 1.** A nonempty `(n - 1)`-connected space with `πₙ V ≅ ℤ`. -/
theorem of_homotopy [Nonempty V]
    (hV : ∀ k < m + 1, ∀ v : V, Subsingleton (HomotopyGroup (Fin k) V v))
    (hc : ∀ v : V, Nonempty (HomotopyGroup (Fin (m + 1)) V v ≃* Multiplicative ℤ)) :
    CyclicTarget V m := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain _ | m := m
  · have : PathConnectedSpace V :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero v).2 (hV 0 (by omega) v)
    refine ⟨.one_of_mulEquiv hc, projective_homology_zero, ?_⟩
    obtain ⟨i⟩ := hc v
    let i' : FundamentalGroup V v ≃* Multiplicative ℤ :=
      (HomotopyGroup.pi1MulEquivFundamentalGroup (X := V) (x := v)).symm.trans i
    have hcomm : ∀ a b : FundamentalGroup V v, a * b = b * a := fun a b ↦ by
      apply i'.injective
      rw [map_mul, map_mul, mul_comm]
    let _ : CommGroup (FundamentalGroup V v) := { mul_comm := hcomm }
    let e : ((singularChains ℤ).obj (TopCat.of V)).homology 1 ≃+ ℤ :=
      (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of V) v).symm.trans
        ((Group.Abelianization.equivOfComm (H := FundamentalGroup V v)).symm.trans
          i').toAdditive
    exact ⟨(e.toIntLinearEquiv).toModuleIso⟩
  · obtain ⟨i⟩ := hc v
    exact ⟨.of_connected hV, (isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
        (X := TopCat.of V) (x := v) (fun k hk ↦ hV k hk v) ℤ (m := m + 1) (by omega)
        (by omega)).projective,
      ⟨degreeIso (fun k hk ↦ hV k hk v)
        (LinearEquiv.toModuleIso (AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive i)))⟩⟩

variable (T : CyclicTarget V m)

include T

/-- Evaluation `Hⁿ(V; ℤ) → Hom(Hₙ(V; ℤ), ℤ)` is bijective. -/
theorem bijective_singularKronecker :
    Function.Bijective ((TopCat.of V).singularKronecker (R := Z) (M := Z) ℤ (m + 1)) :=
  have := T.projective
  (TopCat.of V).singularKronecker_bijective_succ_of_projective_homology Z Z m

/-- The pullback of the class with the evaluation of `z(V)` is `f^* z(V)`. -/
theorem pull_orientationEvaluation (oV : CohomologyOrientation V (m + 1)) (f : C(U, V)) :
    pull (R := Z) (n := m + 1) (orientationEvaluation oV) (TopCat.ofHom f) =
      integralPullback f (m + 1) oV.generator := by
  have h : classOf (R := Z) (T := TopCat.of V) (n := m + 1) (orientationEvaluation oV) =
      oV.generator :=
    T.bijective_singularKronecker.1 (eval_classOf _)
  unfold pull
  rw [h]
  rfl

/-- `Hⁿ(V; ℤ) ≅ ℤ`. -/
theorem nonempty_cohomologyOrientation : Nonempty (CohomologyOrientation V (m + 1)) := by
  obtain ⟨e₀⟩ := T.cyclic
  obtain ⟨e⟩ := nonempty_homEquiv e₀
  let φ := (AddEquiv.ofBijective _ T.bijective_singularKronecker).trans e
  exact ⟨LinearEquiv.ofBijective (intLinear φ.toAddMonoidHom) φ.bijective⟩

/-- Evaluation on a generator of `Hⁿ(V; ℤ)` is an isomorphism `Hₙ(V; ℤ) ≅ ℤ`. -/
theorem isIso_orientationEvaluation (oV : CohomologyOrientation V (m + 1)) :
    IsIso (orientationEvaluation oV) := by
  obtain ⟨e₀⟩ := T.cyclic
  let e := orientationEvaluation oV
  let c : ℤ := (e₀.inv ≫ e).hom (1 : ℤ)
  have hc : e = c • e₀.hom := by
    have h1 : e₀.inv ≫ e = c • 𝟙 Z := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      change c = c • (1 : ℤ)
      rw [smul_eq_mul, mul_one]
    rw [← Category.comp_id e₀.hom, ← Preadditive.comp_zsmul, ← h1, Iso.hom_inv_id_assoc]
  let d : ℤ := oV (classOf (R := Z) (T := TopCat.of V) (n := m + 1) e₀.hom)
  have hd : e₀.hom = d • e := by
    have h1 := oV.eq_smul_generator (classOf (R := Z) (T := TopCat.of V) (n := m + 1) e₀.hom)
    have h2 := congrArg ((TopCat.of V).singularKronecker ℤ (m + 1)) h1
    rw [eval_classOf, map_zsmul] at h2
    exact h2
  have hcd : c * d = 1 := by
    have h1 : e₀.inv ≫ e₀.hom = (d * c) • 𝟙 Z := by
      conv_lhs => rw [hd, hc]
      rw [smul_smul, Preadditive.comp_zsmul, Iso.inv_hom_id]
    rw [Iso.inv_hom_id] at h1
    have h2 := ConcreteCategory.congr_hom h1 (1 : ℤ)
    change (1 : ℤ) = (d * c) • (1 : ℤ) at h2
    rw [smul_eq_mul, mul_one] at h2
    rw [mul_comm, ← h2]
  change IsIso e
  refine ⟨d • e₀.inv, ?_, ?_⟩
  · rw [hc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hcd, one_smul,
      Iso.hom_inv_id]
  · rw [hc, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm, hcd, one_smul,
      Iso.inv_hom_id]

end CyclicTarget

end TopComb
