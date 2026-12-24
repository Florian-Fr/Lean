module

public import TopComb.CechBorel.FixedPointModules.BorelDoubleCover
public import TopComb.Cohomology.BorelDimension.QuaternionCoset

/-!
# Restriction to the centre at a point and the extension of scalars

Let `G` be a generalized quaternion group with centre `C` of order two, let `X` be a `G`-space and
`x ∈ X^C`. The restriction `r_x : H*_G(X; 𝔽₂) → H*(BC; 𝔽₂)` along `BC → EG ×_G X`,
`[e] ↦ [ι(e), x]`, is compatible with the action of `H*(BG; 𝔽₂)`. If there is a class `w` in
`H¹_G(X; 𝔽₂)` with `r_x(w) ≠ 0`, then the extension of scalars
`H*_G(X; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η` is not zero in **every** degree `d ∈ ℤ/4`
(`TopComb.FixedPointModules.specializedGrade_ne_zero`).

This is used for an example in T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Set

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp)
open QuaternionAction QuaternionAction.Specialization
open BorelCyclicDegrees (H)

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))
  {X : Type} [TopologicalSpace X] [MulAction G X] (x : fixedSpace e X)

/-- The restriction to the centre at a point `x ∈ X^C`. -/
def pointRestriction (n : ℕ) : H 2 (Base G X) n →ₗ[ZMod 2] Coh (Cg 2) n :=
  (TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (TopCat.ofHom (pointInclusion (centralHom e) x.1 x.2)) n).hom

omit [Finite G] in
/-- The map `BC → EG ×_G X` lies over the map `BC → BG`. -/
theorem borelBaseProj_pointInclusion (ι : Cg 2 →* G) (x : X) (hx : ∀ a : Cg 2, ι a • x = x) :
    (borelBaseProj G X).comp (pointInclusion ι x hx) = ι.classifyingSpaceMap := by
  refine ContinuousMap.ext fun y ↦ ?_
  obtain ⟨y, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj (Cg 2)).surjective y
  refine (congrArg (borelBaseProj G X) (pointInclusion_mk ι x hx y)).trans ?_
  exact (borelBaseProj_mk _ x).trans (ι.classifyingSpaceMap_proj y).symm

/-- The restriction at a point of a product with a class of `BG`. -/
theorem pointRestriction_action {a b c : ℕ} (h : a + b = c) (u : Coh G a) (y : H 2 (Base G X) b) :
    pointRestriction e x c (action G X u b c h y) =
      cup (Cg 2) a b c h (resCenter e a u) (pointRestriction e x b y) := by
  refine (TopCat.singularCup_naturality ..).symm.trans ?_
  refine congrArg (fun z ↦ cup (Cg 2) a b c h z (pointRestriction e x b y)) ?_
  refine (Volovikov.singularCohomologyMap_ofHom_comp_apply _ _ _ _).symm.trans ?_
  have key : ∀ f : C(classifyingSpace (Cg 2), classifyingSpace G),
      f = (centralHom e).classifyingSpaceMap →
      TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2) (TopCat.ofHom f) a u =
        resCenter e a u := by
    rintro _ rfl
    rfl
  exact key _ (borelBaseProj_pointInclusion (centralHom e) x.1 x.2)

variable {x} {w : H 2 (Base G X) 1} (hw : pointRestriction e x 1 w ≠ 0)

include hw

/-- If a class of degree one does not vanish at `x`, there are classes in every degree that do not
vanish at `x`. -/
theorem exists_pointRestriction_ne_zero_degree (n : ℕ) :
    ∃ y : H 2 (Base G X) n, pointRestriction e x n y ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨cohomologyOne (K := ZMod 2) (X := Base G X), ?_⟩
    have h : pointRestriction e x 0 (cohomologyOne (K := ZMod 2) (X := Base G X)) =
        (BG (Cg 2)).singularCohomologyZeroOne := singularCohomologyMap_singularCohomologyZeroOne _
    rw [h]
    exact Volovikov.singularCohomologyZeroOne_ne_zero (F := ZMod 2) (X := BG (Cg 2))
      (classifyingSpaceBasepoint (Cg 2))
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨(Base G X).singularCup (ZMod 2) (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom 1 n (n + 1)
      (add_comm 1 n) w y, fun h ↦ hy ?_⟩
    refine injective_cup_order_two (add_comm 1 n) hw (Eq.trans ?_ (map_zero _).symm)
    exact (TopCat.singularCup_naturality ..).trans h

variable {s : DegreeFour G} (η : Evaluation G s)

/-- **Nonzero parts of the extension of scalars**: if a class of degree one does not vanish at a
point of `X^C`, the extension of scalars `H*_G(X; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η` is not zero in any
degree modulo four. -/
theorem specializedGrade_ne_zero (d : ZMod 4) :
    ∃ z ∈ LinearMap.range (specializedGrade G η X d), z ≠ 0 := by
  let κ (n : ℕ) : Coh (Cg 2) n ≃ₗ[ZMod 2] ZMod 2 := LinearEquiv.ofFinrankEq _ _
    ((CyclicCohomologyRing.finrank_coh 2 n).trans (Module.finrank_self _).symm)
  let f (n : ℕ) : H 2 (Base G X) n →ₗ[ZMod 2] ZMod 2 :=
    (κ n).toLinearMap.comp (pointRestriction e x n)
  obtain ⟨t, ht, ht'⟩ := exists_periodicClass e
  have h01 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have hf (a b c : ℕ) (h : a + b = c) (u : Coh G a) (y : H 2 (Base G X) b) :
      f c (action G X u b c h y) = η.value a u • f b y := by
    refine h01 _ _ ?_
    change κ c (pointRestriction e x c _) = 0 ↔ η.value a u * κ b (pointRestriction e x b y) = 0
    rw [pointRestriction_action, mul_eq_zero, LinearEquiv.map_eq_zero_iff,
      LinearEquiv.map_eq_zero_iff]
    by_cases ha : 4 ∣ a
    · constructor
      · intro h0
        by_cases hu : u = 0
        · exact .inl (by rw [hu, map_zero])
        · refine .inr (injective_cup_order_two h (fun h1 ↦ hu ?_) (h0.trans (map_zero _).symm))
          exact resCenter_injective e ht ht' ha h1
      · rintro (h0 | h0)
        · rw [η.eq_zero_of_value_eq_zero e ha h0, map_zero, map_zero, LinearMap.zero_apply]
        · rw [h0, map_zero]
    · have h1 : resCenter e a u = 0 := restrict_center_eq_zero e ha u
      rw [h1, map_zero, LinearMap.zero_apply]
      exact iff_of_true rfl (.inl (η.off ha u))
  obtain ⟨y, hy⟩ := exists_pointRestriction_ne_zero_degree e hw d.val
  refine ⟨Specialization.specialize G η _ d.val y,
    ⟨Specialization.specialize G η _ d.val y, ?_⟩, fun h0 ↦ ?_⟩
  · rw [specializedGrade_apply, gradeCoeff, ite_eq_left (ZMod.natCast_zmod_val d), one_smul]
  · have h1 := liftSpecialized_apply G η _ f hf d.val y
    rw [h0, map_zero] at h1
    exact hy ((LinearEquiv.map_eq_zero_iff (κ d.val)).1 h1.symm)

end TopComb.FixedPointModules
