module

public import TopComb.Cohomology.BorelInduction

/-!
# Comparing the quotients of two free actions

Let `f : X → Y` be an equivariant map between spaces with free actions of a discrete group `G`,
with quotient covering maps `q : X → B` and `r : Y → C`, and suppose that `f` is a weak homotopy
equivalence of the underlying spaces. Then the induced map `g : B → C` is an isomorphism in
singular cohomology with coefficients in a field
(`TopComb.PeriodicExtensions.bijective_cohomology_quotients`).

For the proof both quotients are compared with the Borel constructions: the map `X_G → Y_G` is a
map of fibrations over `BG` which is `f` on the fibres
(`TopComb.PeriodicExtensions.isWeakHomotopyEquivalence_borelMap`). This is the statement that
two models of `EG` give the same Borel cohomology, compare T. tom Dieck, *Transformation Groups*
(de Gruyter, 1987), III.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology

namespace TopComb.PeriodicExtensions

variable {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y]

/-- An equivariant map which is a weak homotopy equivalence induces a weak homotopy equivalence
of the Borel constructions. -/
theorem isWeakHomotopyEquivalence_borelMap [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (f : EquivariantMap G X Y) (hf : f.toContinuousMap.IsWeakHomotopyEquivalence) :
    (borelMap f).IsWeakHomotopyEquivalence := by
  have hc := isQuotientCoveringMap_classifyingSpaceProj G
  have sq : CommSq (TopCat.ofHom (borelMap f)) (TopCat.ofHom (borelBaseProj G X))
      (TopCat.ofHom (borelBaseProj G Y)) (𝟙 (TopCat.of (classifyingSpace G))) :=
    ⟨TopCat.ext fun z => borelBaseProj_borelMap f z⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq
    (hc.mem_serreFibrations_balancedProductProj X)
    (hc.mem_serreFibrations_balancedProductProj Y) sq .id fun b => ?_
  obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G b
  let a := hc.balancedProductFiberHomeomorph X e
  let a' := hc.balancedProductFiberHomeomorph Y e
  have h : (sq.fiberMap (classifyingSpaceProj G e)).hom =
      ContinuousMap.comp ⟨a', a'.continuous⟩
        (f.toContinuousMap.comp ⟨a.symm, a.symm.continuous⟩) := by
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := a.surjective z
    refine Subtype.ext ?_
    refine (sq.fiberMap_apply_coe _ _).trans ?_
    refine (congrArg (borelMap f) (hc.balancedProductFiberHomeomorph_apply_coe X e x)).trans ?_
    refine (borelMap_mk f e x).trans ?_
    refine Eq.trans ?_ (hc.balancedProductFiberHomeomorph_apply_coe Y e _).symm
    exact congrArg (fun x => borelMk G e (f x)) (a.symm_apply_apply x).symm
  refine (congrArg ContinuousMap.IsWeakHomotopyEquivalence h).mpr ?_
  exact (a'.toHomotopyEquiv.isWeakHomotopyEquivalence).comp
    (hf.comp a.symm.toHomotopyEquiv.isWeakHomotopyEquivalence)

/-- **Quotients of free actions are compared by the total spaces.** An equivariant weak homotopy
equivalence of free `G`-spaces induces isomorphisms of the cohomology of the quotients with
coefficients in a field. -/
theorem bijective_cohomology_quotients {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    {q : X → B} {r : Y → C} (hq : IsQuotientCoveringMap q G) (hr : IsQuotientCoveringMap r G)
    (f : EquivariantMap G X Y) (hf : f.toContinuousMap.IsWeakHomotopyEquivalence)
    (g : C(B, C)) (hg : ∀ x, g (q x) = r (f x)) (k : Type) [Field k] (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom g) n) := by
  have := hq.toContinuousConstSMul
  have := hr.toContinuousConstSMul
  have h₁ := bijective_borelCohomology_of_quotientCovering hq k n
  have h₂ := bijective_borelCohomology_of_quotientCovering hr k n
  have h₃ := bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence k
    (isWeakHomotopyEquivalence_borelMap f hf) n
  have h₄ := bijective_singularCohomologyMap_comp k h₃ h₂
  have he : (borelQuotientProj hr).comp (borelMap f) = g.comp (borelQuotientProj hq) := by
    ext z
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    change borelQuotientProj hr (borelMap f (borelMk G e x)) =
      g (borelQuotientProj hq (borelMk G e x))
    rw [borelMap_mk, borelQuotientProj_mk, borelQuotientProj_mk, hg]
  rw [he, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp] at h₄
  exact (Function.Bijective.of_comp_iff' h₁ _).mp h₄

end TopComb.PeriodicExtensions
