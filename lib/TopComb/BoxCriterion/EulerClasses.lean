module

public import TopComb.BoxCriterion.AssociatedSpaces
public import TopComb.BoxCriterion.FreeJoins
public import TopComb.BoxCriterion.RepresentationSpheres
public import TopComb.BoxCriterion.SingularClasses
public import TopComb.Cech.CircleProduct
public import TopComb.ConfigurationIndex.FreeOrbitVanishing
public import TopComb.EquivariantRetracts.Products

/-!
# Classes of an orbit space that vanish on a sphere bundle

Let `G` be a finite elementary abelian `p`-group, let `E` be a highly connected compact free
`G`-space, and let `Y` be a compact `G`-space without fixed points that has the cohomology of the
sphere of dimension `n`. By the theorem of Volovikov a nonzero class of the classifying space in the
degree `n + 1` vanishes on the Borel construction of `Y`. This gives a nonzero class of `E/G` in
this degree that vanishes on `E ×_G Y`, in Čech cohomology. For the sphere of an orthogonal
representation without fixed vectors this class plays the role of the Euler class in Lemma 3.3 of
arXiv:2610.32086.

## Main results

* `TopComb.BoxCriterion.exists_class_vanishing_on_cohomologySphere`: the case of a cohomology
  sphere;
* `TopComb.BoxCriterion.exists_class_vanishing_on_unitSphere`: the case of a representation.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory Topology MulAction TopComb.Cech Module
open TopComb.BorelCech hiding cohomology

namespace TopComb.BoxCriterion

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {E : Type} [TopologicalSpace E]
  [MulAction G E] [ContinuousConstSMul G E] [T2Space E]

section CohomologySphere

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] [T2Space Y]
  [CompactSpace Y]

/-- **Classes of the orbit space that vanish on a cohomology sphere.** Let the elementary abelian
`p`-group `G` act on the cohomology `n`-sphere `Y` without fixed points, and let `E` be an
`n`-connected free `G`-space. Then there is a nonzero class in `Ȟ^{n+1}(E/G; 𝔽_p)` whose inverse
image in `Ȟ^{n+1}(E ×_G Y; 𝔽_p)` is zero. -/
theorem exists_class_vanishing_on_cohomologySphere (hcomm : ∀ g h : G, g * h = h * g)
    (hexp : ∀ g : G, g ^ p = 1) (hE : IsENR E) (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
    {n : ℕ} (hconn : TopologicalSpace.IsConnBelow (n + 1) E) (hY : IsENR Y)
    (hfix : ∀ y : Y, ∃ g : G, g • y ≠ y) (hYn : Volovikov.IsCohomologySphere (ZMod p) Y n) :
    ∃ c : cohomology PUnit.{1} (orbitRel.Quotient G E) ∅ (Smith.fieldCoeff.{0, 0} (ZMod p)) (n + 1),
      c ≠ 0 ∧ (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} (ZMod p)) (n + 1)
        (toBase G E Y).continuous (punit_equivariant _) (empty_subset _)).hom c = 0 := by
  have hfreeY : ∀ (g : G) (z : E × Y), g • z = z → g = 1 := fun g z h =>
    hfree g z.1 (congrArg Prod.fst h)
  have h₁ : IsFreeAction G E := fun g x h => hfree g x h
  have h₂ : IsFreeAction G (E × Y) := fun g x h => hfreeY g x h
  obtain ⟨a, ha, haY⟩ := Volovikov.exists_borelPull_eq_zero_of_cohomologySphere (p := p) hcomm hexp
    finitistic_of_compactSpace hfix hYn
  let π₁ : EquivariantMap G (E × Y) E := ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩
  let π₂ : EquivariantMap G (E × Y) Y := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ := (bijective_borelCohomology_of_quotientCovering
    h₁.isQuotientCoveringMap_of_finite (ZMod p) (n + 1)).2 (Volovikov.borelPull p G E (n + 1) a)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact ha (Volovikov.injective_borelBaseProj_singularCohomologyMap hconn (ZMod p)
      (hs.symm.trans (map_zero _).symm))
  refine exists_cech_class_of_singular_class (ZMod p)
    (ConfigurationIndex.isENR_orbitSpace_of_free (hE.prod hY) hfreeY)
    (ConfigurationIndex.isENR_orbitSpace_of_free hE hfree) (toBase G E Y) hs0 ?_
  refine (bijective_borelCohomology_of_quotientCovering h₂.isQuotientCoveringMap_of_finite
    (ZMod p) (n + 1)).1 (Eq.trans ?_ (map_zero _).symm)
  have hc {X₁ X₂ X₃ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
      (f : C(X₁, X₂)) (g : C(X₂, X₃)) (x : Volovikov.fieldCohomology (ZMod p) X₃ (n + 1)) :
      TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
        (M := ModuleCat.of (ZMod p) (ZMod p)) (TopCat.ofHom f) (n + 1)
        (TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
          (M := ModuleCat.of (ZMod p) (ZMod p)) (TopCat.ofHom g) (n + 1) x) =
      TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
        (M := ModuleCat.of (ZMod p) (ZMod p)) (TopCat.ofHom (g.comp f)) (n + 1) x := by
    rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]; rfl
  have e₁ : (toBase G E Y).comp
      (AlgebraicTopology.borelQuotientProj h₂.isQuotientCoveringMap_of_finite) =
      (AlgebraicTopology.borelQuotientProj h₁.isQuotientCoveringMap_of_finite).comp
        (AlgebraicTopology.borelMap π₁) := by
    ext z
    obtain ⟨⟨e, x⟩, rfl⟩ := AlgebraicTopology.borelMk_surjective z
    exact (congrArg (toBase G E Y) (AlgebraicTopology.borelQuotientProj_mk
      h₂.isQuotientCoveringMap_of_finite e x)).trans
        ((congrArg _ (AlgebraicTopology.borelMap_mk π₁ e x)).trans
          (AlgebraicTopology.borelQuotientProj_mk h₁.isQuotientCoveringMap_of_finite e _)).symm
  rw [hc, e₁, ← hc, hs]
  refine (hc _ _ a).trans ?_
  rw [AlgebraicTopology.borelBaseProj_comp_borelMap,
    ← AlgebraicTopology.borelBaseProj_comp_borelMap π₂]
  refine (hc _ _ a).symm.trans ?_
  exact (congrArg _ haY).trans (map_zero _)

end CohomologySphere

/-! ### Unit spheres of representations -/

section UnitSphere

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- **Classes of the orbit space that vanish on the sphere of a representation.** Let the elementary
abelian `p`-group `G` act on the Euclidean space `T` of dimension `m` without fixed vectors except
zero, and let `E` be a nonempty `(m - 1)`-connected free `G`-space. Then there is a nonzero class in
`Ȟ^m(E/G; 𝔽_p)` whose inverse image in `Ȟ^m(E ×_G S(T); 𝔽_p)` is zero. -/
theorem exists_class_vanishing_on_unitSphere [FiniteDimensional ℝ T] [Nonempty E]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1) (hE : IsENR E)
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
    (hconn : TopologicalSpace.IsConnBelow (finrank ℝ T) E) (θ : G →* (T ≃ₗᵢ[ℝ] T))
    (hfix : ∀ v, (∀ g, θ g v = v) → v = 0) :
    ∃ c : cohomology PUnit.{1} (orbitRel.Quotient G E) ∅ (Smith.fieldCoeff.{0, 0} (ZMod p))
        (finrank ℝ T), c ≠ 0 ∧
      (Cech.cohomologyMap .rel (Smith.fieldCoeff.{0, 0} (ZMod p)) (finrank ℝ T)
        (toBase G E (RepSphere θ)).continuous (punit_equivariant _) (empty_subset _)).hom c =
          0 := by
  rcases h : finrank ℝ T with _ | n
  · have : Subsingleton T := finrank_zero_iff.1 h
    have : IsEmpty (RepSphere θ) := ⟨fun x => by
      have h := RepSphere.norm_val x
      rw [Subsingleton.elim (RepSphere.val θ x) 0, norm_zero] at h
      exact zero_ne_one h⟩
    have : IsEmpty (AssocSpace G E (RepSphere θ)) :=
      ⟨fun q => Quotient.inductionOn q fun y => isEmptyElim y.2⟩
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
      (∅ : Set (AssocSpace G E (RepSphere θ))) .rel (Smith.fieldCoeff.{0, 0} (ZMod p)) 0
    have : Nonempty (orbitRel.Quotient G E) := ‹Nonempty E›.map (Quotient.mk _)
    have hm := (ModuleCat.mono_iff_injective _).1 (mono_pointCohomologyMap
      (orbitRel.Quotient G E) (Smith.fieldCoeff.{0, 0} (ZMod p)) 0)
    refine ⟨pointCohomologyMap _ _ 0 ((pointEquiv (Smith.fieldCoeff.{0, 0} (ZMod p))).symm
      (ULift.up 1)), fun h0 => ?_, Subsingleton.elim _ _⟩
    have h1 := hm (h0.trans (map_zero _).symm)
    rw [LinearEquiv.symm_apply_eq, map_zero] at h1
    exact one_ne_zero (congrArg ULift.down h1)
  · refine exists_class_vanishing_on_cohomologySphere hcomm hexp hE hfree (h ▸ hconn)
      (RepSphere.isENR (by omega)) (fun y => ?_) (RepSphere.isCohomologySphere (ZMod p) h)
    by_contra! H
    have h0 := hfix (RepSphere.val θ y) fun g => congrArg (RepSphere.val θ) (H g)
    have h1 := RepSphere.norm_val y
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1

end UnitSphere

end TopComb.BoxCriterion
