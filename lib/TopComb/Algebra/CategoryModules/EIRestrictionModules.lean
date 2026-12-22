module

public import TopComb.Algebra.CategoryModules.EIRestriction
public import TopComb.Algebra.CategoryModules.EIKOne
public import TopComb.Algebra.CategoryModules.EIKZero
public import Mathlib.Data.Fintype.Sigma

/-!
# Linearization of the restricted basis

The canonical factorization map on actual arrows induces the direct sum isomorphism of
(11.39). Over a nontrivial ring its being an isomorphism also detects the set-level
factorization criterion. Restriction preserves free modules, finite generation and projectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {ι : Type u}

section Basis

variable (v : ι → Γ)

variable (R) in
/-- The free module on a family of objects, in the explicit finitely supported model. -/
abbrev familyModule : Γᵒᵖ ⥤ ModuleCat.{u} R where
  obj z := ModuleCat.of R ((Σ i, z.unop ⟶ v i) →₀ R)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain R R fun i => ⟨i.1, g.unop ≫ i.2⟩)
  map_id _ := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    simp
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    simp

variable (R) in
/-- The inclusion of a single basis summand. -/
def familyInclusion (i : ι) : freeYoneda R (v i) ⟶ familyModule R v where
  app z := ModuleCat.ofHom (Finsupp.lmapDomain R R (fun g : z.unop ⟶ v i =>
    (⟨i, g⟩ : Σ j, z.unop ⟶ v j)))
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
    simp [familyModule, freeYoneda]

/-- Descent from the direct sum model. -/
def familyDesc {N : Γᵒᵖ ⥤ ModuleCat.{u} R} (f : ∀ i, freeYoneda R (v i) ⟶ N) :
    familyModule R v ⟶ N where
  app z := ModuleCat.ofHom (Finsupp.lift (N.obj z) R _ fun p =>
    (f p.1).app z (Finsupp.single p.2 1))
  naturality z w g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have h := ConcreteCategory.congr_hom ((f p.1).naturality g) (Finsupp.single p.2 1)
    simpa [familyModule, freeYoneda] using h

@[reassoc (attr := simp)]
theorem familyInclusion_desc {N : Γᵒᵖ ⥤ ModuleCat.{u} R}
    (f : ∀ i, freeYoneda R (v i) ⟶ N) (i : ι) :
    familyInclusion R v i ≫ familyDesc v f = f i := by
  apply freeYoneda_hom_ext
  simp [familyInclusion, familyDesc]

theorem family_hom_ext {N : Γᵒᵖ ⥤ ModuleCat.{u} R} {f g : familyModule R v ⟶ N}
    (h : ∀ i, familyInclusion R v i ≫ f = familyInclusion R v i ≫ g) : f = g := by
  ext z : 2
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (h p.1) z) (Finsupp.single p.2 1)
  simpa [familyInclusion] using e

variable (R) in
/-- The explicit free module is the coproduct of the representables. -/
def familySumIso : familyModule R v ≅ ∐ (fun i => freeYoneda R (v i)) where
  hom := familyDesc v (Sigma.ι _)
  inv := Sigma.desc (familyInclusion R v)
  hom_inv_id := family_hom_ext v fun i => by simp
  inv_hom_id := Sigma.hom_ext _ _ fun i => by simp

variable (R) (F : Γ ⥤ Λ) (y : Λ)

/-- The linearized evaluation map of an arrow family into a restricted representable. -/
def restrictionEvaluation (a : ∀ i, F.obj (v i) ⟶ y) :
    familyModule R v ⟶ (restrictionFunctor R F).obj (freeYoneda R y) where
  app z := ModuleCat.ofHom (Finsupp.lmapDomain R R (restrictionBasisMap F y v a z.unop))
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [familyModule, restrictionFunctor, freeYoneda, restrictionBasisMap]

theorem restrictionEvaluation_isIso (a : ∀ i, F.obj (v i) ⟶ y)
    (h : ∀ z, Function.Bijective (restrictionBasisMap F y v a z)) :
    IsIso (restrictionEvaluation R v F y a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro z
  let f := (restrictionEvaluation R v F y a).app z
  have : Mono f := (ModuleCat.mono_iff_injective _).2 (Finsupp.mapDomain_injective (h z.unop).1)
  have : Epi f := (ModuleCat.epi_iff_surjective _).2 (Finsupp.mapDomain_surjective (h z.unop).2)
  exact isIso_of_mono_of_epi f

theorem restrictionEvaluation_iff [Nontrivial R] (a : ∀ i, F.obj (v i) ⟶ y) :
    IsIso (restrictionEvaluation R v F y a) ↔
      ∀ z, Function.Bijective (restrictionBasisMap F y v a z) := by
  classical
  refine ⟨fun h z => ?_, restrictionEvaluation_isIso R v F y a⟩
  let b := restrictionBasisMap F y v a z
  let f := (restrictionEvaluation R v F y a).app (op z)
  constructor
  · intro i j hij
    have he : Finsupp.single i (1 : R) = Finsupp.single j 1 := by
      apply (ModuleCat.mono_iff_injective f).1 (by unfold f; infer_instance)
      change Finsupp.mapDomain b _ = Finsupp.mapDomain b _
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, show b i = b j from hij]
    by_contra hn
    have e := DFunLike.congr_fun he i
    simp [Ne.symm hn] at e
  · intro g
    obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective f).1 (by unfold f; infer_instance)
      (Finsupp.single g 1)
    have hg : g ∈ (Finsupp.mapDomain b m).support := by
      change g ∈ (f m : (F.obj z ⟶ y) →₀ R).support
      rw [hm]
      simp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
    exact ⟨i, hi⟩

end Basis

variable {F : Γ ⥤ Λ}

variable (R) in
/-- **(11.39)(i)** The based version of the restriction criterion. A restricted representable
has a finite basis of arrows precisely when its evaluation map is an isomorphism for some
finite family of arrows. -/
theorem kAdmissible_iff_evaluation [Nontrivial R] [IsEICategory Γ] :
    KAdmissible F ↔ ∀ y : Λ, ∃ (ι : Type u) (v : ι → Γ) (a : ∀ i, F.obj (v i) ⟶ y),
      Finite ι ∧ IsIso (restrictionEvaluation R v F y a) := by
  simp only [kAdmissible_iff_restrictionBasis, HasRestrictionBasis, restrictionEvaluation_iff]

variable (R) in
/-- **(11.39)(ii)** The copies at each object are indexed by the irreducible orbits. -/
def KAdmissible.restrictionIso (h : KAdmissible F) (y : Λ) (v : ι → Γ)
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ x : Γ, ∃ i, Nonempty (v i ≅ x)) :
    (restrictionFunctor R F).obj (freeYoneda R y) ≅
      ∐ (fun i : irrIndices F y v => freeYoneda R (v i.1)) := by
  have he := restrictionEvaluation_isIso R _ F y _ (h.basis_bijective y v hv sv)
  exact (asIso (restrictionEvaluation R (fun i : irrIndices F y v => v i.1) F y
    (fun i => i.2.out.val))).symm ≪≫ familySumIso R _

section Preservation

variable {Y : Λᵒᵖ ⥤ ModuleCat.{u} R}

omit [SmallCategory Γ] in
private theorem summand_univ {s : Set Λ} (h : IsFreeSummandIn s Y) :
    IsFreeSummandIn Set.univ Y := by
  rcases h with hz | ⟨y, _, e⟩
  · exact Or.inl hz
  · exact Or.inr ⟨y, Set.mem_univ _, e⟩

namespace KAdmissible

variable (h : KAdmissible F)
include h

theorem restricted_summand (hY : IsFreeSummandIn Set.univ Y) :
    ∃ (κ : Type u) (G : κ → Γᵒᵖ ⥤ ModuleCat.{u} R), Finite κ ∧
      (∀ j, IsFreeSummandIn Set.univ (G j)) ∧
      Nonempty ((restrictionFunctor R F).obj Y ≅ ∐ G) := by
  let U := restrictionFunctor R F
  rcases hY with hz | ⟨y, _, ⟨e⟩⟩
  · let G := fun _ : PUnit.{u + 1} => U.obj Y
    have hg : IsZero (U.obj Y) := (Functor.isZero_iff _).2 fun z => (Functor.isZero_iff _).1 hz _
    have hg' : IsZero (∐ G) := (IsZero.iff_id_eq_zero _).2
      (Sigma.hom_ext _ _ fun _ => hg.eq_of_src _ _)
    exact ⟨_, G, inferInstance, fun _ => Or.inl hg, ⟨hg.iso hg'⟩⟩
  · obtain ⟨κ, p, a, hκ, ha⟩ := h.hasRestrictionBasis y
    have := restrictionEvaluation_isIso R p F y a ha
    exact ⟨κ, fun i => freeYoneda R (p i), hκ,
      fun i => Or.inr ⟨p i, Set.mem_univ _, ⟨Iso.refl _⟩⟩,
      ⟨U.mapIso e ≪≫ (asIso (restrictionEvaluation R p F y a)).symm ≪≫ familySumIso R p⟩⟩

theorem restriction_free (hY : IsFreeCategoryModule Y) :
    IsFreeCategoryModule ((restrictionFunctor R F).obj Y) := by
  obtain ⟨ι, G, hG, ⟨e⟩⟩ := hY
  let U := restrictionFunctor R F
  choose κ D _ hd he using fun i => h.restricted_summand (hG i)
  exact ⟨Σ i, κ i, fun p => D p.1 p.2, fun p => hd p.1 p.2,
    ⟨U.mapIso e ≪≫ PreservesCoproduct.iso U G ≪≫ Limits.Sigma.mapIso (fun i => (he i).some) ≪≫
      sigmaSigmaIso κ D⟩⟩

theorem restriction_finitelyGenerated (hY : IsFinitelyGeneratedCategoryModule Y) :
    IsFinitelyGeneratedCategoryModule ((restrictionFunctor R F).obj Y) := by
  obtain ⟨ι, G, hι, hG, p, hp⟩ := hY
  let U := restrictionFunctor R F
  choose κ D hκ hd he using fun i => h.restricted_summand (hG i)
  let := Fintype.ofFinite ι
  let : ∀ i, Fintype (κ i) := fun i => Fintype.ofFinite (κ i)
  have hp' : Epi (U.map p) :=
    (NatTrans.epi_iff_epi_app _).2 fun _ => (NatTrans.epi_iff_epi_app p).1 hp _
  let e := PreservesCoproduct.iso U G ≪≫ Limits.Sigma.mapIso (fun i => (he i).some) ≪≫
    sigmaSigmaIso κ D
  exact ⟨Σ i, κ i, fun t => D t.1 t.2, inferInstance, fun t => hd t.1 t.2,
    e.inv ≫ U.map p, inferInstance⟩

theorem restriction_projective (hY : Projective Y) :
    Projective ((restrictionFunctor R F).obj Y) := by
  obtain ⟨ι, G, hG, p, hp⟩ := generatedIn_support Y
  let U := restrictionFunctor R F
  have hg : IsFreeCategoryModule (∐ G) :=
    ⟨ι, G, fun i => summand_univ (hG i), ⟨Iso.refl _⟩⟩
  have := (h.restriction_free hg).projective
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 Y) p
  constructor
  intro E X f e he
  obtain ⟨g, hg⟩ := Projective.factors (U.map p ≫ f) e
  exact ⟨U.map s ≫ g, by rw [Category.assoc, hg, ← Category.assoc, ← U.map_comp, hs,
    U.map_id, Category.id_comp]⟩

end KAdmissible

end Preservation

end TopComb
