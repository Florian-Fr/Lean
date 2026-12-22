module

public import TopComb.Algebra.CategoryModules.EISplitting

/-!
# Irreducible arrows and restriction of a representable

T. tom Dieck, *Transformation Groups*, I.11.C, (11.35)–(11.36). The singular part at `x`
is supported on the arrows factoring through the image of a noninvertible arrow out of `x`.
Thus the quotient has the remaining arrows as a basis, with its two automorphism actions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] {Λ : Type u} [SmallCategory Λ]
  (F : Γ ⥤ Λ) (x : Γ) (y : Λ)

/-- **(11.35)** An arrow out of `F x` is irreducible if every factorization through `F f`
starts with an isomorphism `f` in the source. -/
def irreducibleArrows : Set (F.obj x ⟶ y) :=
  {u | ∀ (z : Γ) (f : x ⟶ z) (g : F.obj z ⟶ y), F.map f ≫ g = u → IsIso f}

/-- The orbit equivalence relation for precomposition by automorphisms of `x`. -/
def irreducibleOrbit : Setoid (irreducibleArrows F x y) where
  r u v := ∃ a : x ≅ x, F.map a.hom ≫ u.val = v.val
  iseqv := by
    constructor
    · exact fun u => ⟨Iso.refl x, by simp⟩
    · rintro u v ⟨a, h⟩
      exact ⟨a.symm, by rw [← h]; simp⟩
    · rintro u v w ⟨a, h⟩ ⟨b, e⟩
      exact ⟨b ≪≫ a, by rw [← e, ← h]; simp⟩

/-- **(11.35)** The index is the number of orbits, retaining infinite cardinalities. -/
def irreducibleIndex : Cardinal.{u} := Cardinal.mk (Quotient (irreducibleOrbit F x y))

section Quotient

variable (R)

/-- The projection onto the irreducible basis elements. -/
def irreducibleProjection :
    ((F.obj x ⟶ y) →₀ R) →ₗ[R] (irreducibleArrows F x y →₀ R) :=
  Finsupp.lsubtypeDomain _

theorem irreducibleProjection_single (u : irreducibleArrows F x y) (r : R) :
    irreducibleProjection R F x y (Finsupp.single u.val r) = Finsupp.single u r := by
  classical
  ext v
  change (Finsupp.single u.val r) v.val = (Finsupp.single u r) v
  simp [Finsupp.single_apply, Subtype.val_inj]

theorem irreducibleProjection_surjective :
    Function.Surjective (irreducibleProjection R F x y) := by
  intro m
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | single u r => exact ⟨_, irreducibleProjection_single R F x y u r⟩

theorem singularPart_restriction_freeYoneda :
    singularPart ((restrictionFunctor R F).obj (freeYoneda R y)) x =
      LinearMap.ker (irreducibleProjection R F x y) := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, f, hf, n, rfl⟩
    apply LinearMap.mem_ker.2
    ext u
    change Finsupp.mapDomain (fun g => F.map f ≫ g) n u.val = 0
    by_contra hn
    obtain ⟨g, _, hg⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
      (Finsupp.mem_support_iff.2 hn))
    exact hf (u.property z f g hg)
  · intro m hm
    have hz : irreducibleProjection R F x y m = 0 := LinearMap.mem_ker.1 hm
    have hs : m ∈ Finsupp.supported R R (irreducibleArrows F x y)ᶜ := by
      rw [Finsupp.mem_supported]
      intro u hu hi
      exact Finsupp.mem_support_iff.mp hu (DFunLike.congr_fun hz ⟨u, hi⟩)
    apply (show Finsupp.supported R R (irreducibleArrows F x y)ᶜ ≤
        singularPart ((restrictionFunctor R F).obj (freeYoneda R y)) x from ?_) hs
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    change ¬ ∀ (z : Γ) (f : x ⟶ z) (g : F.obj z ⟶ y), F.map f ≫ g = u → IsIso f at hu
    push Not at hu
    obtain ⟨z, f, g, rfl, hf⟩ := hu
    have h := map_mem_singularPart ((restrictionFunctor R F).obj (freeYoneda R y)) f hf
      (Finsupp.single g 1)
    change Finsupp.lmapDomain R R (fun g => F.map f ≫ g) (Finsupp.single g 1) ∈ _ at h
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
    exact h

/-- The underlying linear equivalence of **(11.36)**. -/
def irreducibleEquiv :
    (((restrictionFunctor R F).obj (freeYoneda R y)).obj (op x) ⧸
      singularPart ((restrictionFunctor R F).obj (freeYoneda R y)) x) ≃ₗ[R]
        (irreducibleArrows F x y →₀ R) :=
  (Submodule.quotEquivOfEq _ _ (singularPart_restriction_freeYoneda R F x y)).trans
    (LinearMap.quotKerEquivOfSurjective _ (irreducibleProjection_surjective R F x y))

theorem irreducibleEquiv_symm_single (u : irreducibleArrows F x y) (r : R) :
    (irreducibleEquiv R F x y).symm (Finsupp.single u r) =
      Submodule.Quotient.mk (Finsupp.single u.val r) := by
  apply (irreducibleEquiv R F x y).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (irreducibleProjection_single R F x y u r).symm

end Quotient

section Actions

variable [IsEICategory Γ] [IsEICategory Λ]

/-- Precomposition by a source endomorphism preserves irreducibility. -/
def irrPre (a : x ⟶ x) (u : irreducibleArrows F x y) : irreducibleArrows F x y :=
  ⟨F.map a ≫ u.val, fun z f g h => by
    have := IsEICategory.isIso_of_endo a
    have := u.property z (inv a ≫ f) g (by rw [F.map_comp, Category.assoc, h]; simp)
    have : IsIso (a ≫ inv a ≫ f) := inferInstance
    simpa using this⟩

/-- Postcomposition by a target endomorphism preserves irreducibility. -/
def irrPost (b : y ⟶ y) (u : irreducibleArrows F x y) : irreducibleArrows F x y :=
  ⟨u.val ≫ b, fun z f g h => by
    have := IsEICategory.isIso_of_endo b
    exact u.property z f (g ≫ inv b) (by rw [← Category.assoc, h]; simp)⟩

variable (R)

/-- Free right module on irreducible arrows, with the action by precomposition. -/
def irreducibleModule : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj _ := ModuleCat.of R (irreducibleArrows F x y →₀ R)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain R R (irrPre F x y f.unop.hom))
  map_id _ := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp [irrPre]
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    simp [irrPre]

/-- The `R[y]`–`R[x]` bimodule on irreducible arrows. -/
def irreducibleBimodule : PointCat y ⥤ (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj _ := irreducibleModule R F x y
  map b :=
    { app := fun _ => ModuleCat.ofHom (Finsupp.lmapDomain R R (irrPost F x y b.hom))
      naturality := fun _ _ f => by
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
        change Finsupp.lmapDomain R R (irrPost F x y b.hom)
          (Finsupp.lmapDomain R R (irrPre F x y f.unop.hom) (Finsupp.single u 1)) =
          Finsupp.lmapDomain R R (irrPre F x y f.unop.hom)
            (Finsupp.lmapDomain R R (irrPost F x y b.hom) (Finsupp.single u 1))
        simp [irrPre, irrPost] }
  map_id _ := by
    ext z : 2
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    change Finsupp.lmapDomain R R (irrPost F x y (𝟙 y)) (Finsupp.single u 1) = Finsupp.single u 1
    simp [irrPost]
  map_comp a b := by
    ext z : 2
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
    change Finsupp.lmapDomain R R (irrPost F x y (a.hom ≫ b.hom)) (Finsupp.single u 1) =
      Finsupp.lmapDomain R R (irrPost F x y b.hom)
        (Finsupp.lmapDomain R R (irrPost F x y a.hom) (Finsupp.single u 1))
    simp [irrPost]

/-- Compatibility with the right `R[x]` action. -/
def irreducibleModuleIso :
    irreducibleModule R F x y ≅
      (splitting R x).obj ((restrictionFunctor R F).obj (freeYoneda R y)) :=
  NatIso.ofComponents (fun _ => (irreducibleEquiv R F x y).symm.toModuleIso)
    fun {_ _} f => by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
      change (irreducibleEquiv R F x y).symm
        (Finsupp.lmapDomain R R (irrPre F x y f.unop.hom) (Finsupp.single u 1)) =
          (splittingObj ((restrictionFunctor R F).obj (freeYoneda R y)) x).map f
            ((irreducibleEquiv R F x y).symm (Finsupp.single u 1))
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, irreducibleEquiv_symm_single,
        irreducibleEquiv_symm_single, splittingObj_map_mk]
      change _ = Submodule.Quotient.mk
        (Finsupp.lmapDomain R R (fun h => F.map f.unop.hom ≫ h) (Finsupp.single u.val 1))
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl

/-- **(11.36)** Splitting the restriction of `R Hom(?, y)` leaves exactly the irreducible
arrows, equivariantly for the two automorphism actions. -/
def splittingRestrictionYonedaIso :
    indBimodule R (pointInclusion y) ⋙ restrictionFunctor R F ⋙ splitting R x ≅
      irreducibleBimodule R F x y :=
  (NatIso.ofComponents (fun _ => irreducibleModuleIso R F x y)
    fun {_ _} b => by
      ext z : 2
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun u => LinearMap.ext_ring ?_
      change (irreducibleEquiv R F x y).symm
        (Finsupp.lmapDomain R R (irrPost F x y b.hom) (Finsupp.single u 1)) =
          (((splitting R x).map ((restrictionFunctor R F).map
            ((freeYonedaFunctor R Λ).map b.hom))).app z)
              ((irreducibleEquiv R F x y).symm (Finsupp.single u 1))
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, irreducibleEquiv_symm_single,
        irreducibleEquiv_symm_single]
      change _ = Submodule.Quotient.mk
        (Finsupp.lmapDomain R R (fun h => h ≫ b.hom) (Finsupp.single u.val 1))
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl).symm

end Actions

end TopComb
