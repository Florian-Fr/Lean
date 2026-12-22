module

public import TopComb.Algebra.CategoryModules.EIRestrictionWhitehead

/-!
# Automorphisms of the irreducible basis

At each point the restricted representable splits into a free right module on the orbits.
Postcomposition by a target automorphism permutes the orbit representatives up to source
automorphisms. This supplies the Whitehead relation required for restriction on K-groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

open BasisSum

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ} [IsEICategory Γ]
  (x : Γ) (y : Λ)

namespace KAdmissible

variable (h : KAdmissible F)

/-- A basis of the irreducible arrows at a fixed source object. -/
def orbitEquiv :
    (Σ _ : Quotient (irreducibleOrbit F x y), pointObj x ⟶ pointObj x) ≃
      irreducibleArrows F x y :=
  (show (Σ _ : Quotient (irreducibleOrbit F x y), pointObj x ⟶ pointObj x) ≃
      Quotient (irreducibleOrbit F x y) × (x ⟶ x) from
    ⟨fun p => (p.1, p.2.hom), fun p => ⟨p.1, InducedCategory.homMk p.2⟩,
      fun _ => rfl, fun _ => rfl⟩).trans (Equiv.ofBijective _ (h.orbit_bijective x y))

variable (R) in
/-- The linearized basis, with the precomposition action. -/
def orbitFamilyIso :
    familyModule R (fun _ : Quotient (irreducibleOrbit F x y) => pointObj x) ≅
      irreducibleModule R F x y :=
  NatIso.ofComponents (fun _ => (Finsupp.domLCongr (R := R) (M := R)
      (orbitEquiv x y h)).toModuleIso) fun {_ _} f => by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    change Finsupp.domLCongr (R := R) (M := R) (orbitEquiv x y h)
        (Finsupp.lmapDomain R R (fun j => ⟨j.1, f.unop ≫ j.2⟩) (Finsupp.single p 1)) =
      Finsupp.lmapDomain R R (irrPre F x y f.unop.hom)
        (Finsupp.domLCongr (R := R) (M := R) (orbitEquiv x y h) (Finsupp.single p 1))
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.domLCongr_single,
      Finsupp.domLCongr_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    exact Subtype.ext (by
      change F.map (f.unop.hom ≫ p.2.hom) ≫ p.1.out.val =
        F.map f.unop.hom ≫ F.map p.2.hom ≫ p.1.out.val
      simp)

variable (R) in
/-- The geometric free basis gives the finite free module required by (11.38). -/
def orbitSumIso :
    copies (freeYoneda R (pointObj x)) (Quotient (irreducibleOrbit F x y)) ≅
      irreducibleModule R F x y :=
  (familySumIso R _).symm ≪≫ orbitFamilyIso R x y h

include h in
variable (R) in
theorem irreducibleModule_finite_free :
    IsFinitelyGeneratedCategoryModule (irreducibleModule R F x y) ∧
    IsFreeCategoryModule (irreducibleModule R F x y) := by
  have := h.finite_orbits x y
  let I := Quotient (irreducibleOrbit F x y)
  let G := fun _ : I => freeYoneda R (pointObj x)
  have hG : ∀ i, IsFreeSummandIn Set.univ (G i) := fun _ =>
    Or.inr ⟨pointObj x, Set.mem_univ _, ⟨Iso.refl _⟩⟩
  let e := orbitSumIso R x y h
  exact ⟨⟨I, G, inferInstance, hG, e.hom, epi_of_epi_fac e.inv_hom_id⟩,
    ⟨I, G, hG, ⟨e.symm⟩⟩⟩

variable (R) in
theorem ins_orbitSumIso (i : Quotient (irreducibleOrbit F x y)) :
    ins _ i ≫ (orbitSumIso R x y h).hom =
      familyInclusion R (fun _ => pointObj x) i ≫ (orbitFamilyIso R x y h).hom := by
  unfold orbitSumIso familySumIso
  rw [Iso.trans_hom, Iso.symm_hom]
  exact Sigma.ι_comp_desc_assoc _ _ _

end KAdmissible

variable (F) [IsEICategory Λ]

/-- Postcomposition on irreducible orbits. -/
def postOrbit (b : y ⟶ y) : Quotient (irreducibleOrbit F x y) →
    Quotient (irreducibleOrbit F x y) :=
  Quotient.map (irrPost F x y b) (by
    rintro u v ⟨e, he⟩
    exact ⟨e, by change F.map e.hom ≫ u.val ≫ b = v.val ≫ b; rw [← Category.assoc, he]⟩)

/-- Postcomposition by a target automorphism permutes irreducible orbits. -/
def postPerm (b : y ≅ y) : Equiv.Perm (Quotient (irreducibleOrbit F x y)) where
  toFun := postOrbit F x y b.hom
  invFun := postOrbit F x y b.inv
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ u =>
      exact congrArg (Quotient.mk _) (show irrPost F x y b.inv (irrPost F x y b.hom u) = u
        from Subtype.ext (by simp [irrPost]))
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ u =>
      exact congrArg (Quotient.mk _) (show irrPost F x y b.hom (irrPost F x y b.inv u) = u
        from Subtype.ext (by simp [irrPost]))

omit [IsEICategory Γ] in
theorem postPerm_representative (b : y ≅ y) (i : Quotient (irreducibleOrbit F x y)) :
    ∃ a : x ≅ x, F.map a.hom ≫ (postPerm F x y b i).out.val = i.out.val ≫ b.hom := by
  have he : Quotient.mk (irreducibleOrbit F x y) (postPerm F x y b i).out =
      Quotient.mk _ (irrPost F x y b.hom i.out) :=
    (postPerm F x y b i).out_eq.trans (congrArg (postPerm F x y b) i.out_eq.symm)
  exact Quotient.exact he

/-- An object automorphism viewed in the full point category. -/
def pointAuto {X : Type u} [SmallCategory X] {z : X} (a : z ≅ z) :
    pointObj z ≅ pointObj z :=
  ⟨InducedCategory.homMk a.hom, InducedCategory.homMk a.inv,
    InducedCategory.hom_ext (by simp), InducedCategory.hom_ext (by simp)⟩

namespace KAdmissible

variable {F} (h : KAdmissible F)

variable (R) in
theorem orbitSumIso_post (b : y ≅ y) (i j : Quotient (irreducibleOrbit F x y))
    (a : x ≅ x) (ha : F.map a.hom ≫ j.out.val = i.out.val ≫ b.hom) :
    ins _ i ≫ (orbitSumIso R x y h).hom ≫ (irreducibleBimodule R F x y).map (pointAuto b).hom =
      (freeYonedaFunctor R (PointCat x)).map (pointAuto a).hom ≫
        ins _ j ≫ (orbitSumIso R x y h).hom := by
  erw [← Category.assoc (ins (freeYoneda R (pointObj x)) i), ins_orbitSumIso, ins_orbitSumIso]
  apply freeYoneda_hom_ext
  let E := Finsupp.domLCongr (R := R) (M := R) (orbitEquiv x y h)
  change Finsupp.lmapDomain R R (irrPost F x y b.hom)
      (E (Finsupp.lmapDomain R R (Sigma.mk i) (Finsupp.single (𝟙 (pointObj x)) 1))) =
    E (Finsupp.lmapDomain R R (Sigma.mk j)
      (Finsupp.lmapDomain R R (fun f => f ≫ (pointAuto a).hom)
        (Finsupp.single (𝟙 (pointObj x)) 1)))
  unfold E
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.domLCongr_single,
    Category.id_comp]
  congr 1
  apply Subtype.ext
  change (F.map (𝟙 x) ≫ i.out.val) ≫ b.hom = F.map a.hom ≫ j.out.val
  simp [ha]

end KAdmissible

namespace EIKGroup

variable {k : EIKKind} {F} (h : KAdmissible F)

private def negIso {C : Type*} [Category* C] [Preadditive C] {X : C} (a : X ≅ X) : X ≅ X :=
  ⟨-a.hom, -a.inv, by simp, by simp⟩

include h in
/-- Vanishing of a signed postcomposition action on the irreducible-arrow module. -/
theorem cls_signed_post (hw : k.isWhitehead) (A : EIKGenerator k R (PointCat x))
    (e : irreducibleModule R F x y ≅ A.obj) (b : y ≅ y)
    (he : e.hom ≫ A.aut.hom = (irreducibleBimodule R F x y).map (pointAuto b).hom ≫ e.hom ∨
      e.hom ≫ A.aut.hom = -((irreducibleBimodule R F x y).map (pointAuto b).hom ≫ e.hom)) :
    cls A = 0 := by
  have := h.finite_orbits x y
  let σ := postPerm F x y b
  choose a ha using postPerm_representative F x y b
  let d := fun i => (freeYonedaFunctor R (PointCat x)).mapIso (pointAuto (a i))
  let E := KAdmissible.orbitSumIso R x y h
  let P := (irreducibleBimodule R F x y).map (pointAuto b).hom
  have hu (i) : ins _ i ≫ E.hom ≫ P = (d i).hom ≫ ins _ (σ i) ≫ E.hom :=
    KAdmissible.orbitSumIso_post R x y h b i _ (a i) (ha i)
  rcases he with he | he
  · refine cls_monomial (pointObj x) hw A (E ≪≫ e) σ d (fun i => ?_) (fun i => ?_)
    · exact ⟨pointObj x, pointAuto (a i), Iso.refl _,
        Or.inl ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
    · erw [Iso.trans_hom, Category.assoc E.hom, he, ← Category.assoc E.hom P,
        ← Category.assoc (ins _ i), hu]
      erw [Category.assoc, Category.assoc]
  · refine cls_monomial (pointObj x) hw A (E ≪≫ e) σ (fun i => negIso (d i))
      (fun i => ?_) (fun i => ?_)
    · refine ⟨pointObj x, pointAuto (a i), Iso.refl _, Or.inr ?_⟩
      change (-(d i).hom) ≫ 𝟙 _ = -(𝟙 _ ≫ (d i).hom)
      rw [Category.comp_id, Category.id_comp]
    · erw [Iso.trans_hom, Category.assoc E.hom, he, Preadditive.comp_neg, Preadditive.comp_neg,
        ← Category.assoc E.hom P, ← Category.assoc (ins _ i), hu]
      simp only [negIso, Preadditive.neg_comp]
      erw [Category.assoc, Category.assoc]

end EIKGroup

end TopComb
