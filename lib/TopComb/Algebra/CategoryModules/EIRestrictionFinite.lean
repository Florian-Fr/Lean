module

public import TopComb.Algebra.CategoryModules.EIRestrictionConverse
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Fixed-ring detection for finite automorphism groups

For finite automorphism groups, freeness of a finite permutation module forces freeness
of its permutation action over every nontrivial coefficient ring. The augmentation to the
orbit set bounds the number of orbits by the number of free generators. Counting underlying
basis elements then forces every orbit to be regular.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ} {x : Γ} {y : Λ}

private def omitZeroIso {C : Type*} [Category* C] [HasZeroMorphisms C] [HasCoproducts.{u} C]
    {ι : Type u} (D : ι → C) :
    ∐ (fun i : {i // ¬ IsZero (D i)} => D i.val) ≅ ∐ D := by
  classical
  let G := fun i : {i // ¬ IsZero (D i)} => D i.val
  let p : ∀ i, D i ⟶ ∐ G := fun i => if h : ¬ IsZero (D i) then Sigma.ι G ⟨i, h⟩ else 0
  refine ⟨Sigma.desc (f := G) fun i => Sigma.ι D i.val, Sigma.desc p, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id]
    simp [p, i.property, G]
  · apply Sigma.hom_ext
    intro i
    by_cases hi : IsZero (D i)
    · exact hi.eq_of_src _ _
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    simp [p, hi]

/-- Every free point-category module is a family of copies of the group ring. -/
theorem point_free_family {M : (PointCat x)ᵒᵖ ⥤ ModuleCat.{u} R}
    (h : IsFreeCategoryModule M) :
    ∃ ι : Type u, Nonempty (familyModule R (fun _ : ι => pointObj x) ≅ M) := by
  obtain ⟨ι, D, hd, ⟨e⟩⟩ := h
  let κ := {i // ¬ IsZero (D i)}
  have hu (i : κ) : Nonempty (freeYoneda R (pointObj x) ≅ D i.val) := by
    obtain ⟨j, _, ⟨d⟩⟩ := (hd i.val).resolve_left i.property
    exact ⟨d.symm⟩
  exact ⟨κ, ⟨familySumIso R _ ≪≫ Limits.Sigma.mapIso (fun i => (hu i).some) ≪≫
    omitZeroIso D ≪≫ e.symm⟩⟩

namespace RestrictionCover

variable (D : RestrictionCover F y)

omit [CommRing R] in
private theorem finite_iso (x z : Γ) [Finite (x ⟶ x)] : Finite (x ≅ z) := by
  by_cases h : Nonempty (x ≅ z)
  · exact Finite.of_injective (fun a : x ≅ z => a.hom ≫ h.some.inv)
      fun _ _ he => Iso.ext ((cancel_mono h.some.inv).1 he)
  · have := not_nonempty_iff.mp h
    infer_instance

include D in
theorem finite_irreducibles (x : Γ) [Finite (x ⟶ x)] :
    Finite (irreducibleArrows F x y) := by
  have := D.finite
  have : ∀ i, Finite (x ≅ D.v i) := fun _ => finite_iso _ _
  let := Fintype.ofFinite D.ι
  let : ∀ i, Fintype (x ≅ D.v i) := fun i => Fintype.ofFinite _
  let p (q : Σ i, x ≅ D.v i) :=
    irrTransport (F := F) (y := y) ⟨D.a q.1, D.irr _⟩ q.2
  apply Finite.of_surjective p
  intro u
  obtain ⟨⟨i, g⟩, hg⟩ := D.cover x u.val
  have := u.property _ g _ hg
  exact ⟨⟨i, asIso g⟩, Subtype.ext hg⟩

end RestrictionCover

namespace IrrRank

variable [IsEICategory Γ] {ι : Type u}
  (e : familyModule R (fun _ : ι => pointObj x) ≅ irreducibleModule R F x y)

abbrev Arrows (x : Γ) (ι : Type u) :=
  Σ _ : ι, pointObj x ⟶ pointObj x

/-- Forget the arrows inside each orbit after rewriting in the chosen module basis. -/
def toOrbits : (Arrows x ι →₀ R) →ₗ[R] (Quotient (irreducibleOrbit F x y) →₀ R) :=
  Finsupp.lmapDomain R R (Quotient.mk _) ∘ₗ (e.hom.app (op (pointObj x))).hom

theorem toOrbits_single (i : ι) (g : pointObj x ⟶ pointObj x) :
    toOrbits e (Finsupp.single ⟨i, g⟩ 1) = toOrbits e (Finsupp.single ⟨i, 𝟙 _⟩ 1) := by
  let v := Finsupp.single (⟨i, 𝟙 _⟩ : Arrows x ι) (1 : R)
  let d : (Arrows x ι →₀ R) →ₗ[R] (irreducibleArrows F x y →₀ R) :=
    (e.hom.app (op (pointObj x))).hom
  let q := Quotient.mk (irreducibleOrbit F x y)
  have hn := ConcreteCategory.congr_hom (e.hom.naturality g.op) v
  change d (Finsupp.mapDomain (fun p : Arrows x ι => (⟨p.1, g ≫ p.2⟩ : Arrows x ι)) v) =
    Finsupp.mapDomain (irrPre F x y g.hom) (d v) at hn
  have h₁ : d (Finsupp.single ⟨i, g⟩ 1) = Finsupp.mapDomain (irrPre F x y g.hom) (d v) := by
    simpa [v] using hn
  change Finsupp.mapDomain q (d (Finsupp.single ⟨i, g⟩ 1)) = Finsupp.mapDomain q (d v)
  rw [h₁, ← Finsupp.mapDomain_comp]
  have he : q ∘ irrPre F x y g.hom = q := by
    funext u
    have := IsEICategory.isIso_of_endo g.hom
    exact (Quotient.sound (s := irreducibleOrbit F x y) (a := u)
      (b := irrPre F x y g.hom u) ⟨asIso g.hom, rfl⟩).symm
  rw [he]

theorem toOrbits_surjective :
    Function.Surjective (toOrbits e ∘ₗ
      Finsupp.lmapDomain R R (fun i : ι => (⟨i, 𝟙 _⟩ : Arrows x ι))) := by
  let j := Finsupp.lmapDomain R R (fun i : ι => (⟨i, 𝟙 _⟩ : Arrows x ι))
  let p := Finsupp.lmapDomain R R (fun a : Arrows x ι => a.1)
  have he : (toOrbits e ∘ₗ j) ∘ₗ p = toOrbits e := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change toOrbits e (j (p (Finsupp.single a 1))) = toOrbits e (Finsupp.single a 1)
    simp only [j, p, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact (toOrbits_single e a.1 a.2).symm
  have hd : Function.Surjective (toOrbits e) :=
    (Finsupp.mapDomain_surjective (Quotient.mk_surjective)).comp
      ((ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (e.hom.app (op (pointObj x))))))
  intro a
  obtain ⟨v, rfl⟩ := hd a
  exact ⟨p v, LinearMap.congr_fun he v⟩

variable [Nontrivial R]

include e in
theorem orbit_le : Cardinal.mk (Quotient (irreducibleOrbit F x y)) ≤ Cardinal.mk ι := by
  have h := LinearMap.rank_le_of_surjective _ (toOrbits_surjective e)
  rw [rank_finsupp_self', rank_finsupp_self'] at h
  exact h

include e in
theorem rank_eq : Cardinal.mk (Arrows x ι) = Cardinal.mk (irreducibleArrows F x y) := by
  let d := e.hom.app (op (pointObj x))
  have hd : Function.Bijective d :=
    ⟨(ModuleCat.mono_iff_injective _).1 (by unfold d; infer_instance),
     (ModuleCat.epi_iff_surjective _).1 (by unfold d; infer_instance)⟩
  let E : (Arrows x ι →₀ R) ≃ₗ[R] (irreducibleArrows F x y →₀ R) :=
    LinearEquiv.ofBijective d.hom hd
  have he := E.rank_eq
  rw [rank_finsupp_self', rank_finsupp_self'] at he
  exact he

include e in
/-- For a finite permutation basis, the orbit representatives and all their translates
are linearly independent when the permutation module is free. -/
theorem orbit_injective [Finite (irreducibleArrows F x y)] :
    Function.Injective (fun p : Quotient (irreducibleOrbit F x y) × (x ⟶ x) =>
      irrPre F x y p.2 p.1.out) := by
  let I := Quotient (irreducibleOrbit F x y)
  let U := irreducibleArrows F x y
  let f := fun p : I × (x ⟶ x) => irrPre F x y p.2 p.1.out
  obtain ⟨j⟩ := (Cardinal.le_def _ _).1 (orbit_le e)
  obtain ⟨d⟩ := Cardinal.eq.mp (rank_eq e)
  let g : I × (x ⟶ x) → Arrows x ι := fun p => ⟨j p.1, InducedCategory.homMk p.2⟩
  have h : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨l, b⟩ he
    have hil := j.injective (show j i = j l from congrArg Sigma.fst he)
    subst l
    have h' : (InducedCategory.homMk a : pointObj x ⟶ pointObj x) = InducedCategory.homMk b :=
      eq_of_heq (Sigma.mk.inj he).2
    exact Prod.ext rfl (congrArg InducedCategory.Hom.hom h')
  have hg : Function.Injective (d ∘ g) := d.injective.comp h
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨a, ha⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) u
    exact ⟨⟨Quotient.mk _ u, a.hom⟩, Subtype.ext ha⟩
  have := Finite.of_injective _ hg
  let := Fintype.ofFinite (I × (x ⟶ x))
  let := Fintype.ofFinite U
  exact ((Fintype.bijective_iff_surjective_and_card f).2
    ⟨hs, le_antisymm (Fintype.card_le_of_injective _ hg) (Fintype.card_le_of_surjective _ hs)⟩).1

include e in
theorem stabilizer [Finite (irreducibleArrows F x y)] (u : irreducibleArrows F x y)
    (g : x ⟶ x) (hg : F.map g ≫ u.val = u.val) : g = 𝟙 _ := by
  let i := Quotient.mk (irreducibleOrbit F x y) u
  obtain ⟨a, ha⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) u
  have he : (i, g ≫ a.hom) = (i, a.hom) := by
    apply orbit_injective e
    apply Subtype.ext
    change F.map (g ≫ a.hom) ≫ i.out.val = F.map a.hom ≫ i.out.val
    change F.map a.hom ≫ i.out.val = u.val at ha
    rw [F.map_comp, Category.assoc, ha, hg]
  exact (cancel_mono a.hom).1 ((congrArg Prod.snd he).trans (Category.id_comp _).symm)

end IrrRank

variable [IsEICategory Γ] [Nontrivial R]

/-- **(11.39)(i)** For finite irreducible-arrow sets, arbitrary linear bases suffice over
a fixed nontrivial commutative ring. -/
theorem kAdmissible_iff_finite_irreducibles (R : Type u) [CommRing R] [Nontrivial R]
    (hf : ∀ (x : Γ) (y : Λ), Finite (irreducibleArrows F x y)) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  refine ⟨KAdmissible.preservesFiniteFreeRestriction, fun h =>
    kAdmissible_of_projective_restriction h.representable ?_⟩
  intro x y a g hg
  have hM := h (freeYoneda R y) (freeYoneda_free_finitelyGenerated R y).2
    (freeYoneda_free_finitelyGenerated R y).1
  have hI : IsFreeCategoryModule (irreducibleModule R F x y) := by
    obtain ⟨ι, D, hD, ⟨e⟩⟩ := (splitting_preservesFreeGenerators R x).free hM.2
    exact ⟨ι, D, hD, ⟨irreducibleModuleIso R F x y ≪≫ e⟩⟩
  obtain ⟨ι, ⟨e⟩⟩ := point_free_family hI
  exact IrrRank.stabilizer e a g hg

/-- **(11.39)(i)** For finite source automorphism groups, arbitrary linear bases suffice
over any fixed nontrivial coefficient ring. The category may have infinitely many objects. -/
theorem kAdmissible_iff_finite_automorphisms (R : Type u) [CommRing R] [Nontrivial R]
    (hf : ∀ x : Γ, Finite (x ⟶ x)) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F := by
  refine ⟨KAdmissible.preservesFiniteFreeRestriction, fun h => ?_⟩
  apply (kAdmissible_iff_finite_irreducibles R (F := F) ?_).2 h
  intro x y
  obtain ⟨D⟩ := RestrictionCover.exists_cover (h.representable y).1
  exact D.finite_irreducibles x

end TopComb
