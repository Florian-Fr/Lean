module

public import TopComb.Algebra.CategoryModules.EIPermutationBasis

/-!
# Permutation matrices for the irreducible arrows

We use the inverse of an automorphism for precomposition, giving left
actions on both the free family and the set of irreducible arrows. A
natural isomorphism between the corresponding modules supplies mutually
inverse equivariant matrices. Passing to coinvariants in the free family
bounds the number of its generators by the number of irreducible orbits.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace TopComb.IrrRank

open PermutationLift

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ} {x : Γ} {y : Λ} {ι : Type u}

/-- The usual free action on the arrows in a family of representables. -/
@[instance_reducible]
def actionArrows (x : Γ) (ι : Type u) : MulAction (Aut x) (Arrows x ι) where
  smul g p := ⟨p.1, InducedCategory.homMk g.asIso.inv ≫ p.2⟩
  one_smul p := by
    change (⟨p.1, (𝟙 (pointObj x)) ≫ p.2⟩ : Arrows x ι) = p
    rw [Category.id_comp]
  mul_smul g h p := by
    change (⟨p.1, ((InducedCategory.homMk g.asIso.inv : pointObj x ⟶ pointObj x) ≫
      InducedCategory.homMk h.asIso.inv) ≫ p.2⟩ : Arrows x ι) = _
    rw [Category.assoc]
    rfl

attribute [local instance] actionArrows

/-- The identity morphism in the i-th summand. -/
def generator (x : Γ) (i : ι) : Arrows x ι := ⟨i, 𝟙 _⟩

theorem smul_generator (g : Aut x) (i : ι) : g • generator x i =
    ⟨i, InducedCategory.homMk g.asIso.inv⟩ :=
  congrArg (Sigma.mk i) (Category.comp_id _)

variable [IsEICategory Γ]

/-- Every free basis element is the translate of a unique generator by a unique
automorphism. -/
theorem generator_bijective (x : Γ) (ι : Type u) :
    Function.Bijective (fun p : ι × Aut x => p.2 • generator x p.1) := by
  constructor
  · rintro ⟨i, g⟩ ⟨j, h⟩ e
    change g • generator x i = h • generator x j at e
    rw [smul_generator, smul_generator] at e
    have : i = j := congrArg Sigma.fst e
    subst j
    have he : (InducedCategory.homMk g.asIso.inv : pointObj x ⟶ pointObj x) =
        InducedCategory.homMk h.asIso.inv := eq_of_heq (Sigma.mk.inj e).2
    exact Prod.ext rfl (Aut.ext (Iso.ext_inv (congrArg InducedCategory.Hom.hom he)))
  · rintro ⟨i, f⟩
    have := IsEICategory.isIso_of_endo f.hom
    exact ⟨⟨i, Aut.of (asIso f.hom).symm⟩, smul_generator _ _⟩

/-- The action on irreducible arrows by inverse precomposition. -/
@[instance_reducible]
def actionIrr (F : Γ ⥤ Λ) (x : Γ) (y : Λ) : MulAction (Aut x) (irreducibleArrows F x y) where
  smul g a := irrPre F x y g.asIso.inv a
  one_smul a := Subtype.ext (by change F.map (𝟙 _) ≫ _ = _; simp)
  mul_smul g h a := Subtype.ext (by
    change F.map (g.asIso.inv ≫ h.asIso.inv) ≫ a.val =
      F.map g.asIso.inv ≫ F.map h.asIso.inv ≫ a.val
    rw [Functor.map_comp, Category.assoc])

attribute [local instance] actionIrr

/-- The selected orbit representatives generate the permutation basis. -/
theorem orbit_surjective (b : irreducibleArrows F x y) :
    ∃ j : Quotient (irreducibleOrbit F x y), ∃ g : Aut x, g • j.out = b := by
  obtain ⟨a, ha⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) b
  exact ⟨Quotient.mk _ b, Aut.of a.symm, Subtype.ext ha⟩

theorem orbit_unique (j k : Quotient (irreducibleOrbit F x y)) (g : Aut x)
    (h : g • j.out = k.out) : j = k :=
  j.out_eq.symm.trans ((Quotient.sound (s := irreducibleOrbit F x y)
    (a := j.out) (b := k.out) ⟨g.asIso.symm, congrArg Subtype.val h⟩).trans k.out_eq)

variable (e : familyModule R (fun _ : ι => pointObj x) ≅ irreducibleModule R F x y)

/-- Columns of the forward change of basis. -/
def toIrr (p : Arrows x ι) : irreducibleArrows F x y →₀ R :=
  e.hom.app (op (pointObj x)) (Finsupp.single p 1)

/-- Columns of the inverse change of basis. -/
def fromIrr (b : irreducibleArrows F x y) : Arrows x ι →₀ R :=
  e.inv.app (op (pointObj x)) (Finsupp.single b 1)

theorem equivariant_toIrr : Equivariant (Aut x) (toIrr e) := by
  intro g p b
  let a : pointObj x ⟶ pointObj x := InducedCategory.homMk g.asIso.inv
  let d : (Arrows x ι →₀ R) →ₗ[R] (irreducibleArrows F x y →₀ R) :=
    (e.hom.app (op (pointObj x))).hom
  have hn := ConcreteCategory.congr_hom (e.hom.naturality a.op)
    (Finsupp.single p (1 : R))
  change d (Finsupp.mapDomain (fun u => g • u) (Finsupp.single p 1)) =
    Finsupp.mapDomain (fun u => g • u) (toIrr e p) at hn
  rw [Finsupp.mapDomain_single] at hn
  exact (congrArg (fun v => v (g • b)) hn).trans
    (Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ b)

theorem equivariant_fromIrr : Equivariant (Aut x) (fromIrr e) := by
  intro g b p
  let a : pointObj x ⟶ pointObj x := InducedCategory.homMk g.asIso.inv
  let d : (irreducibleArrows F x y →₀ R) →ₗ[R] (Arrows x ι →₀ R) :=
    (e.inv.app (op (pointObj x))).hom
  have hn := ConcreteCategory.congr_hom (e.inv.naturality a.op)
    (Finsupp.single b (1 : R))
  change d (Finsupp.mapDomain (fun u => g • u) (Finsupp.single b 1)) =
    Finsupp.mapDomain (fun u => g • u) (fromIrr e b) at hn
  rw [Finsupp.mapDomain_single] at hn
  exact (congrArg (fun v => v (g • p)) hn).trans
    (Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ p)

theorem fromIrr_toIrr (p : Arrows x ι) :
    Finsupp.linearCombination R (fromIrr e) (toIrr e p) = Finsupp.single p 1 := by
  have h : Finsupp.linearCombination R (fromIrr e) =
      (e.inv.app (op (pointObj x))).hom := by
    refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
    change Finsupp.linearCombination R (fromIrr e) (Finsupp.single b 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  rw [h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op (pointObj x)))
    (Finsupp.single p 1)

theorem toIrr_fromIrr (b : irreducibleArrows F x y) :
    Finsupp.linearCombination R (toIrr e) (fromIrr e b) = Finsupp.single b 1 := by
  have h : Finsupp.linearCombination R (toIrr e) =
      (e.hom.app (op (pointObj x))).hom := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    change Finsupp.linearCombination R (toIrr e) (Finsupp.single p 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  rw [h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op (pointObj x)))
    (Finsupp.single b 1)

variable [Nontrivial R]

include e in
/-- The number of free summands is also bounded above by the number of
orbits. Together with `orbit_le` this gives equality before counting weights. -/
theorem family_le : Cardinal.mk ι ≤ Cardinal.mk (Quotient (irreducibleOrbit F x y)) := by
  let q : (x ⟶ x) → PUnit.{u + 1} := fun _ => PUnit.unit
  have hq : Function.Surjective q := fun _ => ⟨𝟙 _, rfl⟩
  let f (i : Quotient (irreducibleOrbit F x y)) : Set.range (column e q) :=
    ⟨column e q i.out, i.out, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, b, rfl⟩
    let i := Quotient.mk (irreducibleOrbit F x y) b
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := irreducibleOrbit F x y) b
    have h : irrPre F x y g.hom i.out = b := Subtype.ext hg
    have h' : irrPre F x y (𝟙 _) i.out = i.out := Subtype.ext (by simp [irrPre])
    refine ⟨i, Subtype.ext ?_⟩
    exact (congrArg (column e q) h'.symm).trans
      ((column_pre e q (fun _ _ _ _ => rfl) i.out (𝟙 _) g.hom rfl).trans (congrArg _ h))
  have hi : Function.Injective (fun i : ι => ((i, PUnit.unit) : ι × PUnit.{u + 1})) :=
    fun _ _ h => congrArg Prod.fst h
  exact (Cardinal.mk_le_of_injective hi).trans ((columns_rank e q hq).trans
    (Cardinal.mk_le_of_surjective hf))

end TopComb.IrrRank
