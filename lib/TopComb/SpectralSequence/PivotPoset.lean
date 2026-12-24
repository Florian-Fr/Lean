module

public import TopComb.SpectralSequence.Pivot

/-!
# Pivot filtrations of posets

Let `P` be a poset, `J` a lower set of `P` and `f` a strictly monotone function on `J` with
positive values. For the pivot filtration of the order complex `Δ(P)` the link of an element `a ∈ J`
is the join of `Δ(P_{<a})` and `Δ(P_{>a} ∖ J)`. If `P_{>a} ∖ J` has a least element, then the join
is a cone and its reduced cohomology vanishes; if `P_{>a} ∖ J` is empty, then the join is
`Δ(P_{<a})`.

* `TopComb.subsingleton_augCellCohomology_of_comparable`: the reduced cohomology of the order
  complex of a poset with an element that is comparable to all elements vanishes.
* `TopComb.posetPivot`: the pivot function of `J` and `f`.
* `TopComb.posetPageOneEquiv`: the first page of the pivot filtration.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.4.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

open GluingData AcyclicCat

/-! ### Cones -/

section Cones

/-- For an element `z` of a poset the functor from the star category of `z` to the poset is full. -/
theorem full_starFunctor {Q : Type u} [PartialOrder Q] (z : Q) : (starFunctor z).Full where
  map_surjective {x y} f := by
    refine ⟨?_, Subsingleton.elim _ _⟩
    match x, y, f with
    | .left a, .left b, f =>
      exact (Join.inclLeft _ _).map (ObjectProperty.homMk (Over.homMk f))
    | .left a, .right b, _ => exact Join.edge a b
    | .right (.left _), .left b, f =>
      exact absurd ((leOfHom b.obj.hom).antisymm (leOfHom f)) b.property
    | .right (.left _), .right (.left _), _ => exact 𝟙 (StarCat.pt z)
    | .right (.left a), .right (.right b), _ =>
      exact (Join.inclRight (Below z) (CategoryTheory.Join (Discrete PUnit.{u + 1}) (Above z))).map
        (Join.edge a b)
    | .right (.right a), .left b, f =>
      exact absurd ((leOfHom b.obj.hom).antisymm ((leOfHom a.obj.hom).trans (leOfHom f))) b.property
    | .right (.right a), .right (.left _), f =>
      exact absurd ((leOfHom f).antisymm (leOfHom a.obj.hom)) a.property
    | .right (.right a), .right (.right b), f =>
      exact (Join.inclRight _ _).map ((Join.inclRight _ _).map
        (ObjectProperty.homMk (Under.homMk f)))

/-- If an element `z` of a poset is comparable to all elements, then the poset is equivalent to the
star category of `z`. -/
def starEquivOfComparable {Q : Type u} [PartialOrder Q] (z : Q) (hz : ∀ x, x ≤ z ∨ z ≤ x) :
    StarCat z ≌ Q :=
  have := full_starFunctor z
  have : (starFunctor z).EssSurj := ⟨fun x ↦ by
    by_cases hx : x = z
    · exact ⟨StarCat.pt z, ⟨eqToIso hx.symm⟩⟩
    · rcases hz x with h | h
      · exact ⟨StarCat.below (homOfLE h) hx, ⟨Iso.refl _⟩⟩
      · exact ⟨StarCat.above (homOfLE h) hx, ⟨Iso.refl _⟩⟩⟩
  have : (starFunctor z).IsEquivalence := { }
  (starFunctor z).asEquivalence

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

/-- **The reduced cohomology of a cone vanishes**: if an element `z` of a poset `Q` is comparable to
all elements of `Q`, then the reduced cohomology of the order complex of `Q` vanishes. -/
theorem subsingleton_augCellCohomology_of_comparable {Q : Type u} [PartialOrder Q] (z : Q)
    (hz : ∀ x, x ≤ z ∨ z ≤ x) (d : ℤ) : Subsingleton (augCellCohomology R M (nerve Q) d) :=
  have := subsingleton_augCellCohomology_of_isStarOf R M (isStarOf_pt z) d
  (augCellCohomologyEquivOfIso R M (gluingDataIso _ ≪≫
    nerveIsoOfEquivalence (starEquivOfComparable z hz)) d).injective.subsingleton

/-- The join with the nerve of an empty category. -/
def joinNerveEmptyIso (C D : Type u) [Category.{v} C] [Category.{v} D] [IsAcyclicCat C]
    [IsAcyclicCat D] [IsEmpty D] : join (nerve C) (nerve D) ≅ nerve C :=
  have := (Join.inclLeftFullyFaithful C D).full
  have := (Join.inclLeftFullyFaithful C D).faithful
  have : (Join.inclLeft C D).EssSurj := ⟨fun x ↦ match x with
    | .left c => ⟨c, ⟨Iso.refl _⟩⟩
    | .right d => isEmptyElim d⟩
  have : (Join.inclLeft C D).IsEquivalence := { }
  (nerveIsoOfEquivalence (Join.inclLeft C D).asEquivalence ≪≫ nerveJoinIso C D).symm

/-- The reduced cohomology of the join of the order complexes of two posets vanishes, if the second
poset has a least element. -/
theorem subsingleton_augCellCohomology_join {C D : Type u} [PartialOrder C] [PartialOrder D]
    (z : D) (hz : ∀ x, z ≤ x) (d : ℤ) :
    Subsingleton (augCellCohomology R M (join (nerve C) (nerve D)) d) := by
  have : (joinToSumLex C D).IsEquivalence := inferInstance
  have := subsingleton_augCellCohomology_of_comparable R M (Q := C ⊕ₗ D) (Sum.inrₗ z)
    (fun x ↦ match x with
      | .inl c => .inl (Sum.Lex.inl_le_inr c z)
      | .inr y => .inr (Sum.Lex.inr_le_inr_iff.2 (hz y))) d
  exact (augCellCohomologyEquivOfIso R M ((nerveJoinIso C D).symm ≪≫
    nerveIsoOfEquivalence (joinToSumLex C D).asEquivalence) d).symm.injective.subsingleton

end Cones

/-! ### Posets with a lower set -/

section Posets

variable {P : Type u} [PartialOrder P] (J : LowerSet P) (f : ↥(J : Set P) → ℕ) (hf : StrictMono f)

/-- The pivot function on a poset that is given by a lower set `J` and a strictly monotone function
on `J`. -/
def posetPivot : PivotFunction P :=
  .ofSubset J f fun _ _ m h ↦ (hf (lt_of_le_of_ne (leOfHom m) h)).ne

variable {J f}

theorem posetPivot_weight (a : ↥(J : Set P)) : (posetPivot J f hf).weight a.1 = f a :=
  PivotFunction.ofSubset_weight a

theorem posetPivot_weight_of_notMem {x : P} (hx : x ∉ J) : (posetPivot J f hf).weight x = 0 :=
  dite_eq_right hx

variable (hpos : ∀ a, 0 < f a)

include hpos in
theorem posetPivot_support : (posetPivot J f hf).support = (J : Set P) := by
  ext x
  exact (not_congr (PivotFunction.ofSubset_weight_eq_zero_iff hpos x)).trans not_not

/-- The categories of the arrows to `a` in `S_a ∪ {a}` is the poset of the elements less than
`a`. -/
def belowApexEquiv (a : (J : Set P)) :
    Below ((posetPivot J f hf).apex a.1) ≌ Set.Iio a.1 where
  functor :=
    { obj := fun g ↦ ⟨g.obj.left.obj, lt_of_le_of_ne (leOfHom g.obj.hom.hom) fun h ↦
        g.property (ObjectProperty.FullSubcategory.ext h)⟩
      map := fun g ↦ homOfLE (leOfHom g.hom.left.hom) }
  inverse :=
    { obj := fun y ↦ ⟨Over.mk (Y := ⟨y.1, Or.inr (by
          have hy : y.1 ∈ (J : Set P) := J.lower y.2.le a.2
          rw [posetPivot_weight hf a, posetPivot_weight hf ⟨y.1, hy⟩]
          exact hf y.2)⟩) (ObjectProperty.homMk (homOfLE y.2.le)),
          fun h ↦ y.2.ne (congrArg (fun b ↦ b.obj) h)⟩
      map := fun g ↦ ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk (homOfLE (leOfHom g)))
        (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))) }
  unitIso := NatIso.ofComponents (fun g ↦ ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _)
    (ObjectProperty.hom_ext _ (Subsingleton.elim _ _)))) fun _ ↦ ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Subsingleton.elim _ _)))
  counitIso := NatIso.ofComponents (fun g ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _

include hpos in
/-- The category of the arrows from `a` in `S_a ∪ {a}` is the poset of the elements greater than `a`
that do not belong to `J`. -/
def aboveApexEquiv (a : (J : Set P)) :
    Above ((posetPivot J f hf).apex a.1) ≌ {b : P // a.1 < b ∧ b ∉ J} where
  functor :=
    { obj := fun g ↦ ⟨g.obj.right.obj, by
        have h : a.1 < g.obj.right.obj := lt_of_le_of_ne (leOfHom g.obj.hom.hom) fun h ↦
          g.property (ObjectProperty.FullSubcategory.ext h.symm)
        refine ⟨h, fun hb ↦ ?_⟩
        rcases g.obj.right.property with h' | h'
        · exact h.ne' h'
        · have h₁ := posetPivot_weight hf a
          have h₂ := posetPivot_weight hf ⟨_, hb⟩
          exact h'.not_gt (h₁.trans_lt ((hf h).trans_eq h₂.symm))⟩
      map := fun g ↦ homOfLE (leOfHom g.hom.right.hom) }
  inverse :=
    { obj := fun y ↦ ⟨Under.mk (Y := ⟨y.1, Or.inr (by
          rw [posetPivot_weight_of_notMem hf y.2.2, posetPivot_weight hf a]
          exact hpos a)⟩) (ObjectProperty.homMk (homOfLE y.2.1.le)),
          fun h ↦ y.2.1.ne' (congrArg (fun b ↦ b.obj) h)⟩
      map := fun g ↦ ObjectProperty.homMk (Under.homMk (ObjectProperty.homMk (homOfLE (leOfHom g)))
        (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))) }
  unitIso := NatIso.ofComponents (fun g ↦ ObjectProperty.isoMk _ (Under.isoMk (Iso.refl _)
    (ObjectProperty.hom_ext _ (Subsingleton.elim _ _)))) fun _ ↦ ObjectProperty.hom_ext _
      (Under.UnderMorphism.ext (ObjectProperty.hom_ext _ (Subsingleton.elim _ _)))
  counitIso := NatIso.ofComponents (fun g ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _

/-- **The link of an element of a lower set**: the link of `a ∈ J` in the nerve of `S_a ∪ {a}` is
the join of `Δ(P_{<a})` and `Δ(P_{>a} ∖ J)`. -/
def posetLinkIso (a : (J : Set P)) :
    (link (nerveVertex ((posetPivot J f hf).apex a.1))).toSSet ≅
      join (nerve (Set.Iio a.1)) (nerve {b : P // a.1 < b ∧ b ∉ J}) :=
  linkJoinIso _ ≪≫ joinIso (nerveIsoOfEquivalence (belowApexEquiv hf a))
    (nerveIsoOfEquivalence (aboveApexEquiv hf hpos a))

/-- The elements of `P` of weight `p ≥ 1` are the elements `a ∈ J` with `f a = p`. -/
def weightEquiv {p : ℤ} (hp : 0 < p) :
    {a : P // ((posetPivot J f hf).weight a : ℤ) = p} ≃ {a : (J : Set P) // (f a : ℤ) = p} where
  toFun a := ⟨⟨a.1, by
      by_contra h
      have h₀ := posetPivot_weight_of_notMem hf h
      have := a.2
      lia⟩, by
      exact (congrArg Nat.cast (posetPivot_weight hf ⟨a.1, _⟩)).symm.trans a.2⟩
  invFun a := ⟨a.1.1, (congrArg Nat.cast (posetPivot_weight hf a.1)).trans a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

/-- **The first page of the pivot filtration of a poset.** For a lower set `J` of `P` and `p ≥ 1`,
the entry `E₁^{p,q}` is the product of the groups `H̃^{p+q-1}(Δ(P_{<a}) ∗ Δ(P_{>a} ∖ J); M)` over
the elements `a ∈ J` with `f a = p`. -/
def posetPageOneEquiv {p : ℤ} (hp : 0 < p) (q : ℤ) :
    ((cellFiltration R M (posetPivot J f hf).filtration).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      ∀ a : {a : (J : Set P) // (f a : ℤ) = p}, augCellCohomology R M
        (join (nerve (Set.Iio a.1.1)) (nerve {b : P // a.1.1 < b ∧ b ∉ J})) (p + q - 1) :=
  (posetPivot J f hf).pageOneEquiv R M hp q ≪≫ₗ
    LinearEquiv.piCongrRight (fun a ↦
      (augCellCohomologyEquivOfIso R M (posetLinkIso hf hpos (weightEquiv hf hp a).1) _).symm)
        ≪≫ₗ LinearEquiv.piCongrLeft R (fun a : {a : ↥(J : Set P) // (f a : ℤ) = p} ↦
          augCellCohomology R M (join (nerve (Set.Iio a.1.1))
            (nerve {b : P // a.1.1 < b ∧ b ∉ J})) (p + q - 1)) (weightEquiv hf hp)

end Posets

end TopComb
