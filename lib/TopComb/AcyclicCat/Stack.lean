module

public import TopComb.AcyclicCat.Nerve
public import Mathlib.CategoryTheory.Join.Basic
public import Mathlib.Order.Sum.Order
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory

/-!
# Stacks of acyclic categories, and the objects below and above an object

The *stack* of two acyclic categories `C` and `D` is Mathlib's join `C ⋆ D`: the disjoint union with
exactly one arrow from every object of `C` to every object of `D` (D. Kozlov, *Combinatorial
Algebraic Topology*, Sections 10.3.2 and 10.3.3).

**Direction.** With the convention that `x ≤ y` means that there is an arrow `x ⟶ y`, the objects
of `C` lie below those of `D` in `C ⋆ D`, and `C_{≤ x}` is the category `Over x` of arrows to `x`.
In the book, where `x ≥ y` if there is an arrow `x ⟶ y`, this is `C_{≥ x}`.

## Main definitions and results

* `TopComb.AcyclicCat.existsUnique_sum_functor`, `bijective_nerve_sum`: the disjoint union `C ⊕ D`
  is the coproduct, and its nerve is the disjoint union of the nerves.
* `C ⋆ D` is acyclic if `C` and `D` are, and conversely (`isAcyclicCat_join_iff`); adding a point at
  either end adds a terminal or an initial object (`isTerminalRight`, `isInitialLeft`).
* `TopComb.AcyclicCat.joinToSumLex`: for posets the stack is the ordinal sum `P ⊕ₗ Q`
  (`isIso_joinToSumLex`).
* `TopComb.AcyclicCat.Below`, `TopComb.AcyclicCat.Above`: the categories `C_{< x}` and `C_{> x}`;
  for posets these are `Set.Iio x` and `Set.Ioi x` (`belowEquivIio`, `aboveEquivIoi`).
* `TopComb.AcyclicCat.Deletion` and `nerveDeletionIso`: deleting a set of objects deletes all
  simplices of the nerve with a vertex in this set.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet
open scoped CategoryTheory.Join

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section Sum

/-- A functor whose objects lie in the image of a fully faithful functor `F` factors through `F`. -/
theorem exists_comp_eq_of_fullyFaithful {K : Type*} [Category* K] {F : C ⥤ D}
    (hF : F.FullyFaithful) (G : K ⥤ D) (hG : ∀ k, ∃ c, F.obj c = G.obj k) :
    ∃ H : K ⥤ C, H ⋙ F = G := by
  have hmap {a b : D} (f : a ⟶ b) (z w : C) (hz : F.obj z = a) (hw : F.obj w = b) :
      ∃ m : z ⟶ w, F.map m ≍ f := by
    subst hz hw
    exact ⟨hF.preimage f, heq_of_eq (hF.map_preimage f)⟩
  choose z hz using hG
  choose m hm using fun (k l : K) (f : k ⟶ l) => hmap (G.map f) _ _ (hz k) (hz l)
  have := hF.faithful
  exact ⟨Functor.Faithful.div G F z hz (m _ _) (hm _ _ _), Functor.Faithful.div_comp ..⟩

/-- **The disjoint union is the coproduct** of categories: two functors on `C` and `D` with the same
target define a unique functor on `C ⊕ D`. -/
theorem existsUnique_sum_functor {E : Type*} [Category* E] (F : C ⥤ E) (G : D ⥤ E) :
    ∃! H : C ⊕ D ⥤ E, Sum.inl_ C D ⋙ H = F ∧ Sum.inr_ C D ⋙ H = G := by
  refine ⟨F.sum' G, ⟨rfl, rfl⟩, ?_⟩
  rintro H ⟨rfl, rfl⟩
  refine CategoryTheory.Functor.hext (fun x => by cases x <;> rfl) fun x y f => ?_
  match x, y, f with
  | .inl _, .inl _, _ => rfl
  | .inr _, .inr _, _ => rfl

/-- The inclusion of `C` in `C ⊕ D` is fully faithful. -/
def fullyFaithfulInl (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    (Sum.inl_ C D).FullyFaithful where
  preimage f := f.down

/-- The inclusion of `D` in `C ⊕ D` is fully faithful. -/
def fullyFaithfulInr (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] :
    (Sum.inr_ C D).FullyFaithful where
  preimage f := f.down

/-- Composition with a faithful functor that is injective on objects is injective on functors. -/
theorem comp_injective_of_faithful {K : Type*} [Category* K] {F : C ⥤ D} [F.Faithful]
    (hF : Function.Injective F.obj) : Function.Injective fun G : K ⥤ C => G ⋙ F := by
  intro G H h
  have hobj (k : K) : G.obj k = H.obj k := hF (Functor.congr_obj h k)
  refine CategoryTheory.Functor.ext hobj fun k l f => F.map_injective ?_
  have := Functor.congr_hom h f
  simpa [eqToHom_map] using this

/-- **The nerve of a disjoint union is the disjoint union of the nerves**: every simplex of the
nerve of `C ⊕ D` comes from exactly one simplex of the nerve of `C` or of the nerve of `D`. -/
theorem bijective_nerve_sum (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] (n : ℕ) :
    Function.Bijective (β := (nerve (C ⊕ D)) _⦋n⦌) (Sum.elim
      (fun s : (nerve C) _⦋n⦌ => s ⋙ Sum.inl_ C D)
      fun s : (nerve D) _⦋n⦌ => s ⋙ Sum.inr_ C D) := by
  have h₁ : (Sum.inl_ C D).Faithful := (fullyFaithfulInl C D).faithful
  have h₂ : (Sum.inr_ C D).Faithful := (fullyFaithfulInr C D).faithful
  constructor
  · rintro (s | s) (t | t) h
    · exact congrArg _ (comp_injective_of_faithful (F := Sum.inl_ C D) Sum.inl_injective h)
    · exact absurd (Functor.congr_obj h (0 : Fin (n + 1))) Sum.inl_ne_inr
    · exact absurd (Functor.congr_obj h (0 : Fin (n + 1))) Sum.inr_ne_inl
    · exact congrArg _ (comp_injective_of_faithful (F := Sum.inr_ C D) Sum.inr_injective h)
  · intro s
    have hs (i : Fin (n + 1)) : Nonempty (s.obj 0 ⟶ s.obj i) := ⟨s.map (homOfLE (Fin.zero_le i))⟩
    have key : ∀ x y : C ⊕ D, Nonempty (x ⟶ y) → x.isLeft = y.isLeft := by
      rintro (x | x) (y | y) ⟨f⟩
      · rfl
      · exact f.elim
      · exact f.elim
      · rfl
    rcases h0 : s.obj 0 with c | d
    · obtain ⟨t, ht⟩ := exists_comp_eq_of_fullyFaithful (fullyFaithfulInl C D) s fun i => by
        have := key _ _ (hs i)
        rw [h0] at this
        exact (Sum.isLeft_iff.1 this.symm).imp fun _ h => h.symm
      exact ⟨.inl t, ht⟩
    · obtain ⟨t, ht⟩ := exists_comp_eq_of_fullyFaithful (fullyFaithfulInr C D) s fun i => by
        have := key _ _ (hs i)
        rw [h0] at this
        exact (Sum.isRight_iff.1 (Sum.isLeft_eq_false.1 this.symm)).imp fun _ h => h.symm
      exact ⟨.inr t, ht⟩

end Sum

section Join

/-- The stack of two acyclic categories is acyclic. -/
instance [IsAcyclicCat C] [IsAcyclicCat D] : IsAcyclicCat (C ⋆ D) where
  end_eq_id {x} f := by
    suffices h : ∀ {a b : C ⋆ D} (f : a ⟶ b) (e : a = b), f = eqToHom e from h f rfl
    intro a b f e
    cases f with
    | left x y f =>
      obtain rfl : x = y := by simpa using e
      rw [IsAcyclicCat.end_eq_id f]
      exact (Join.inclLeft C D).map_id x
    | right x y f =>
      obtain rfl : x = y := by simpa using e
      rw [IsAcyclicCat.end_eq_id f]
      exact (Join.inclRight C D).map_id x
    | edge c d => exact absurd e (by simp)
  obj_eq f g := by
    cases f with
    | left x y f => exact congrArg Join.left (IsAcyclicCat.obj_eq f
        ((Join.inclLeftFullyFaithful C D).preimage g))
    | right x y f => exact congrArg Join.right (IsAcyclicCat.obj_eq f
        ((Join.inclRightFullyFaithful C D).preimage g))
    | edge c d => exact (Join.false_of_right_to_left g).elim

/-- The stack `C ⋆ D` is acyclic if and only if `C` and `D` are acyclic. -/
theorem isAcyclicCat_join_iff : IsAcyclicCat (C ⋆ D) ↔ IsAcyclicCat C ∧ IsAcyclicCat D := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨_, _⟩ => inferInstance⟩
  · exact isAcyclicCat_of_faithful (Join.inclLeft C D) fun _ _ _ _ h => by simpa using h
  · exact isAcyclicCat_of_faithful (Join.inclRight C D) fun _ _ _ _ h => by simpa using h

/-- A stack of categories with at most one arrow between any two objects has the same property. -/
instance [Quiver.IsThin C] [Quiver.IsThin D] : Quiver.IsThin (C ⋆ D) := by
  intro x y
  refine ⟨fun f g => ?_⟩
  match x, y, f, g with
  | .left _, .left _, f, g =>
    exact (Join.inclLeftFullyFaithful C D).homEquiv.symm.injective
      (Subsingleton.elim _ _)
  | .left _, .right _, f, g => exact Subsingleton.elim _ _
  | .right _, .left _, f, g => exact (Join.false_of_right_to_left f).elim
  | .right _, .right _, f, g =>
    exact (Join.inclRightFullyFaithful C D).homEquiv.symm.injective
      (Subsingleton.elim _ _)

/-- The object added in `C ⋆ 1` is terminal. -/
def isTerminalRight (C : Type u) [Category.{v} C] :
    IsTerminal (Join.right ⟨PUnit.unit⟩ : C ⋆ Discrete PUnit.{u' + 1}) :=
  IsTerminal.ofUniqueHom
    (fun x => match x with
      | .left c => Join.edge c _
      | .right _ => 𝟙 _)
    fun x m => match x, m with
      | .left _, m => Subsingleton.elim _ m
      | .right _, _ => (Join.inclRightFullyFaithful C _).homEquiv.symm.injective
          (Subsingleton.elim _ _)

/-- The object added in `1 ⋆ C` is initial. -/
def isInitialLeft (C : Type u) [Category.{v} C] :
    IsInitial (Join.left ⟨PUnit.unit⟩ : Discrete PUnit.{u' + 1} ⋆ C) :=
  IsInitial.ofUniqueHom
    (fun x => match x with
      | .right c => Join.edge _ c
      | .left _ => 𝟙 _)
    fun x m => match x, m with
      | .right _, m => Subsingleton.elim _ m
      | .left _, _ => (Join.inclLeftFullyFaithful _ C).homEquiv.symm.injective
          (Subsingleton.elim _ _)

/-- The functor of the stack of two posets to their ordinal sum `P ⊕ₗ Q`, in which `x ≤ y` if and
only if `x ≤ y` in `P` or in `Q`, or `x` is in `P` and `y` in `Q`. -/
def joinToSumLex (P Q : Type*) [PartialOrder P] [PartialOrder Q] : P ⋆ Q ⥤ P ⊕ₗ Q where
  obj x := match x with
    | .left p => Sum.inlₗ p
    | .right q => Sum.inrₗ q
  map {x y} f := homOfLE (match x, y, f with
    | .left _, .left _, f => Sum.Lex.inl_le_inl_iff.2 (leOfHom f.down)
    | .right _, .right _, f => Sum.Lex.inr_le_inr_iff.2 (leOfHom f.down)
    | .left _, .right _, _ => Sum.Lex.inl_le_inr _ _)

/-- **The stack of posets is their ordinal sum**: the functor to the ordinal sum is an isomorphism
of categories. -/
instance isIso_joinToSumLex (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    (joinToSumLex P Q).IsIso := by
  have h₁ : (joinToSumLex P Q).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have h₂ : (joinToSumLex P Q).Full := ⟨fun {x y} f => by
    refine ⟨?_, Subsingleton.elim _ _⟩
    match x, y, f with
    | .left _, .left _, f =>
      exact (Join.inclLeft P Q).map (homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f)))
    | .left x, .right y, _ => exact Join.edge x y
    | .right _, .left _, f => exact (Sum.Lex.not_inr_le_inl (leOfHom f)).elim
    | .right _, .right _, f =>
      exact (Join.inclRight P Q).map (homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f)))⟩
  have h₃ : (joinToSumLex P Q).EssSurj := ⟨fun x => match x with
    | .inl p => ⟨.left p, ⟨Iso.refl _⟩⟩
    | .inr q => ⟨.right q, ⟨Iso.refl _⟩⟩⟩
  have : (joinToSumLex P Q).IsEquivalence := { }
  exact isIso_of_isEquivalence _

end Join

section Below

/-- The category `C_{< x}` of arrows `y ⟶ x` with `y ≠ x`: a morphism is a commutative triangle. For
an acyclic category these are the arrows to `x` other than the identity. -/
abbrev Below (x : C) : Type max u v := ObjectProperty.FullSubcategory fun f : Over x => f.left ≠ x

/-- The category `C_{> x}` of arrows `x ⟶ y` with `y ≠ x`: a morphism is a commutative triangle. For
an acyclic category these are the arrows from `x` other than the identity. -/
abbrev Above (x : C) : Type max u v := ObjectProperty.FullSubcategory fun f : Under x => f.right ≠ x

/-- In an acyclic category, the category `C_{< x}` is `C_{≤ x}` without the object `𝟙 x`. -/
theorem over_ne_iff [IsAcyclicCat C] {x : C} (f : Over x) : f.left ≠ x ↔ f ≠ Over.mk (𝟙 x) := by
  refine not_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨y, ⟨⟨⟩⟩, f⟩ := f
  obtain rfl : y = x := h
  obtain rfl : f = 𝟙 _ := IsAcyclicCat.end_eq_id _
  rfl

/-- In an acyclic category, the category `C_{> x}` is `C_{≥ x}` without the object `𝟙 x`. -/
theorem under_ne_iff [IsAcyclicCat C] {x : C} (f : Under x) :
    f.right ≠ x ↔ f ≠ Under.mk (𝟙 x) := by
  refine not_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨⟨⟨⟩⟩, y, f⟩ := f
  obtain rfl : y = x := h
  obtain rfl : f = 𝟙 _ := IsAcyclicCat.end_eq_id _
  rfl

variable {P : Type*} [PartialOrder P]

/-- For a poset, the category of arrows to `x` is the poset of the elements `≤ x`. -/
def overEquivIic (x : P) : Over x ≌ Set.Iic x where
  functor :=
    { obj := fun f => ⟨f.left, leOfHom f.hom⟩
      map := fun g => homOfLE (leOfHom g.left) }
  inverse :=
    { obj := fun y => Over.mk (homOfLE y.2)
      map := fun g => Over.homMk (homOfLE (leOfHom g)) }
  unitIso := NatIso.ofComponents fun f => Over.isoMk (Iso.refl _)
  counitIso := NatIso.ofComponents fun f => Iso.refl _

/-- For a poset, the category of arrows from `x` is the poset of the elements `≥ x`. -/
def underEquivIci (x : P) : Under x ≌ Set.Ici x where
  functor :=
    { obj := fun f => ⟨f.right, leOfHom f.hom⟩
      map := fun g => homOfLE (leOfHom g.right) }
  inverse :=
    { obj := fun y => Under.mk (homOfLE y.2)
      map := fun g => Under.homMk (homOfLE (leOfHom g)) }
  unitIso := NatIso.ofComponents fun f => Under.isoMk (Iso.refl _)
  counitIso := NatIso.ofComponents fun f => Iso.refl _

/-- For a poset, `C_{< x}` is the poset of the elements `< x`. -/
def belowEquivIio (x : P) : Below x ≌ Set.Iio x where
  functor :=
    { obj := fun f => ⟨f.obj.left, lt_of_le_of_ne (leOfHom f.obj.hom) f.property⟩
      map := fun g => homOfLE (leOfHom g.hom.left) }
  inverse :=
    { obj := fun y => ⟨Over.mk (homOfLE y.2.le), y.2.ne⟩
      map := fun g => ObjectProperty.homMk (Over.homMk (homOfLE (leOfHom g))) }
  unitIso := NatIso.ofComponents fun f => ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _))
  counitIso := NatIso.ofComponents fun f => Iso.refl _

/-- For a poset, `C_{> x}` is the poset of the elements `> x`. -/
def aboveEquivIoi (x : P) : Above x ≌ Set.Ioi x where
  functor :=
    { obj := fun f => ⟨f.obj.right, lt_of_le_of_ne (leOfHom f.obj.hom) f.property.symm⟩
      map := fun g => homOfLE (leOfHom g.hom.right) }
  inverse :=
    { obj := fun y => ⟨Under.mk (homOfLE y.2.le), y.2.ne'⟩
      map := fun g => ObjectProperty.homMk (Under.homMk (homOfLE (leOfHom g))) }
  unitIso := NatIso.ofComponents fun f => ObjectProperty.isoMk _ (Under.isoMk (Iso.refl _))
  counitIso := NatIso.ofComponents fun f => Iso.refl _

end Below

section Deletion

/-- The category `C ∖ S`: the full subcategory of the objects outside `S`. -/
abbrev Deletion (C : Type u) [Category.{v} C] (S : Set C) : Type u :=
  ObjectProperty.FullSubcategory fun x : C => x ∉ S

/-- The simplices of the nerve without a vertex in `S`. -/
def nerveDeletion (C : Type u) [Category.{v} C] (S : Set C) : (nerve C).Subcomplex :=
  (nerve C).fullEnhancedSubcategory fun x => nerveEquiv x ∉ S

theorem mem_nerveDeletion_iff {S : Set C} {n : ℕ} (s : (nerve C) _⦋n⦌) :
    s ∈ (nerveDeletion C S).obj (op ⦋n⦌) ↔ ∀ i : Fin (n + 1), s.obj i ∉ S :=
  mem_fullEnhancedSubcategory_obj_iff_forall_fin _ s

/-- **Deletion of objects.** The nerve of `C ∖ S` is the subcomplex of the nerve of `C` of all
simplices without a vertex in `S`. -/
def nerveDeletionIso (C : Type u) [Category.{v} C] (S : Set C) :
    nerve (Deletion C S) ≅ (nerveDeletion C S : SSet) :=
  ObjectProperty.nerveFullSubcategoryIso _

/-- The isomorphism `nerveDeletionIso` is induced by the inclusion of `C ∖ S` in `C`. -/
theorem nerveDeletionIso_hom_ι (S : Set C) :
    (nerveDeletionIso C S).hom ≫ (nerveDeletion C S).ι = nerveMap (ObjectProperty.ι _) :=
  ObjectProperty.nerveFullSubcategoryIso_hom_ι _

end Deletion

end TopComb.AcyclicCat
