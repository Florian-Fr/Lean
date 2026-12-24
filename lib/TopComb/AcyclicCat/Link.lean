module

public import TopComb.AcyclicCat.Stack
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Set.Card

/-!
# Links and stars in the nerve of an acyclic category

Let `x` be an object of an acyclic category `C`. The link of `x` in the nerve of `C` is the nerve of
the stack `C_{< x} ⋆ C_{> x}`, and the star is the nerve of `C_{< x} ⋆ 1 ⋆ C_{> x}`
(D. Kozlov, *Combinatorial Algebraic Topology*, displays (10.2) and (10.3)). Here both statements
are proved for the posets of nondegenerate simplices.

The link and the star are abstract complexes that map to the nerve of `C`; the maps are injective on
the simplices with the vertex `x`, but in general not on all simplices: several arrows from
`y` to `x` give several vertices of the link that go to `y`.

## Main definitions and results

* `TopComb.AcyclicCat.arrows`: the set of all arrows between the vertices of a simplex. For an
  acyclic category a nondegenerate simplex is a face of another one if and only if its arrows are
  among the arrows of the other (`bd_le_iff_arrows_subset`).
* `TopComb.AcyclicCat.LinkCat`, `TopComb.AcyclicCat.StarCat`: the stacks `C_{< x} ⋆ C_{> x}` and
  `C_{< x} ⋆ 1 ⋆ C_{> x}`, with the functors `linkFunctor`, `starFunctor` to `C`.
* `TopComb.AcyclicCat.starOrderIso`: `starFunctor` gives an isomorphism from the poset of the
  simplices of the star with the vertex `pt` to the poset of the simplices of the nerve of `C` with
  the vertex `x`.
* `TopComb.AcyclicCat.linkOrderIso`: the nondegenerate simplices of the nerve of
  `C_{< x} ⋆ C_{> x}` correspond to the nondegenerate simplices of the nerve of `C` of positive
  dimension with the vertex `x`; the bijection preserves and reflects the face relation, lowers the
  dimension by one (`dim_linkOrderIso`) and removes `x` (`arrows_linkOrderIso`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet
open scoped CategoryTheory.Join

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section Arrows

theorem heq_of_arrow_mk_eq {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : Arrow.mk f = Arrow.mk g) : f ≍ g :=
  (Comma.mk.inj h).2.2

/-- The set of all arrows between the vertices of a simplex of the nerve, that is, of the arrows of
a chain, their compositions and the identities of the vertices. -/
def arrows (s : Bd C) : Set (Arrow C) :=
  {a | ∃ (i j : Fin (s.dim + 1)) (h : i ≤ j), a = Arrow.mk (s.simplex.map (homOfLE h))}

/-- The set of the vertices of a simplex of the nerve. -/
def vertices (s : Bd C) : Set C := Set.range s.simplex.obj

theorem id_mem_arrows_iff {s : Bd C} {c : C} : Arrow.mk (𝟙 c) ∈ arrows s → c ∈ vertices s := by
  rintro ⟨i, j, h, e⟩
  exact ⟨i, (congrArg (fun a : Arrow C => a.left) e).symm⟩

theorem id_mem_arrows {s : Bd C} {c : C} (hc : c ∈ vertices s) : Arrow.mk (𝟙 c) ∈ arrows s := by
  obtain ⟨i, rfl⟩ := hc
  exact ⟨i, i, le_rfl, congrArg Arrow.mk (s.simplex.map_id i).symm⟩

theorem left_mem_vertices {s : Bd C} {a : Arrow C} (ha : a ∈ arrows s) : a.left ∈ vertices s := by
  obtain ⟨i, j, h, rfl⟩ := ha
  exact ⟨i, rfl⟩

theorem right_mem_vertices {s : Bd C} {a : Arrow C} (ha : a ∈ arrows s) :
    a.right ∈ vertices s := by
  obtain ⟨i, j, h, rfl⟩ := ha
  exact ⟨j, rfl⟩

theorem injective_simplex_obj [IsAcyclicCat C] (s : Bd C) : Function.Injective s.simplex.obj :=
  (mem_nonDegenerate_iff_injective s.simplex).1 s.nonDegenerate

/-- A nondegenerate `n`-simplex of the nerve of an acyclic category has `n + 1` vertices. -/
theorem ncard_vertices [IsAcyclicCat C] (s : Bd C) : (vertices s).ncard = s.dim + 1 := by
  rw [vertices, ← Set.image_univ, Set.ncard_image_of_injective _ (injective_simplex_obj s),
    Set.ncard_univ, Nat.card_fin]

/-- Between two vertices of a simplex there is an arrow of the simplex in one of the directions. -/
theorem exists_mem_arrows {s : Bd C} {c d : C} (hc : c ∈ vertices s) (hd : d ∈ vertices s) :
    (∃ f : c ⟶ d, Arrow.mk f ∈ arrows s) ∨ ∃ f : d ⟶ c, Arrow.mk f ∈ arrows s := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  rcases le_total i j with h | h
  · exact .inl ⟨_, i, j, h, rfl⟩
  · exact .inr ⟨_, j, i, h, rfl⟩

/-- In an acyclic category, a simplex contains at most one arrow between two objects. -/
theorem eq_of_mem_arrows [IsAcyclicCat C] {s : Bd C} {c d : C} {f g : c ⟶ d}
    (hf : Arrow.mk f ∈ arrows s) (hg : Arrow.mk g ∈ arrows s) : f = g := by
  obtain ⟨i, j, h, e⟩ := hf
  obtain ⟨i', j', h', e'⟩ := hg
  obtain rfl : i = i' := injective_simplex_obj s (by
    rw [← show c = s.simplex.obj i from congrArg (fun a : Arrow C => a.left) e,
      ← show c = s.simplex.obj i' from congrArg (fun a : Arrow C => a.left) e'])
  obtain rfl : j = j' := injective_simplex_obj s (by
    rw [← show d = s.simplex.obj j from congrArg (fun a : Arrow C => a.right) e,
      ← show d = s.simplex.obj j' from congrArg (fun a : Arrow C => a.right) e'])
  exact (Arrow.mk_inj _ _).1 (e.trans e'.symm)

/-- In the nerve of an acyclic category, a nondegenerate simplex is a face of another one if and
only if all its arrows are arrows of the other. -/
theorem bd_le_iff_arrows_subset [IsAcyclicCat C] {s t : Bd C} : s ≤ t ↔ arrows s ⊆ arrows t := by
  constructor
  · intro h
    obtain ⟨f, -, hf⟩ := N.le_iff_exists_mono.1 h
    rintro _ ⟨i, j, hij, rfl⟩
    rw [← hf]
    exact ⟨f.toOrderHom i, f.toOrderHom j, f.toOrderHom.monotone hij, rfl⟩
  · intro h
    have hv (i : Fin (s.dim + 1)) : ∃ k, t.simplex.obj k = s.simplex.obj i :=
      id_mem_arrows_iff (h (id_mem_arrows ⟨i, rfl⟩))
    choose g hg using hv
    have ht := (mem_nonDegenerate_iff_strictMono t.simplex).1 t.nonDegenerate
    have hs := (mem_nonDegenerate_iff_strictMono s.simplex).1 s.nonDegenerate
    have hmono : StrictMono g := fun i j hij => by
      rw [← ht.lt_iff_lt]
      simp only [hg]
      exact hs hij
    refine N.le_iff_exists_mono.2 ⟨SimplexCategory.mkHom ⟨g, hmono.monotone⟩,
      SimplexCategory.mono_iff_injective.2 hmono.injective, ?_⟩
    refine CategoryTheory.Functor.hext (C := Fin (s.dim + 1)) (D := C) hg fun i j f => ?_
    obtain ⟨i', j', h', e⟩ := h ⟨i, j, leOfHom f, rfl⟩
    obtain rfl : i' = g i := injective_simplex_obj t
      ((congrArg (fun a : Arrow C => a.left) e).symm.trans (hg i).symm)
    obtain rfl : j' = g j := injective_simplex_obj t
      ((congrArg (fun a : Arrow C => a.right) e).symm.trans (hg j).symm)
    exact heq_of_arrow_mk_eq e.symm

/-- A nondegenerate simplex of the nerve of an acyclic category is determined by its arrows. -/
theorem arrows_injective [IsAcyclicCat C] : Function.Injective (arrows (C := C)) := fun _ _ h =>
  le_antisymm (bd_le_iff_arrows_subset.2 h.subset) (bd_le_iff_arrows_subset.2 h.symm.subset)

/-- A functor from a finite nonempty linear order to an acyclic category that is injective on
objects gives a nondegenerate simplex of the nerve. -/
theorem exists_arrows_eq [IsAcyclicCat C] {K : Type*} [LinearOrder K] [Finite K] [Nonempty K]
    (F : K ⥤ C) (hF : Function.Injective F.obj) :
    ∃ s : Bd C, arrows s = {a | ∃ (k l : K) (h : k ≤ l), a = Arrow.mk (F.map (homOfLE h))} := by
  have := Fintype.ofFinite K
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card K = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Fin (n + 1) ≃o K := Fintype.orderIsoFinOfCardEq K hn
  refine ⟨N.mk (X := nerve C) (n := n) (e.monotone.functor ⋙ F)
    ((mem_nonDegenerate_iff_injective (C := C) (n := n) _).2 (hF.comp e.injective)), ?_⟩
  ext a
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨e i, e j, e.monotone h, rfl⟩
  · rintro ⟨k, l, h, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective k
    obtain ⟨j, rfl⟩ := e.surjective l
    exact ⟨i, j, e.le_iff_le.1 h, rfl⟩

end Arrows

section BdMap

/-- A functor that is injective on the objects of every chain maps nondegenerate simplices of the
nerve to nondegenerate simplices of the same dimension. -/
def bdMap [IsAcyclicCat D] (F : C ⥤ D)
    (hF : ∀ ⦃x y : C⦄ (f : x ⟶ y), F.obj x = F.obj y → MorphismProperty.identities C f)
    (s : Bd C) : Bd D :=
  N.mk (X := nerve D) (n := s.dim) (s.simplex ⋙ F) ((mem_nonDegenerate_iff_ne _).2 fun i h =>
    (mem_nonDegenerate_iff s.simplex).1 s.nonDegenerate i (hF _ h))

variable [IsAcyclicCat D] {F : C ⥤ D}
  (hF : ∀ ⦃x y : C⦄ (f : x ⟶ y), F.obj x = F.obj y → MorphismProperty.identities C f)

@[simp]
theorem dim_bdMap (s : Bd C) : (bdMap F hF s).dim = s.dim := rfl

theorem arrows_bdMap (s : Bd C) : arrows (bdMap F hF s) = F.mapArrow.obj '' arrows s := by
  ext a
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, rfl⟩

theorem vertices_bdMap (s : Bd C) : vertices (bdMap F hF s) = F.obj '' vertices s := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem bdMap_mono [IsAcyclicCat C] : Monotone (bdMap F hF) := fun s t h => by
  rw [bd_le_iff_arrows_subset] at h ⊢
  rw [arrows_bdMap, arrows_bdMap]
  exact Set.image_mono h

end BdMap

section Star

variable {x : C}

/-- The stack `C_{< x} ⋆ C_{> x}`, whose nerve is the link of `x`. -/
abbrev LinkCat (x : C) : Type max u v := Below x ⋆ Above x

/-- The stack `C_{< x} ⋆ 1 ⋆ C_{> x}`, whose nerve is the star of `x`. -/
abbrev StarCat (x : C) : Type max u v := Below x ⋆ (Discrete PUnit.{v + 1} ⋆ Above x)

/-- The middle object of `C_{< x} ⋆ 1 ⋆ C_{> x}`, the cone point. -/
abbrev StarCat.pt (x : C) : StarCat x := .right (.left ⟨PUnit.unit⟩)

/-- The object of `C_{< x} ⋆ 1 ⋆ C_{> x}` given by an arrow `f : y ⟶ x`, `y ≠ x`. -/
abbrev StarCat.below {y : C} (f : y ⟶ x) (h : y ≠ x) : StarCat x := .left ⟨Over.mk f, h⟩

/-- The object of `C_{< x} ⋆ 1 ⋆ C_{> x}` given by an arrow `f : x ⟶ y`, `y ≠ x`. -/
abbrev StarCat.above {y : C} (f : x ⟶ y) (h : y ≠ x) : StarCat x := .right (.right ⟨Under.mk f, h⟩)

/-- The functor `C_{< x} ⋆ 1 ⋆ C_{> x} ⥤ C`: it sends an arrow `y ⟶ x` to `y`, the point to `x` and
an arrow `x ⟶ z` to `z`. The arrows from `C_{< x}` to `C_{> x}` go to the compositions
`y ⟶ x ⟶ z`. -/
def starFunctor (x : C) : StarCat x ⥤ C where
  obj z := match z with
    | .left f => f.obj.left
    | .right (.left _) => x
    | .right (.right g) => g.obj.right
  map {z w} m := match z, w, m with
    | .left _, .left _, m => m.down.hom.left
    | .left f, .right (.left _), _ => f.obj.hom
    | .left f, .right (.right g), _ => f.obj.hom ≫ g.obj.hom
    | .right (.left _), .right (.left _), _ => 𝟙 x
    | .right (.left _), .right (.right g), _ => g.obj.hom
    | .right (.right _), .right (.right _), m => m.down.down.hom.right
  map_id z := match z with
    | .left _ => rfl
    | .right (.left _) => rfl
    | .right (.right _) => rfl
  map_comp {z w t} m n := match z, w, t, m, n with
    | .left _, .left _, .left _, _, _ => rfl
    | .left _, .left _, .right (.left _), m, _ => (Over.w m.down.hom).symm
    | .left _, .left _, .right (.right h), m, _ => (Over.w_assoc m.down.hom h.obj.hom).symm
    | .left _, .right (.left _), .right (.left _), _, _ => (Category.comp_id _).symm
    | .left _, .right (.left _), .right (.right _), _, _ => rfl
    | .left f, .right (.right g), .right (.right h), _, n => by
      change f.obj.hom ≫ h.obj.hom = (f.obj.hom ≫ g.obj.hom) ≫ n.down.down.hom.right
      rw [Category.assoc, Under.w]
    | .right (.left _), .right (.left _), .right (.left _), _, _ => (Category.comp_id _).symm
    | .right (.left _), .right (.left _), .right (.right _), _, _ => (Category.id_comp _).symm
    | .right (.left _), .right (.right _), .right (.right _), _, n => (Under.w n.down.down.hom).symm
    | .right (.right _), .right (.right _), .right (.right _), _, _ => rfl

instance (z : StarCat x) : Subsingleton (z ⟶ StarCat.pt x) := ⟨fun f g =>
  match z, f, g with
  | .left f, _, _ => Subsingleton.elim (α := (Join.left f ⟶ Join.right _)) _ _
  | .right (.left _), _, _ => congrArg ULift.up (congrArg ULift.up (Subsingleton.elim _ _))
  | .right (.right _), f, _ => (Join.false_of_right_to_left f.down).elim⟩

instance (z : StarCat x) : Subsingleton (StarCat.pt x ⟶ z) := ⟨fun f g =>
  match z, f, g with
  | .left _, f, _ => (Join.false_of_right_to_left f).elim
  | .right (.left _), _, _ => congrArg ULift.up (congrArg ULift.up (Subsingleton.elim _ _))
  | .right (.right f), m, n => congrArg ULift.up
    (Subsingleton.elim (α := (Join.left _ ⟶ Join.right f)) m.down n.down)⟩

instance : (starFunctor x).Faithful where
  map_injective {z w} m n h := match z, w, m, n, h with
    | .left _, .left _, _, _, h => congrArg ULift.up
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext h))
    | .left _, .right (.left _), _, _, _ => rfl
    | .left _, .right (.right _), _, _, _ => rfl
    | .right (.left _), .right (.left _), _, _, _ => Subsingleton.elim (α := StarCat.pt x ⟶ _) _ _
    | .right (.left _), .right (.right _), _, _, _ => congrArg ULift.up
      (Subsingleton.elim (α := (Join.left _ ⟶ Join.right _)) _ _)
    | .right (.right _), .right (.right _), _, _, h => congrArg ULift.up (congrArg ULift.up
      (ObjectProperty.hom_ext _ (Under.UnderMorphism.ext h)))

/-- Only the middle object of the star goes to `x`. -/
theorem starFunctor_obj_eq_iff (z : StarCat x) : (starFunctor x).obj z = x ↔ z = StarCat.pt x :=
  match z with
  | .left f => ⟨fun h => (f.property h).elim, fun h => by cases h⟩
  | .right (.left _) => ⟨fun _ => rfl, fun _ => rfl⟩
  | .right (.right g) => ⟨fun h => (g.property h).elim, fun h => by cases h⟩

/-- The functor of the star to `C` reflects identities: it is injective on the objects of every
chain. -/
theorem starFunctor_reflects [IsAcyclicCat C] ⦃z w : StarCat x⦄ (m : z ⟶ w)
    (h : (starFunctor x).obj z = (starFunctor x).obj w) : MorphismProperty.identities _ m := by
  rw [identities_iff]
  match z, w, m, h with
  | .left f, .left g, m, h =>
    obtain ⟨⟨y, ⟨⟨⟩⟩, f⟩, hy⟩ := f
    obtain ⟨⟨y', ⟨⟨⟩⟩, f'⟩, hy'⟩ := g
    obtain rfl : y = y' := h
    have h₁ : m.down.hom.left = 𝟙 _ := IsAcyclicCat.end_eq_id _
    have h₂ := Over.w m.down.hom
    rw [h₁] at h₂
    obtain rfl : f' = f := by simpa using h₂
    rfl
  | .left f, .right (.left _), m, h => exact (f.property h).elim
  | .left f, .right (.right g), m, h =>
    exact (f.property (IsAcyclicCat.obj_eq f.obj.hom (g.obj.hom ≫ eqToHom h.symm))).elim
  | .right (.left _), .right (.left _), _, _ =>
    exact congrArg (fun a => Join.right (Join.left a)) (Subsingleton.elim _ _)
  | .right (.left _), .right (.right g), _, h => exact (g.property h.symm).elim
  | .right (.right f), .right (.right g), m, h =>
    obtain ⟨⟨⟨⟨⟩⟩, y, f⟩, hy⟩ := f
    obtain ⟨⟨⟨⟨⟩⟩, y', f'⟩, hy'⟩ := g
    obtain rfl : y = y' := h
    have h₁ : m.down.down.hom.right = 𝟙 _ := IsAcyclicCat.end_eq_id _
    have h₂ := Under.w m.down.down.hom
    rw [h₁] at h₂
    obtain rfl : f = f' := by simpa using h₂
    rfl

variable [IsAcyclicCat C]

/-- The map of the simplices of the star to the simplices of the nerve of `C`. -/
def starMap (x : C) : Bd (StarCat x) → Bd C := bdMap (starFunctor x) starFunctor_reflects

theorem pt_mem_vertices_iff {s : Bd (StarCat x)} :
    StarCat.pt x ∈ vertices s ↔ x ∈ vertices (starMap x s) := by
  rw [starMap, vertices_bdMap]
  constructor
  · exact fun h => ⟨_, h, rfl⟩
  · rintro ⟨z, hz, h⟩
    rwa [(starFunctor_obj_eq_iff z).1 h] at hz

/-- An object `f : y ⟶ x` of the star is a vertex of a simplex with the vertex `pt` if and only if
the arrow `f` is an arrow of the image of this simplex in the nerve of `C`. -/
theorem below_mem_vertices_iff {t : Bd (StarCat x)} (ht : StarCat.pt x ∈ vertices t)
    (f : Below x) :
    Join.left f ∈ vertices t ↔ Arrow.mk f.obj.hom ∈ arrows (starMap x t) := by
  rw [starMap, arrows_bdMap]
  constructor
  · intro hf
    rcases exists_mem_arrows hf ht with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨_, hm, rfl⟩
    · exact (Join.false_of_right_to_left m).elim
  · rintro ⟨⟨z, w, n⟩, hn, e⟩
    have hw : (starFunctor x).obj w = x := congrArg (fun a : Arrow C => a.right) e
    obtain rfl := (starFunctor_obj_eq_iff w).1 hw
    match z, n, hn, e with
    | .left g, n, hn, e =>
      obtain ⟨⟨y, ⟨⟨⟩⟩, f⟩, hy⟩ := f
      obtain ⟨⟨y', ⟨⟨⟩⟩, g⟩, hy'⟩ := g
      obtain rfl : y' = y := congrArg (fun a : Arrow C => a.left) e
      obtain rfl : g = f := eq_of_heq (heq_of_arrow_mk_eq e)
      exact left_mem_vertices hn
    | .right (.left _), n, hn, e =>
      exact (f.property (congrArg (fun a : Arrow C => a.left) e).symm).elim
    | .right (.right _), n, _, _ => exact (Join.false_of_right_to_left n.down).elim

/-- An object `f : x ⟶ y` of the star is a vertex of a simplex with the vertex `pt` if and only if
the arrow `f` is an arrow of the image of this simplex in the nerve of `C`. -/
theorem above_mem_vertices_iff {t : Bd (StarCat x)} (ht : StarCat.pt x ∈ vertices t)
    (f : Above x) :
    Join.right (Join.right f) ∈ vertices t ↔
      Arrow.mk f.obj.hom ∈ arrows (starMap x t) := by
  rw [starMap, arrows_bdMap]
  constructor
  · intro hf
    rcases exists_mem_arrows ht hf with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨_, hm, rfl⟩
    · exact (Join.false_of_right_to_left m.down).elim
  · rintro ⟨⟨z, w, n⟩, hn, e⟩
    have hz : (starFunctor x).obj z = x := congrArg (fun a : Arrow C => a.left) e
    obtain rfl := (starFunctor_obj_eq_iff z).1 hz
    match w, n, hn, e with
    | .right (.right g), n, hn, e =>
      obtain ⟨⟨⟨⟨⟩⟩, y, f⟩, hy⟩ := f
      obtain ⟨⟨⟨⟨⟩⟩, y', g⟩, hy'⟩ := g
      obtain rfl : y' = y := congrArg (fun a : Arrow C => a.right) e
      obtain rfl : g = f := eq_of_heq (heq_of_arrow_mk_eq e)
      exact right_mem_vertices hn
    | .right (.left _), n, hn, e =>
      exact (f.property (congrArg (fun a : Arrow C => a.right) e).symm).elim
    | .left _, n, _, _ => exact (Join.false_of_right_to_left n).elim

/-- On the simplices with the vertex `pt`, the map from the star to the nerve of `C` reflects the
face relation. -/
theorem starMap_le_iff {s t : Bd (StarCat x)} (hs : StarCat.pt x ∈ vertices s)
    (ht : StarCat.pt x ∈ vertices t) : starMap x s ≤ starMap x t ↔ s ≤ t := by
  refine ⟨fun h => ?_, fun h => bdMap_mono _ h⟩
  rw [bd_le_iff_arrows_subset] at h ⊢
  have hv : vertices s ⊆ vertices t := by
    intro z hz
    match z, hz with
    | .right (.left _), _ => exact ht
    | .left f, hz =>
      exact (below_mem_vertices_iff ht f).2 (h ((below_mem_vertices_iff hs f).1 hz))
    | .right (.right f), hz =>
      exact (above_mem_vertices_iff ht f).2 (h ((above_mem_vertices_iff hs f).1 hz))
  rintro ⟨z, w, m⟩ hm
  change z ⟶ w at m
  rcases exists_mem_arrows (hv (left_mem_vertices hm)) (hv (right_mem_vertices hm)) with
    ⟨n, hn⟩ | ⟨n, hn⟩
  · have h₁ : Arrow.mk ((starFunctor x).map m) ∈ arrows (starMap x t) :=
      h (by rw [starMap, arrows_bdMap]; exact ⟨_, hm, rfl⟩)
    have h₂ : Arrow.mk ((starFunctor x).map n) ∈ arrows (starMap x t) := by
      rw [starMap, arrows_bdMap]
      exact ⟨_, hn, rfl⟩
    obtain rfl : m = n := (starFunctor x).map_injective (eq_of_mem_arrows h₁ h₂)
    exact hn
  · obtain rfl : z = w := IsAcyclicCat.obj_eq m n
    obtain rfl : m = n := Subsingleton.elim _ _
    exact hn

/-- The object of the star over a vertex of a simplex of `C` with the vertex `x`: the arrow of the
simplex between this vertex and `x`. -/
inductive IsStarLift {n : ℕ} (s : Fin (n + 1) ⥤ C) (p : Fin (n + 1)) :
    Fin (n + 1) → StarCat (s.obj p) → Prop
  | below (k : Fin (n + 1)) (h : k ≤ p) (hk : s.obj k ≠ s.obj p) :
    IsStarLift s p k (StarCat.below (s.map (homOfLE h)) hk)
  | pt : IsStarLift s p p (StarCat.pt _)
  | above (k : Fin (n + 1)) (h : p ≤ k) (hk : s.obj k ≠ s.obj p) :
    IsStarLift s p k (StarCat.above (s.map (homOfLE h)) hk)

omit [IsAcyclicCat C] in
theorem IsStarLift.exists {n : ℕ} (s : Fin (n + 1) ⥤ C) (p : Fin (n + 1))
    (hs : Function.Injective s.obj) (k : Fin (n + 1)) : ∃ z, IsStarLift s p k z := by
  rcases lt_trichotomy k p with h | rfl | h
  · exact ⟨_, .below k h.le fun e => h.ne (hs e)⟩
  · exact ⟨_, .pt⟩
  · exact ⟨_, .above k h.le fun e => h.ne' (hs e)⟩

omit [IsAcyclicCat C] in
theorem IsStarLift.obj_eq {n : ℕ} {s : Fin (n + 1) ⥤ C} {p k : Fin (n + 1)}
    {z : StarCat (s.obj p)} (h : IsStarLift s p k z) : (starFunctor _).obj z = s.obj k := by
  cases h <;> rfl

omit [IsAcyclicCat C] in
theorem IsStarLift.exists_map {n : ℕ} {s : Fin (n + 1) ⥤ C} {p k l : Fin (n + 1)}
    {z w : StarCat (s.obj p)} (hz : IsStarLift s p k z) (hw : IsStarLift s p l w) (hkl : k ≤ l) :
    ∃ m : z ⟶ w, (starFunctor _).map m ≍ s.map (homOfLE hkl) := by
  cases hz with
  | below k h hk => cases hw with
    | below l h' hl =>
      refine ⟨(Join.inclLeft _ _).map (ObjectProperty.homMk
        (Over.homMk (s.map (homOfLE hkl)) ?_)), HEq.rfl⟩
      exact (s.map_comp _ _).symm.trans (congrArg s.map (Subsingleton.elim _ _))
    | pt => exact ⟨Join.edge _ _, HEq.rfl⟩
    | above l h' hl => exact ⟨Join.edge _ _, heq_of_eq (s.map_comp _ _).symm⟩
  | pt => cases hw with
    | below l h' hl => exact (hl (congrArg s.obj (le_antisymm h' hkl))).elim
    | pt => exact ⟨𝟙 _, heq_of_eq (s.map_id _).symm⟩
    | above l h' hl => exact ⟨(Join.inclRight _ _).map (Join.edge _ _), HEq.rfl⟩
  | above k h hk => cases hw with
    | below l h' hl => exact (hk (congrArg s.obj (le_antisymm (hkl.trans h') h))).elim
    | pt => exact (hk (congrArg s.obj (le_antisymm hkl h))).elim
    | above l h' hl =>
      refine ⟨(Join.inclRight _ _).map ((Join.inclRight _ _).map (ObjectProperty.homMk
        (Under.homMk (s.map (homOfLE hkl)) ?_))), HEq.rfl⟩
      exact (s.map_comp _ _).symm.trans (congrArg s.map (Subsingleton.elim _ _))

/-- Every nondegenerate simplex of the nerve of `C` with the vertex `x` comes from the star. -/
theorem exists_starMap_eq {t : Bd C} (ht : x ∈ vertices t) : ∃ s, starMap x s = t := by
  obtain ⟨n, ⟨s, hs⟩, rfl⟩ := t.mk_surjective
  obtain ⟨p, rfl⟩ := ht
  change Fin (n + 1) at p
  have hinj := (mem_nonDegenerate_iff_injective s).1 hs
  choose z hz using IsStarLift.exists s p hinj
  choose m hm using fun (k l : Fin (n + 1)) (h : k ≤ l) => (hz k).exists_map (hz l) h
  let F : Fin (n + 1) ⥤ StarCat (s.obj p) := Functor.Faithful.div s (starFunctor _) z
    (fun k => (hz k).obj_eq) (fun f => m _ _ (leOfHom f)) (hm _ _ _)
  have hF : F ⋙ starFunctor _ = s := Functor.Faithful.div_comp ..
  refine ⟨N.mk (X := nerve _) (n := n) F ?_, ?_⟩
  · refine (mem_nonDegenerate_iff_injective (C := StarCat (s.obj p)) (n := n) F).2 fun k l h => ?_
    apply hinj
    rw [← hF]
    exact congrArg (starFunctor _).obj h
  · have key (s' : (nerve C) _⦋n⦌) (h : s' = s) (hs' : s' ∈ (nerve C).nonDegenerate n) :
        N.mk s' hs' = N.mk s hs := by
      subst h
      rfl
    exact key _ hF _

/-- **The star of an object.** The simplices of the nerve of `C_{< x} ⋆ 1 ⋆ C_{> x}` with the vertex
`pt` correspond to the simplices of the nerve of `C` with the vertex `x`. -/
noncomputable def starOrderIso (x : C) :
    {s : Bd (StarCat x) // StarCat.pt x ∈ vertices s} ≃o {t : Bd C // x ∈ vertices t} :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun s => ⟨starMap x s, pt_mem_vertices_iff.1 s.2⟩) fun s t => starMap_le_iff s.2 t.2)
    fun ⟨t, ht⟩ => by
      obtain ⟨s, rfl⟩ := exists_starMap_eq ht
      exact ⟨⟨s, pt_mem_vertices_iff.2 ht⟩, rfl⟩

@[simp]
theorem coe_starOrderIso (s : {s : Bd (StarCat x) // StarCat.pt x ∈ vertices s}) :
    (starOrderIso x s : Bd C) = starMap x s := rfl

end Star

section Link

variable {x : C}

/-- The inclusion of `C_{< x} ⋆ C_{> x}` in `C_{< x} ⋆ 1 ⋆ C_{> x}`. -/
def linkInclusion (x : C) : LinkCat x ⥤ StarCat x where
  obj z := match z with
    | .left f => .left f
    | .right g => .right (.right g)
  map {z w} m := match z, w, m with
    | .left _, .left _, m => (Join.inclLeft _ _).map m.down
    | .left _, .right _, _ => Join.edge _ _
    | .right _, .right _, m => (Join.inclRight _ _).map ((Join.inclRight _ _).map m.down)
  map_id z := match z with
    | .left _ => rfl
    | .right _ => rfl
  map_comp {z w t} m n := match z, w, t, m, n with
    | .left _, .left _, .left _, _, _ => rfl
    | .left _, .left _, .right _, _, _ => rfl
    | .left _, .right _, .right _, _, _ => rfl
    | .right _, .right _, .right _, _, _ => rfl

theorem linkInclusion_obj_injective : Function.Injective (linkInclusion x).obj := by
  intro z w h
  match z, w, h with
  | .left _, .left _, h => cases h; rfl
  | .right _, .right _, h => cases h; rfl

theorem linkInclusion_obj_ne_pt (z : LinkCat x) : (linkInclusion x).obj z ≠ StarCat.pt x := by
  intro h
  match z, h with
  | .left _, h => cases h
  | .right _, h => cases h

/-- The objects of the star other than `pt` are the objects of the link. -/
theorem exists_linkInclusion_obj_eq {z : StarCat x} (hz : z ≠ StarCat.pt x) :
    ∃ w, (linkInclusion x).obj w = z :=
  match z, hz with
  | .left f, _ => ⟨.left f, rfl⟩
  | .right (.left _), h => (h rfl).elim
  | .right (.right f), _ => ⟨.right f, rfl⟩

/-- The inclusion of the link in the star is fully faithful. -/
def linkInclusionFullyFaithful (x : C) : (linkInclusion x).FullyFaithful where
  preimage {z w} m := match z, w, m with
    | .left _, .left _, m => ⟨m.down⟩
    | .left _, .right _, _ => Join.edge _ _
    | .right _, .right _, m => ⟨m.down.down⟩
  map_preimage {z w} m := match z, w, m with
    | .left _, .left _, _ => rfl
    | .left _, .right _, _ => rfl
    | .right _, .right _, _ => rfl
  preimage_map {z w} m := match z, w, m with
    | .left _, .left _, _ => rfl
    | .left _, .right _, _ => rfl
    | .right _, .right _, _ => rfl

/-- The functor `C_{< x} ⋆ C_{> x} ⥤ C`: it sends `y ⟶ x` to `y` and `x ⟶ z` to `z`. -/
def linkFunctor (x : C) : LinkCat x ⥤ C := linkInclusion x ⋙ starFunctor x

variable [IsAcyclicCat C]

theorem linkInclusion_reflects ⦃z w : LinkCat x⦄ (m : z ⟶ w)
    (h : (linkInclusion x).obj z = (linkInclusion x).obj w) : MorphismProperty.identities _ m :=
  (identities_iff m).2 (linkInclusion_obj_injective h)

theorem linkFunctor_reflects ⦃z w : LinkCat x⦄ (m : z ⟶ w)
    (h : (linkFunctor x).obj z = (linkFunctor x).obj w) : MorphismProperty.identities _ m :=
  linkInclusion_reflects m ((identities_iff _).1
    (starFunctor_reflects ((linkInclusion x).map m) h))

/-- The map of the simplices of the link to the simplices of the nerve of `C`. -/
def linkMap (x : C) : Bd (LinkCat x) → Bd C := bdMap (linkFunctor x) linkFunctor_reflects

/-- The inclusion of the simplices of the link in the simplices of the star. -/
def linkIncl (x : C) : Bd (LinkCat x) → Bd (StarCat x) :=
  bdMap (linkInclusion x) linkInclusion_reflects

theorem starMap_linkIncl (s : Bd (LinkCat x)) : starMap x (linkIncl x s) = linkMap x s := rfl

theorem linkIncl_le_iff {s t : Bd (LinkCat x)} : linkIncl x s ≤ linkIncl x t ↔ s ≤ t := by
  refine ⟨fun h => ?_, fun h => bdMap_mono _ h⟩
  rw [bd_le_iff_arrows_subset] at h ⊢
  intro a ha
  have h' : (linkInclusion x).mapArrow.obj a ∈ arrows (linkIncl x t) :=
    h (by rw [linkIncl, arrows_bdMap]; exact ⟨a, ha, rfl⟩)
  rw [linkIncl, arrows_bdMap] at h'
  obtain ⟨⟨z, w, n⟩, hn, e⟩ := h'
  obtain ⟨z', w', m⟩ := a
  obtain rfl : z = z' := linkInclusion_obj_injective (congrArg (fun a : Arrow _ => a.left) e)
  obtain rfl : w = w' := linkInclusion_obj_injective (congrArg (fun a : Arrow _ => a.right) e)
  obtain rfl : n = m := (linkInclusionFullyFaithful x).map_injective
    (eq_of_heq (heq_of_arrow_mk_eq e))
  exact hn

/-- `IsPuncture s t` states that the simplex `t` of the link is the simplex `s` of the star without
the vertex `pt`. -/
def IsPuncture (s : Bd (StarCat x)) (t : Bd (LinkCat x)) : Prop :=
  arrows (linkIncl x t) = {a | a ∈ arrows s ∧ a.left ≠ StarCat.pt x ∧ a.right ≠ StarCat.pt x}

theorem IsPuncture.vertices_eq {s : Bd (StarCat x)} {t : Bd (LinkCat x)} (h : IsPuncture s t) :
    vertices (linkIncl x t) = {z | z ∈ vertices s ∧ z ≠ StarCat.pt x} := by
  ext z
  constructor
  · intro hz
    have h' := id_mem_arrows hz
    rw [h] at h'
    exact ⟨id_mem_arrows_iff h'.1, h'.2.1⟩
  · intro hz
    refine id_mem_arrows_iff ?_
    rw [h]
    exact ⟨id_mem_arrows hz.1, hz.2, hz.2⟩

/-- A simplex of the star with a vertex other than `pt` has a puncture. -/
theorem exists_isPuncture {s : Bd (StarCat x)} (hs : ∃ z ∈ vertices s, z ≠ StarCat.pt x) :
    ∃ t, IsPuncture s t := by
  let K : Type := {k : Fin (s.dim + 1) // s.simplex.obj k ≠ StarCat.pt x}
  have : Nonempty K := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hs
    exact ⟨⟨k, hk⟩⟩
  let G : K ⥤ StarCat x :=
    Monotone.functor (f := fun k : K => k.1) (fun _ _ h => h) ⋙ s.simplex
  obtain ⟨F, hF⟩ := exists_comp_eq_of_fullyFaithful (linkInclusionFullyFaithful x) G
    fun k => exists_linkInclusion_obj_eq k.2
  have hz (k : K) : (linkInclusion x).obj (F.obj k) = s.simplex.obj k.1 := Functor.congr_obj hF k
  have hinj : Function.Injective F.obj := fun k l h => by
    have h' := congrArg (linkInclusion x).obj h
    rw [hz k, hz l] at h'
    exact Subtype.ext (injective_simplex_obj s h')
  obtain ⟨t, ht⟩ := exists_arrows_eq F hinj
  have harr (k l : K) (h : k ≤ l) : (linkInclusion x).mapArrow.obj (Arrow.mk (F.map (homOfLE h))) =
      Arrow.mk (s.simplex.map (homOfLE (show k.1 ≤ l.1 from h))) := by
    change Arrow.mk ((F ⋙ linkInclusion x).map (homOfLE h)) = _
    rw [hF]
    rfl
  refine ⟨t, ?_⟩
  rw [IsPuncture, linkIncl, arrows_bdMap, ht]
  ext a
  constructor
  · rintro ⟨_, ⟨k, l, h, rfl⟩, rfl⟩
    rw [harr]
    exact ⟨⟨k.1, l.1, h, rfl⟩, k.2, l.2⟩
  · rintro ⟨⟨k, l, h, rfl⟩, hk, hl⟩
    exact ⟨_, ⟨⟨k, hk⟩, ⟨l, hl⟩, h, rfl⟩, harr ⟨k, hk⟩ ⟨l, hl⟩ h⟩

/-- The position of an object of the link relative to the middle object of the star, which has
position `1`. -/
def LinkCat.side : LinkCat x → ℕ
  | .left _ => 0
  | .right _ => 2

/-- The arrow to `pt` from an object of the star before `pt`. -/
def LinkCat.toPt : ∀ z : LinkCat x, z.side ≤ 1 → ((linkInclusion x).obj z ⟶ StarCat.pt x)
  | .left _, _ => Join.edge _ _
  | .right _, h => absurd h (by simp [LinkCat.side])

/-- The arrow from `pt` to an object of the star behind `pt`. -/
def LinkCat.fromPt : ∀ z : LinkCat x, 1 ≤ z.side → (StarCat.pt x ⟶ (linkInclusion x).obj z)
  | .left _, h => absurd h (by simp [LinkCat.side])
  | .right _, _ => (Join.inclRight _ _).map (Join.edge _ _)

omit [IsAcyclicCat C] in
theorem LinkCat.side_le {z w : LinkCat x} (m : z ⟶ w) : z.side ≤ w.side :=
  match z, w, m with
  | .left _, .left _, _ => le_rfl
  | .left _, .right _, _ => Nat.zero_le _
  | .right _, .right _, _ => le_rfl

omit [IsAcyclicCat C] in
theorem LinkCat.side_ne_one (z : LinkCat x) : z.side ≠ 1 := by
  cases z <;> simp [LinkCat.side]

omit [IsAcyclicCat C] in
/-- Arrows from the objects before `pt` to the objects behind `pt` are unique. -/
theorem LinkCat.subsingleton_hom {z w : LinkCat x} (hz : z.side ≤ 1) (hw : 1 ≤ w.side) :
    Subsingleton ((linkInclusion x).obj z ⟶ (linkInclusion x).obj w) :=
  match z, w, hz, hw with
  | .left f, .right _, _, _ => inferInstanceAs (Subsingleton (Join.left f ⟶ Join.right _))
  | .left _, .left _, _, h => absurd h (by simp [LinkCat.side])
  | .right _, _, h, _ => absurd h (by simp [LinkCat.side])

/-- The places of a simplex of the link with one more place `none` for the vertex `pt`. -/
def Places (t : Bd (LinkCat x)) : Type := Option (Fin (t.dim + 1))

/-- The order of the places: `none` lies behind the objects of `C_{< x}` and before those of
`C_{> x}`. -/
def Places.key (t : Bd (LinkCat x)) : Places t → ℕ ×ₗ ℕ
  | none => toLex (1, 0)
  | some j => toLex (LinkCat.side (t.simplex.obj j), j)

omit [IsAcyclicCat C] in
theorem Places.key_injective (t : Bd (LinkCat x)) : Function.Injective (Places.key t) := by
  intro a b h
  match a, b, h with
  | none, none, _ => rfl
  | none, some j, h => exact absurd (congrArg (fun p => (ofLex p).1) h).symm (LinkCat.side_ne_one _)
  | some i, none, h => exact absurd (congrArg (fun p => (ofLex p).1) h) (LinkCat.side_ne_one _)
  | some i, some j, h => exact congrArg some (Fin.ext (congrArg (fun p => (ofLex p).2) h))

noncomputable instance (t : Bd (LinkCat x)) : LinearOrder (Places t) :=
  LinearOrder.lift' (Places.key t) (Places.key_injective t)

instance (t : Bd (LinkCat x)) : Finite (Places t) := inferInstanceAs (Finite (Option _))

instance (t : Bd (LinkCat x)) : Nonempty (Places t) := ⟨none⟩

omit [IsAcyclicCat C] in
theorem Places.some_le_some {t : Bd (LinkCat x)} {i j : Fin (t.dim + 1)} :
    (show Places t from some i) ≤ (show Places t from some j) ↔ i ≤ j := by
  refine Prod.Lex.toLex_le_toLex.trans ?_
  constructor
  · rintro (h | h)
    · by_contra hij
      exact absurd (LinkCat.side_le (t.simplex.map (homOfLE (not_le.1 hij).le))) (not_le.2 h)
    · exact h.2
  · intro h
    exact (LinkCat.side_le (t.simplex.map (homOfLE h))).lt_or_eq.imp id fun h' => ⟨h', h⟩

omit [IsAcyclicCat C] in
theorem Places.some_le_none {t : Bd (LinkCat x)} {i : Fin (t.dim + 1)}
    (h : (show Places t from some i) ≤ (show Places t from none)) :
    LinkCat.side (t.simplex.obj i) ≤ 1 :=
  (Prod.Lex.toLex_le_toLex.1 (show toLex (_, _) ≤ toLex (_, _) from h)).elim le_of_lt
    fun h => h.1.le

omit [IsAcyclicCat C] in
theorem Places.none_le_some {t : Bd (LinkCat x)} {i : Fin (t.dim + 1)}
    (h : (show Places t from none) ≤ (show Places t from some i)) :
    1 ≤ LinkCat.side (t.simplex.obj i) :=
  (Prod.Lex.toLex_le_toLex.1 (show toLex (_, _) ≤ toLex (_, _) from h)).elim le_of_lt
    fun h => h.1.le

/-- The chain of the star that arises from a chain of the link by inserting `pt`. -/
noncomputable def placesFunctor (t : Bd (LinkCat x)) : Places t ⥤ StarCat x where
  obj a := match a with
    | none => StarCat.pt x
    | some j => (linkInclusion x).obj (t.simplex.obj j)
  map {a b} f := match a, b, f with
    | none, none, _ => 𝟙 _
    | none, some _, f => LinkCat.fromPt _ (Places.none_le_some (leOfHom f))
    | some _, none, f => LinkCat.toPt _ (Places.some_le_none (leOfHom f))
    | some _, some _, f => (linkInclusion x).map
      (t.simplex.map (homOfLE (Places.some_le_some.1 (leOfHom f))))
  map_id a := match a with
    | none => rfl
    | some _ => (congrArg (linkInclusion x).map (t.simplex.map_id _)).trans
      ((linkInclusion x).map_id _)
  map_comp {a b c} f g := match a, b, c, f, g with
    | none, _, _, _, _ => Subsingleton.elim (α := StarCat.pt x ⟶ _) _ _
    | some _, _, none, _, _ => Subsingleton.elim (α := _ ⟶ StarCat.pt x) _ _
    | some _, none, some _, f, g =>
      (LinkCat.subsingleton_hom (Places.some_le_none (leOfHom f))
        (Places.none_le_some (leOfHom g))).elim _ _
    | some _, some _, some _, f, g => (congrArg (linkInclusion x).map
      (t.simplex.map_comp (homOfLE (Places.some_le_some.1 (leOfHom f)))
        (homOfLE (Places.some_le_some.1 (leOfHom g))))).trans ((linkInclusion x).map_comp _ _)

theorem placesFunctor_injective (t : Bd (LinkCat x)) :
    Function.Injective (placesFunctor t).obj := by
  intro a b h
  match a, b, h with
  | none, none, _ => rfl
  | none, some _, h => exact (linkInclusion_obj_ne_pt _ h.symm).elim
  | some _, none, h => exact (linkInclusion_obj_ne_pt _ h).elim
  | some i, some j, h =>
    exact congrArg some (injective_simplex_obj t (linkInclusion_obj_injective h))

/-- Every simplex of the link is the puncture of a simplex of the star with the vertex `pt`. -/
theorem exists_isPuncture' (t : Bd (LinkCat x)) :
    ∃ s, StarCat.pt x ∈ vertices s ∧ IsPuncture s t := by
  obtain ⟨s, hs⟩ := exists_arrows_eq (placesFunctor t) (placesFunctor_injective t)
  refine ⟨s, id_mem_arrows_iff ?_, ?_⟩
  · rw [hs]
    exact ⟨none, none, le_rfl, rfl⟩
  · rw [IsPuncture, linkIncl, arrows_bdMap, hs]
    ext a
    constructor
    · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
      exact ⟨⟨some i, some j, Places.some_le_some.2 h, rfl⟩, linkInclusion_obj_ne_pt _,
        linkInclusion_obj_ne_pt _⟩
    · rintro ⟨⟨k, l, h, rfl⟩, hk, hl⟩
      match k, l, h, hk, hl with
      | none, _, _, hk, _ => exact (hk rfl).elim
      | some _, none, _, _, hl => exact (hl rfl).elim
      | some i, some j, h, _, _ => exact ⟨_, ⟨i, j, Places.some_le_some.1 h, rfl⟩, rfl⟩

/-- The face relation of simplices of the star with the vertex `pt` is that of their punctures. -/
theorem IsPuncture.le_iff {s s' : Bd (StarCat x)} {t t' : Bd (LinkCat x)} (h : IsPuncture s t)
    (h' : IsPuncture s' t') (hs' : StarCat.pt x ∈ vertices s') :
    t ≤ t' ↔ s ≤ s' := by
  rw [← linkIncl_le_iff, bd_le_iff_arrows_subset, bd_le_iff_arrows_subset]
  constructor
  · intro hle
    have hv : vertices s ⊆ vertices s' := by
      intro z hz
      by_cases hz' : z = StarCat.pt x
      · exact hz' ▸ hs'
      · have h₁ : z ∈ vertices (linkIncl x t) := by
          rw [h.vertices_eq]
          exact ⟨hz, hz'⟩
        have h₂ := id_mem_arrows_iff (hle (id_mem_arrows h₁))
        rw [h'.vertices_eq] at h₂
        exact h₂.1
    rintro ⟨z, w, m⟩ hm
    change z ⟶ w at m
    by_cases hc : z ≠ StarCat.pt x ∧ w ≠ StarCat.pt x
    · have h₁ : Arrow.mk m ∈ arrows (linkIncl x t) := by
        rw [h]
        exact ⟨hm, hc⟩
      have h₂ := hle h₁
      rw [h'] at h₂
      exact h₂.1
    · have : Subsingleton (z ⟶ w) := by
        by_cases hz : z = StarCat.pt x
        · subst hz
          infer_instance
        · obtain rfl : w = StarCat.pt x := by tauto
          infer_instance
      rcases exists_mem_arrows (hv (left_mem_vertices hm)) (hv (right_mem_vertices hm)) with
        ⟨n, hn⟩ | ⟨n, hn⟩
      · obtain rfl : m = n := Subsingleton.elim _ _
        exact hn
      · obtain rfl : z = w := IsAcyclicCat.obj_eq m n
        obtain rfl : m = n := Subsingleton.elim _ _
        exact hn
  · intro hle
    rw [h, h']
    exact fun a ha => ⟨hle ha.1, ha.2⟩

/-- A nondegenerate simplex of positive dimension has a vertex other than a given object. -/
theorem exists_mem_vertices_ne {s : Bd C} (h0 : s.dim ≠ 0) (c : C) : ∃ z ∈ vertices s, z ≠ c := by
  by_contra! h
  have h₁ : vertices s ⊆ {c} := h
  have h₂ := Set.ncard_le_ncard h₁
  rw [ncard_vertices, Set.ncard_singleton] at h₂
  omega

theorem IsPuncture.dim_eq {s : Bd (StarCat x)} {t : Bd (LinkCat x)} (h : IsPuncture s t)
    (hs : StarCat.pt x ∈ vertices s) : s.dim = t.dim + 1 := by
  have h₁ := ncard_vertices (linkIncl x t)
  have h₂ : vertices (linkIncl x t) = vertices s \ {StarCat.pt x} := h.vertices_eq
  have h₃ := Set.ncard_sdiff_singleton_add_one hs (Set.finite_range _)
  rw [← h₂, h₁, ncard_vertices] at h₃
  change t.dim + 1 + 1 = _ at h₃
  omega

/-- The simplices of the nerve of `C` of positive dimension with the vertex `x`. -/
abbrev CofaceAt (x : C) : Type max u v := {s : Bd C // x ∈ vertices s ∧ s.dim ≠ 0}

/-- A simplex of the link is the puncture of a unique simplex of the star with the vertex `pt`. -/
theorem existsUnique_isPuncture (t : Bd (LinkCat x)) :
    ∃! s : Bd (StarCat x), StarCat.pt x ∈ vertices s ∧ IsPuncture s t := by
  obtain ⟨s, hs, h⟩ := exists_isPuncture' t
  exact ⟨s, ⟨hs, h⟩, fun s' h' => le_antisymm ((h'.2.le_iff h hs).1 le_rfl)
    ((h.le_iff h'.2 h'.1).1 le_rfl)⟩

/-- The simplex of the star that arises from a simplex of the link by adding the vertex `pt`. -/
noncomputable def addPt (t : Bd (LinkCat x)) : Bd (StarCat x) := (exists_isPuncture' t).choose

theorem pt_mem_addPt (t : Bd (LinkCat x)) : StarCat.pt x ∈ vertices (addPt t) :=
  (exists_isPuncture' t).choose_spec.1

theorem isPuncture_addPt (t : Bd (LinkCat x)) : IsPuncture (addPt t) t :=
  (exists_isPuncture' t).choose_spec.2

theorem dim_addPt (t : Bd (LinkCat x)) : (addPt t).dim = t.dim + 1 :=
  (isPuncture_addPt t).dim_eq (pt_mem_addPt t)

/-- **The link of an object.** The nondegenerate simplices of the nerve of `C_{< x} ⋆ C_{> x}`
correspond to the nondegenerate simplices of the nerve of `C` of positive dimension with the vertex
`x`; the bijection preserves and reflects the face relation. -/
noncomputable def linkOrderIso (x : C) : Bd (LinkCat x) ≃o CofaceAt x :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun t => ⟨starMap x (addPt t), pt_mem_vertices_iff.1 (pt_mem_addPt t), by
      change (addPt t).dim ≠ 0
      rw [dim_addPt]
      exact Nat.succ_ne_zero _⟩)
    fun t t' => (starMap_le_iff (pt_mem_addPt t) (pt_mem_addPt t')).trans
      ((isPuncture_addPt t).le_iff (isPuncture_addPt t') (pt_mem_addPt t')).symm)
    fun ⟨s, hs, h0⟩ => by
      obtain ⟨s, rfl⟩ := exists_starMap_eq hs
      have hs' := pt_mem_vertices_iff.2 hs
      obtain ⟨t, ht⟩ := exists_isPuncture (exists_mem_vertices_ne (s := s) h0 (StarCat.pt x))
      refine ⟨t, Subtype.ext (congrArg (starMap x) ?_)⟩
      exact le_antisymm (((isPuncture_addPt t).le_iff ht hs').1 le_rfl)
        ((ht.le_iff (isPuncture_addPt t) (pt_mem_addPt t)).1 le_rfl)

theorem coe_linkOrderIso (t : Bd (LinkCat x)) : (linkOrderIso x t : Bd C) = starMap x (addPt t) :=
  rfl

/-- A simplex of the link has one dimension less than the corresponding simplex with the vertex
`x`. -/
theorem dim_linkOrderIso (t : Bd (LinkCat x)) : (linkOrderIso x t : Bd C).dim = t.dim + 1 :=
  dim_addPt t

/-- The image of a simplex of the link in `C` consists of the arrows of the corresponding simplex
that neither start nor end at `x`: it is the face opposite to the vertex `x`. -/
theorem arrows_linkOrderIso (t : Bd (LinkCat x)) :
    arrows (linkMap x t) = {a | a ∈ arrows (linkOrderIso x t : Bd C) ∧ a.left ≠ x ∧
      a.right ≠ x} := by
  rw [← starMap_linkIncl, coe_linkOrderIso, starMap, arrows_bdMap, arrows_bdMap,
    isPuncture_addPt t]
  ext a
  constructor
  · rintro ⟨b, ⟨hb, hl, hr⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, fun h => hl ((starFunctor_obj_eq_iff _).1 h),
      fun h => hr ((starFunctor_obj_eq_iff _).1 h)⟩
  · rintro ⟨⟨b, hb, rfl⟩, hl, hr⟩
    exact ⟨b, ⟨hb, fun h => hl ((starFunctor_obj_eq_iff _).2 h),
      fun h => hr ((starFunctor_obj_eq_iff _).2 h)⟩, rfl⟩

end Link

end TopComb.AcyclicCat
