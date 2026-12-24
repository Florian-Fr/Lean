module

public import TopComb.Shelling.Lexicographic
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Lexicographic shellability of an acyclic category with an augmentation

Let `D` be a finite acyclic category, and let `C` be the category that arises from `D` by adding an
initial object `s` and a terminal object `t`. Labelings of the indecomposable arrows of `C` give
orders on the maximal simplices of the nerve of `D`.

Here `C` is any acyclic category with an initial object `s` and a terminal object `t`, and the
inclusion is a full and faithful functor `F : D ⥤ C` that has all objects except `s` and `t` in its
image (`TopComb.AcyclicCat.IsInterior`). For instance `C` is
`CategoryTheory.WithInitial (CategoryTheory.WithTerminal D)`
(`TopComb.AcyclicCat.isInterior_augmentation`). For a saturated chain `c` from `s` to `t` in `C`,
`TopComb.AcyclicCat.interiorSimplex` is the maximal simplex of the nerve of `D` whose vertices are
the inner objects of `c`.

## Main results

* `TopComb.AcyclicCat.HasImprovements.isShelling_interior`, `isSpanning_interior_iff`: the shelling
  and its spanning simplices.
* `TopComb.AcyclicCat.isLexLabeling_iff_isShelling_interior`: the converse.
* `TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge_interior`,
  `exists_cohomologyBasis_interior`: the homotopy type and a basis of the cohomology.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.4, pp. 223–224.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial ContinuousMap

universe w' w v u

namespace TopComb.AcyclicCat

open ArrowChain

section Interior

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] {s t : C}

/-- The image of the functor `F : D ⥤ C` on objects consists of all objects except `s` and `t`. If
`F` is full and faithful, `C` arises from `D` by adding the objects `s` and `t`. -/
structure IsInterior (F : D ⥤ C) (s t : C) : Prop where
  /-- An object is in the image if and only if it is neither `s` nor `t`. -/
  exists_iff (x : C) : (∃ d, F.obj d = x) ↔ x ≠ s ∧ x ≠ t

variable {F : D ⥤ C} [F.Full] [F.Faithful] (hF : IsInterior F s t)

/-- The category `D` is equivalent to the category `C ∖ {s, t}`. -/
noncomputable def IsInterior.equivalence : D ≌ Deletion C {s, t} :=
  let G : D ⥤ Deletion C {s, t} := ObjectProperty.lift _ F fun d =>
    not_or.mpr ((hF.exists_iff _).mp ⟨d, rfl⟩)
  have : G.EssSurj := ⟨fun x => by
    obtain ⟨d, hd⟩ := (hF.exists_iff x.obj).mpr (not_or.mp x.property)
    exact ⟨d, ⟨eqToIso (ObjectProperty.FullSubcategory.ext hd)⟩⟩⟩
  have : G.Faithful := ⟨fun h => F.map_injective (congrArg (·.hom) h)⟩
  have : G.Full := ⟨fun g => ⟨F.preimage g.hom, ObjectProperty.hom_ext _ (F.map_preimage g.hom)⟩⟩
  have : G.IsEquivalence := {}
  G.asEquivalence

theorem IsInterior.obj_equivalence (d : D) : (hF.equivalence.functor.obj d).obj = F.obj d := rfl

include hF in
theorem IsInterior.nonempty_deletion [Nonempty D] : Nonempty (Deletion C {s, t}) :=
  ⟨hF.equivalence.functor.obj (Classical.arbitrary D)⟩

variable [IsAcyclicCat C] [IsAcyclicCat D]

/-- The simplices of the nerve of `D` are the simplices of the nerve of `C ∖ {s, t}`. -/
noncomputable def IsInterior.simplicesIso : (nerve D).N ≃o (nerve (Deletion C {s, t})).N :=
  N.orderIsoOfIso (nerveIsoOfEquivalence hF.equivalence)

theorem IsInterior.dim_simplicesIso (x : (nerve D).N) : (hF.simplicesIso x).dim = x.dim := rfl

omit [F.Faithful] [IsAcyclicCat C] in
/-- An object of `D` is determined by its image. -/
theorem obj_injective_of_full : Function.Injective F.obj := fun _ _ h =>
  IsAcyclicCat.obj_eq (F.preimage (eqToHom h)) (F.preimage (eqToHom h.symm))

theorem IsInterior.mem_vert_simplicesIso {x : (nerve D).N}
    {y : (nerve (Deletion C {s, t})) _⦋0⦌} {z : (nerve D) _⦋0⦌}
    (h : F.obj (z.obj 0) = (y.obj 0).obj) :
    y ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).vert (hF.simplicesIso x) ↔
      z ∈ (nFaceLabeling (nerve D)).vert x := by
  rw [mem_vert_nerve, mem_vert_nerve]
  refine exists_congr fun i => ⟨fun h' => obj_injective_of_full (F := F) ?_, fun h' => ?_⟩
  · exact (congrArg ObjectProperty.FullSubcategory.obj h').trans h.symm
  · exact ObjectProperty.FullSubcategory.ext ((congrArg F.obj h').trans h)

variable (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t) [Nonempty D]

/-- The simplex of the nerve of `D` that corresponds to a saturated chain from `s` to `t` in `C`:
its vertices are the inner objects of the chain. -/
noncomputable def interiorSimplex (c : SaturatedChain s t) : (nerve D).N :=
  have := hF.nonempty_deletion
  hF.simplicesIso.symm (chainSimplex hs ht c)

theorem simplicesIso_interiorSimplex [Nonempty (Deletion C {s, t})] (c : SaturatedChain s t) :
    hF.simplicesIso (interiorSimplex hF hs ht c) = chainSimplex hs ht c :=
  hF.simplicesIso.apply_symm_apply _

theorem interiorSimplex_injective : Function.Injective (interiorSimplex hF hs ht) :=
  have := hF.nonempty_deletion
  hF.simplicesIso.symm.injective.comp (chainSimplex_injective hs ht)

/-- The dimension of the simplex is the number of arrows of the chain minus `2`. -/
theorem dim_interiorSimplex (c : SaturatedChain s t) :
    (interiorSimplex hF hs ht c).dim + 2 = c.1.length := by
  have := hF.nonempty_deletion
  rw [← hF.dim_simplicesIso, simplicesIso_interiorSimplex, dim_chainSimplex]

/-- The vertices of the simplex of a chain are its inner objects. -/
theorem mem_vert_interiorSimplex {c : SaturatedChain s t} {z : (nerve D) _⦋0⦌} :
    z ∈ (nFaceLabeling (nerve D)).vert (interiorSimplex hF hs ht c) ↔
      F.obj (z.obj 0) ∈ c.1.objs := by
  have := hF.nonempty_deletion
  have h := hF.mem_vert_simplicesIso (x := interiorSimplex hF hs ht c)
    (y := ComposableArrows.mk₀ (hF.equivalence.functor.obj (z.obj 0))) (z := z) rfl
  rw [simplicesIso_interiorSimplex] at h
  exact h.symm.trans (mem_vert_chainSimplex hs ht)

/-- The simplices of the saturated chains are exactly the maximal simplices. -/
theorem isMax_iff_exists_interiorSimplex [Finite C] {x : (nerve D).N} :
    IsMax x ↔ ∃ c, interiorSimplex hF hs ht c = x := by
  have := hF.nonempty_deletion
  rw [← hF.simplicesIso.isMax_apply, isMax_iff_exists_chainSimplex hs ht]
  exact exists_congr fun c => (hF.simplicesIso.symm_apply_eq).symm

omit [Nonempty D] in
theorem card_vert_simplicesIso_symm (x : (nerve (Deletion C {s, t})).N) :
    ((nFaceLabeling (nerve D)).vert (hF.simplicesIso.symm x)).card =
      ((nFaceLabeling (nerve (Deletion C {s, t}))).vert x).card := by
  rw [card_vert_nFaceLabeling, card_vert_nFaceLabeling, ← hF.dim_simplicesIso,
    OrderIso.apply_symm_apply]

/-- A list of saturated chains gives a shelling of the nerve of `D` if and only if it gives a
shelling of the nerve of `C ∖ {s, t}`. -/
theorem isShelling_interiorSimplex_iff [Nonempty (Deletion C {s, t})] {I : Type w'} [LinearOrder I]
    {e : I → SaturatedChain s t} :
    (nFaceLabeling (nerve D)).IsShelling (fun i => interiorSimplex hF hs ht (e i)) ↔
      (nFaceLabeling (nerve (Deletion C {s, t}))).IsShelling fun i => chainSimplex hs ht (e i) := by
  refine ⟨fun h => ?_, fun h => h.map_orderIso hF.simplicesIso.symm
    (card_vert_simplicesIso_symm hF)⟩
  have h' := h.map_orderIso (L' := nFaceLabeling (nerve (Deletion C {s, t}))) hF.simplicesIso
    fun x => by rw [card_vert_nFaceLabeling, card_vert_nFaceLabeling, hF.dim_simplicesIso]
  convert h' using 2 with i
  exact (simplicesIso_interiorSimplex hF hs ht _).symm

variable {Λ : Type w} [Preorder Λ] {ℓ : ArrowLabeling C Λ} {I : Type w'} [LinearOrder I]
  {e : I ≃ SaturatedChain s t} [Finite C]

/-- **Lexicographic shellings.** Let `ℓ` be a labeling of `C` with improvements, for instance an
EL-labeling or a LEX-labeling. Every linear order of the saturated chains from `s` to `t` in which
`c` comes before `d` whenever the label sequence of `c` lexicographically precedes that of `d` is a
shelling of the nerve of `D`. -/
theorem HasImprovements.isShelling_interior (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) :
    (nFaceLabeling (nerve D)).IsShelling fun i => interiorSimplex hF hs ht (e i) := by
  have := hF.nonempty_deletion
  exact (isShelling_interiorSimplex_iff hF hs ht).mpr (h.isShelling hs ht he)

/-- **The spanning simplices of a lexicographic shelling** are the simplices of the mediocre chains.
-/
theorem HasImprovements.isSpanning_interior_iff (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) {j : I} :
    (nFaceLabeling (nerve D)).IsSpanning (fun i => interiorSimplex hF hs ht (e i)) j ↔
      IsMediocre ℓ (e j).1 := by
  have := hF.nonempty_deletion
  exact ((h.isShelling hs ht he).isSpanning_map_orderIso hF.simplicesIso.symm
    (card_vert_simplicesIso_symm hF)).trans (h.isSpanning_iff hs ht he)

/-- **LEX-labelings and shellings.** Let any two saturated chains of `C` with the same composition
be lexicographically comparable. The lexicographic order of the saturated chains from `s` to `t` is
a shelling of the nerve of `D` if and only if `ℓ` is a LEX-labeling. -/
theorem isLexLabeling_iff_isShelling_interior (hT : IsLexTotal ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) :
    IsLexLabeling ℓ ↔ (nFaceLabeling (nerve D)).IsShelling fun i =>
      interiorSimplex hF hs ht (e i) := by
  have := hF.nonempty_deletion
  exact (isLexLabeling_iff_isShelling hs ht hT he).trans
    (isShelling_interiorSimplex_iff hF hs ht).symm

variable [∀ x y : C, Finite (x ⟶ y)]

include hF hs ht in
/-- The nerve of `D` is shellable if `C` has a labeling with improvements. -/
theorem HasImprovements.isShellable_interior (h : HasImprovements ℓ) :
    (nFaceLabeling (nerve D)).IsShellable := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  exact (h.isShelling_interior hF hs ht he).isShellable

omit [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
theorem HasImprovements.exists_mediocre_interior_iff (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) [Finite C]
    (σ : (nerve D).N) : (∃ c : SaturatedChain s t, IsMediocre ℓ c.1 ∧
      interiorSimplex hF hs ht c = σ) ↔ σ ∈ (nFaceLabeling (nerve D)).spanning fun i =>
        interiorSimplex hF hs ht (e i) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨e.symm c, (h.isSpanning_interior_iff hF hs ht he).mpr (by rwa [e.apply_symm_apply]),
      congrArg _ (e.apply_symm_apply _)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, (h.isSpanning_interior_iff hF hs ht he).mp hi, rfl⟩

include hF hs ht in
/-- **The homotopy type.** The nerve of `D` is homotopy equivalent to a wedge of spheres, with one
sphere of dimension `|c| - 2` for each mediocre saturated chain `c` from `s` to `t` with `|c|`
arrows. -/
theorem HasImprovements.nonempty_homotopyEquiv_sphereWedge_interior (h : HasImprovements ℓ) :
    Nonempty (|nerve D| ≃ₕ TopCat.sphereWedge.{max u v}
      fun c : {c : SaturatedChain s t // IsMediocre ℓ c.1} => c.1.1.length - 2) := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from s)
  have : Nonempty (Fin n) := ⟨e.symm ⟨c₀, h₀⟩⟩
  have hd : (fun c : {c : SaturatedChain s t // IsMediocre ℓ c.1} => c.1.1.length - 2) =
      fun c => (interiorSimplex hF hs ht c.1).dim := funext fun c => by
    rw [← dim_interiorSimplex hF hs ht, Nat.add_sub_cancel]
  rw [hd]
  refine (h.isShelling_interior hF hs ht he).nonempty_homotopyEquiv_sphereWedge_of_index
    ((interiorSimplex_injective hF hs ht).comp Subtype.val_injective) fun σ => ?_
  rw [← h.exists_mediocre_interior_iff hF hs ht he]
  exact ⟨fun ⟨c, hc⟩ => ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hc'⟩ => ⟨⟨c, hc⟩, hc'⟩⟩

/-- **A basis of the cohomology.** The reduced cohomology of the nerve of `D` in degree `n`, with
coefficients in a ring `R`, has a basis that corresponds to the mediocre saturated chains from `s`
to `t` with `n + 2` arrows. The basis element of `c` is the class of the elementary cochain of the
simplex of `c`. -/
theorem HasImprovements.exists_cohomologyBasis_interior (h : HasImprovements ℓ) (R : Type w')
    [Ring R] (n : ℕ) : ∃ b : Module.Basis
        {c : SaturatedChain s t // IsMediocre ℓ c.1 ∧ c.1.length = n + 2} R
        (reducedCellCohomology R R (nerve D) n),
      ∀ c, ∀ σ : (nerve D).nonDegenerate n, N.mk σ.1 σ.2 = interiorSimplex hF hs ht c.1 →
        ∃ h, b c = (pointClasses R R (nerve D) n).mkQ
          (cellClass R R (nerve D) n ⟨elementaryCochain R σ.1, h⟩) := by
  obtain ⟨m, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from s)
  have : Nonempty (Fin m) := ⟨e.symm ⟨c₀, h₀⟩⟩
  refine (h.isShelling_interior hF hs ht he).exists_cohomologyBasis_of_index R
    ((interiorSimplex_injective hF hs ht).comp Subtype.val_injective) fun σ => ?_
  rw [← h.exists_mediocre_interior_iff hF hs ht he]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.1, c.2.1, rfl⟩, Nat.add_right_cancel
      ((dim_interiorSimplex hF hs ht c.1).trans c.2.2)⟩
  · rintro ⟨⟨c, hc, rfl⟩, hd⟩
    exact ⟨⟨c, hc, by rw [← dim_interiorSimplex hF hs ht, hd]⟩, rfl⟩

end Interior

/-! ### The category with an initial and a terminal object added -/

section Augmentation

variable (D : Type u) [Category.{v} D]

/-- The category that arises from `D` by adding an initial and a terminal object. -/
abbrev Augmentation : Type u := WithInitial (WithTerminal D)

namespace Augmentation

/-- The inclusion of `D`. -/
abbrev incl : D ⥤ Augmentation D := WithTerminal.incl ⋙ WithInitial.incl

/-- The added initial object. -/
abbrev bot : Augmentation D := WithInitial.star

/-- The added terminal object. -/
abbrev top : Augmentation D := WithInitial.of WithTerminal.star

/-- The object `bot` is initial. -/
def isInitialBot : Limits.IsInitial (bot D) := WithInitial.starInitial

/-- The object `top` is terminal. -/
def isTerminalTop : Limits.IsTerminal (top D) :=
  Limits.IsTerminal.ofUniqueHom (fun x => match x with
    | .star => PUnit.unit
    | .of .star => PUnit.unit
    | .of (.of _) => PUnit.unit) fun x _ => match x with
    | .star => rfl
    | .of .star => rfl
    | .of (.of _) => rfl

theorem isInterior_incl : IsInterior (incl D) (bot D) (top D) := by
  refine ⟨?_⟩
  rintro (x | _)
  · cases x with
    | of x => exact iff_of_true ⟨x, rfl⟩ ⟨nofun, nofun⟩
    | star => exact iff_of_false (by rintro ⟨d, h⟩; cases h) fun h => h.2 rfl
  · exact iff_of_false (by rintro ⟨d, h⟩; cases h) fun h => h.1 rfl

instance [IsAcyclicCat D] : IsAcyclicCat (WithTerminal D) where
  end_eq_id {x} f := match x, f with
    | .of _, f => IsAcyclicCat.end_eq_id (C := D) f
    | .star, _ => rfl
  obj_eq {x y} f g := match x, y, f, g with
    | .of _, .of _, f, g => congrArg _ (IsAcyclicCat.obj_eq (C := D) f g)
    | .star, .star, _, _ => rfl

instance [IsAcyclicCat D] : IsAcyclicCat (WithInitial D) where
  end_eq_id {x} f := match x, f with
    | .of _, f => IsAcyclicCat.end_eq_id (C := D) f
    | .star, _ => rfl
  obj_eq {x y} f g := match x, y, f, g with
    | .of _, .of _, f, g => congrArg _ (IsAcyclicCat.obj_eq (C := D) f g)
    | .star, .star, _, _ => rfl

instance [Finite D] : Finite (WithTerminal D) :=
  .of_surjective (fun x : Option D => x.elim .star .of) fun x => match x with
    | .of x => ⟨some x, rfl⟩
    | .star => ⟨none, rfl⟩

instance [Finite D] : Finite (WithInitial D) :=
  .of_surjective (fun x : Option D => x.elim .star .of) fun x => match x with
    | .of x => ⟨some x, rfl⟩
    | .star => ⟨none, rfl⟩

instance [h : ∀ x y : D, Finite (x ⟶ y)] (x y : WithTerminal D) : Finite (x ⟶ y) :=
  match x, y with
    | .of x, .of y => h x y
    | .of _, .star => inferInstanceAs (Finite PUnit)
    | .star, .of _ => inferInstanceAs (Finite PEmpty)
    | .star, .star => inferInstanceAs (Finite PUnit)

instance [h : ∀ x y : D, Finite (x ⟶ y)] (x y : WithInitial D) : Finite (x ⟶ y) :=
  match x, y with
    | .of x, .of y => h x y
    | .of _, .star => inferInstanceAs (Finite PEmpty)
    | .star, .of _ => inferInstanceAs (Finite PUnit)
    | .star, .star => inferInstanceAs (Finite PUnit)

end Augmentation

end Augmentation

end TopComb.AcyclicCat
