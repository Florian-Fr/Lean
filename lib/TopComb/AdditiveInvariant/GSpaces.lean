module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Homotopy.Basic
public import TopComb.AdditiveInvariant.Basic

/-!
# Admissible categories of `G`-spaces

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (1.28), (1.29), p. 237, for a
topological group `G` (the book's `G` is a compact Lie group; nothing here uses more).

* `GSpaceCat G`: `G`-spaces (topological spaces with a continuous `G`-action) and `G`-maps.
* `GSpaceCat.GHomotopic`, `GSpaceCat.IsGHomotopyEquiv`: `G`-homotopy and `G`-homotopy
  equivalences.
* `GSpaceCat.IsGCofibration`: `G`-cofibrations, by the equivariant homotopy extension property
  for maps into `G`-spaces.
* `GSpaceCat.Admissible X`: a small full subcategory, given by a family `X : ι → GSpaceCat G`,
  satisfying (1.28): closed up to `G`-homeomorphism under `G`-homotopy equivalence and under
  pushouts along `G`-cofibrations, and containing `∅`.
* `GSpaceCat.Admissible.additiveStructure`: the additive structure of (1.29) on it (`G`-homotopy,
  `G`-homotopy equivalences, pushout squares of `G`-spaces along a `G`-cofibration, `∅`).
* `GSpaceCat.isTerminalOfUnique`: a one-point object is terminal (the point space of p. 237).
-/

@[expose] public section

open CategoryTheory Limits

namespace TopComb

universe u

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A `G`-space: a topological space with a continuous action of `G`. -/
structure GSpaceCat where
  /-- The underlying type. -/
  carrier : Type u
  [str : TopologicalSpace carrier]
  [act : MulAction G carrier]
  [cont : ContinuousSMul G carrier]

attribute [instance] GSpaceCat.str GSpaceCat.act GSpaceCat.cont

namespace GSpaceCat

variable {G}

instance : CoeSort (GSpaceCat G) (Type u) := ⟨GSpaceCat.carrier⟩

/-- A `G`-map: a continuous equivariant map. -/
@[ext] structure Hom (X Y : GSpaceCat G) where
  /-- The underlying continuous map. -/
  toFun : C(X, Y)
  map_smul : ∀ (g : G) (x : X), toFun (g • x) = g • toFun x

instance : Category (GSpaceCat G) where
  Hom X Y := Hom X Y
  id X := ⟨ContinuousMap.id X, fun _ _ => rfl⟩
  comp f g := ⟨g.toFun.comp f.toFun, fun a x => by
    simp only [ContinuousMap.comp_apply, f.map_smul, g.map_smul]⟩

@[simp] lemma id_toFun (X : GSpaceCat G) : (𝟙 X : X ⟶ X).toFun = ContinuousMap.id X := rfl

@[simp] lemma comp_toFun {X Y Z : GSpaceCat G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun.comp f.toFun := rfl

/-- `f ≃_G g`: a homotopy `H : I × X → Y` from `f` to `g` through `G`-maps. -/
def GHomotopic {X Y : GSpaceCat G} (f g : X ⟶ Y) : Prop :=
  ∃ H : ContinuousMap.Homotopy f.toFun g.toFun, ∀ (t : unitInterval) (a : G) (x : X),
    H (t, a • x) = a • H (t, x)

/-- A `G`-homotopy equivalence. -/
def IsGHomotopyEquiv {X Y : GSpaceCat G} (f : X ⟶ Y) : Prop :=
  ∃ k : Y ⟶ X, GHomotopic (f ≫ k) (𝟙 X) ∧ GHomotopic (k ≫ f) (𝟙 Y)

/-- A `G`-cofibration `k : A → X`: every `G`-homotopy `h : I × A → Z` starting at `f ∘ k` for a
`G`-map `f : X → Z` extends to a `G`-homotopy `I × X → Z` starting at `f`. -/
def IsGCofibration {A X : GSpaceCat G} (k : A ⟶ X) : Prop :=
  ∀ (Z : GSpaceCat G) (f : X ⟶ Z) (h : C(unitInterval × A, Z)),
    (∀ a, h (0, a) = f.toFun (k.toFun a)) → (∀ t (g : G) a, h (t, g • a) = g • h (t, a)) →
      ∃ H : C(unitInterval × X, Z), (∀ x, H (0, x) = f.toFun x) ∧
        (∀ t (g : G) x, H (t, g • x) = g • H (t, x)) ∧ ∀ t a, H (t, k.toFun a) = h (t, a)

lemma gHomotopic_refl {X Y : GSpaceCat G} (f : X ⟶ Y) : GHomotopic f f :=
  ⟨ContinuousMap.Homotopy.refl f.toFun, fun _ a x => f.map_smul a x⟩

lemma GHomotopic.comp_left {X Y Z : GSpaceCat G} (k : X ⟶ Y) {f g : Y ⟶ Z}
    (h : GHomotopic f g) : GHomotopic (k ≫ f) (k ≫ g) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.compContinuousMap k.toFun, fun t a x => ?_⟩
  change H (t, k.toFun (a • x)) = a • H (t, k.toFun x)
  rw [k.map_smul, hH]

lemma GHomotopic.comp_right {X Y Z : GSpaceCat G} {f g : X ⟶ Y} (k : Y ⟶ Z)
    (h : GHomotopic f g) : GHomotopic (f ≫ k) (g ≫ k) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨(ContinuousMap.Homotopy.refl k.toFun).comp H, fun t a x => ?_⟩
  change k.toFun (H (t, a • x)) = a • k.toFun (H (t, x))
  rw [hH, k.map_smul]

lemma isGHomotopyEquiv_id (X : GSpaceCat G) : IsGHomotopyEquiv (𝟙 X) :=
  ⟨𝟙 X, by rw [Category.comp_id]; exact gHomotopic_refl _,
    by rw [Category.comp_id]; exact gHomotopic_refl _⟩

/-- **tom Dieck IV (1.28)**: an admissible category of `G`-spaces, given as the full subcategory on
a family `X : ι → GSpaceCat G` indexed by a small type (the book's `C` is equivalent to a small
category): (i) a `G`-space `G`-homotopy equivalent to an object is `G`-homeomorphic to an object;
(ii) a pushout of objects along a `G`-cofibration is `G`-homeomorphic to an object; (iii) `∅` is
an object (`X empty` is empty). -/
structure Admissible {ι : Type u} (X : ι → GSpaceCat G) where
  homotopyEquiv : ∀ (i : ι) (Y : GSpaceCat G) (f : Y ⟶ X i), IsGHomotopyEquiv f →
    ∃ j, Nonempty (X j ≅ Y)
  pushout : ∀ {i₀ i₁ i₂ : ι} {P : GSpaceCat G} (k : X i₀ ⟶ X i₁) (l : X i₀ ⟶ X i₂)
    (j₁ : X i₁ ⟶ P) (j₂ : X i₂ ⟶ P), IsGCofibration k → IsPushout k l j₁ j₂ →
      ∃ j, Nonempty (X j ≅ P)
  /-- The index of the empty space. -/
  empty : ι
  isEmpty_empty : IsEmpty (X empty)

/-- **tom Dieck IV (1.29)**, the structure used by functorial additive invariants on an admissible
category of `G`-spaces: `G`-homotopy, `G`-homotopy equivalences, pushout squares of `G`-spaces
`X₁ ← X₀ → X₂` along a `G`-cofibration `k : X₀ → X₁`, and the empty space. -/
def Admissible.additiveStructure {ι : Type u} {X : ι → GSpaceCat G} (hX : Admissible X) :
    AdditiveStructure (InducedCategory (GSpaceCat G) X) where
  Homotopic f g := GHomotopic f.hom g.hom
  IsHomotopyEquiv f := IsGHomotopyEquiv f.hom
  IsSquare k l j₁ j₂ := IsGCofibration k.hom ∧ IsPushout k.hom l.hom j₁.hom j₂.hom
  empty := hX.empty
  homotopic_refl f := gHomotopic_refl f.hom
  homotopic_comp_left k _ _ h := h.comp_left k.hom
  homotopic_comp_right k h := h.comp_right k.hom
  isHomotopyEquiv_id _ := isGHomotopyEquiv_id _

/-- A one-point space `X P` (the point space of p. 237) is terminal in the full subcategory. -/
def isTerminalOfUnique {ι : Type u} (X : ι → GSpaceCat G) (P : ι) [Unique (X P)] :
    IsTerminal (C := InducedCategory (GSpaceCat G) X) P :=
  IsTerminal.ofUniqueHom
    (fun _ => InducedCategory.homMk
      ⟨ContinuousMap.const _ default, fun _ _ => Subsingleton.elim _ _⟩)
    fun _ _ => InducedCategory.hom_ext (Hom.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))

end GSpaceCat

end TopComb
