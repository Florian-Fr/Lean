module

public import TopComb.Evasive.Equivalence
public import TopComb.Evasive.Lattice

/-!
# Chapter 13, Section 3: further facts about nonevasiveness

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.3, pp. 238–242: NE-equivalence, and
the order complexes of lattices without the complements of an element.

`NEEquivalent X Y` is the relation of Definition 13.24 for complexes whose vertices belong to one
type; `SameNEType X Y` is the relation for finite complexes on arbitrary sets of vertices.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb TopComb.Nerve

namespace CombinatorialAlgebraicTopology

/-! ### NE-equivalence -/

section Equivalence

variable {ι α β : Type*} {X Y : PreAbstractSimplicialComplex ι}

/-- **Definition 13.24** (p. 238), the recursion: `X ≃_NE Y` if and only if `X` NE-reduces to `Y`,
or `Y` NE-reduces to `X`, or there is a complex `Z` with `X ≃_NE Z` and `Y ≃_NE Z`. -/
theorem definition_13_24 : NEEquivalent X Y ↔
    NEReducesTo X Y ∨ NEReducesTo Y X ∨ ∃ Z, NEEquivalent X Z ∧ NEEquivalent Y Z := by
  refine ⟨fun h => Or.inr (Or.inr ⟨Y, h, .refl Y⟩), ?_⟩
  rintro (h | h | ⟨Z, h, h'⟩)
  exacts [.of_neReducesTo h, (NEEquivalent.of_neReducesTo h).symm, h.trans h'.symm]

/-- **Definition 13.24** (p. 238): NE-equivalence is the least relation `R` such that `R X Y` holds
if `X` NE-reduces to `Y`, and also if `R X Z` and `R Y Z` hold for some `Z`. It is symmetric, so
that it does not matter whether the case that `Y` NE-reduces to `X` is included. -/
theorem definition_13_24_least
    {R : PreAbstractSimplicialComplex ι → PreAbstractSimplicialComplex ι → Prop}
    (h₁ : ∀ X Y, NEReducesTo X Y → R X Y) (h₂ : ∀ X Y Z, R X Z → R Y Z → R X Y)
    (h : NEEquivalent X Y) : R X Y := by
  have hsymm : ∀ X Y, R X Y → R Y X := fun X Y h => h₂ Y X Y (h₁ Y Y (.refl Y)) h
  induction h with
  | rel X Y h => exact h₁ X Y h
  | refl X => exact h₁ X X (.refl X)
  | symm X Y _ ih => exact hsymm X Y ih
  | trans X Y Z _ _ ih ih' => exact h₂ X Z Y ih (hsymm Y Z ih')

/-- **Definition 13.24** (p. 238) for finite complexes on arbitrary sets of vertices: copies with
vertices in `ℕ` are NE-equivalent. -/
theorem definition_13_24_copies {X : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} : SameNEType X Y ↔
      X.faces.Finite ∧ Y.faces.Finite ∧ ∃ (f : α → ℕ) (g : β → ℕ),
        Set.InjOn f {x | ({x} : Finset α) ∈ X} ∧ Set.InjOn g {x | ({x} : Finset β) ∈ Y} ∧
          NEEquivalent (X.map f) (Y.map g) :=
  Iff.rfl

/-- The two forms of **Definition 13.24** (p. 238) agree for finite complexes with vertices in one
infinite set. -/
theorem definition_13_24_iff [Infinite ι] (hX : X.faces.Finite) :
    SameNEType X Y ↔ NEEquivalent X Y :=
  sameNEType_iff_neEquivalent hX

/-- The text after **Definition 13.24** (p. 238): a nonevasive complex is NE-equivalent to a
point. -/
theorem definition_13_24_nonevasive (h : IsNonevasive X) : ∃ v, NEEquivalent X (point v) :=
  h.exists_neEquivalent_point

/-- NE-equivalent finite complexes have the same simple homotopy type; see the text on p. 239. -/
theorem definition_13_24_simple {X : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} (h : SameNEType X Y) : SameSimpleHomotopyType X Y :=
  h.sameSimpleHomotopyType

/-- The last remark in **Section 13.3.1** (pp. 239–240): if the finite complexes `X` and `Y` are
NE-equivalent, there is a complex `Z` that NE-reduces to a copy of `X` and to a copy of `Y`; and
conversely. -/
theorem section_13_3_1_roof {X : PreAbstractSimplicialComplex α}
    {Y : PreAbstractSimplicialComplex β} : SameNEType X Y ↔
      ∃ (Z : PreAbstractSimplicialComplex ℕ) (f : α → ℕ) (g : β → ℕ), Z.faces.Finite ∧
        Set.InjOn f {x | ({x} : Finset α) ∈ X} ∧ Set.InjOn g {y | ({y} : Finset β) ∈ Y} ∧
          NEReducesTo Z (X.map f) ∧ NEReducesTo Z (Y.map g) :=
  sameNEType_iff_exists_neReducesTo

/-- The last remark in **Section 13.3.1** (pp. 239–240) for complexes with vertices in one infinite
set: only one of the two complexes has to be replaced with a copy. -/
theorem section_13_3_1_roof_infinite [Infinite ι] [DecidableEq ι] (h : NEEquivalent X Y)
    (hX : X.faces.Finite) :
    ∃ (Z : PreAbstractSimplicialComplex ι) (e : ι → ι), Z.faces.Finite ∧
      Set.InjOn e {y | ({y} : Finset ι) ∈ Y} ∧ NEReducesTo Z X ∧ NEReducesTo Z (Y.map e) :=
  h.exists_neReducesTo hX

/-- The reason for the copy in `section_13_3_1_roof_infinite`: a complex can not NE-reduce to two
different complexes with the same vertices, since both are full subcomplexes. -/
theorem section_13_3_1_same_vertices {Z : PreAbstractSimplicialComplex ι} (h : NEReducesTo Z X)
    (h' : NEReducesTo Z Y) (hV : ∀ v, ({v} : Finset ι) ∈ X ↔ ({v} : Finset ι) ∈ Y) : X = Y := by
  rw [h.eq_fullSub, h'.eq_fullSub]
  simp only [hV]

end Equivalence

/-! ### Noncomplemented lattices -/

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The set `Co_L(x)` of the **complements** of `x` (p. 240): the elements `y` different from `0̂`
and `1̂` with `x ∧ y = 0̂` and `x ∨ y = 1̂`. -/
def complements (x : L) : Set L :=
  {y | (y ≠ ⊥ ∧ y ≠ ⊤) ∧ x ⊓ y = ⊥ ∧ x ⊔ y = ⊤}

/-- The set of the **upper semicomplements** of `x` (p. 240): the elements `y` different from `0̂`
and `1̂` with `x ∨ y = 1̂`. -/
def upperSemicomplements (x : L) : Set L :=
  {y | (y ≠ ⊥ ∧ y ≠ ⊤) ∧ x ⊔ y = ⊤}

/-- The set of the **lower semicomplements** of `x`, see Remark 13.27 (2) (p. 240): the elements `y`
different from `0̂` and `1̂` with `x ∧ y = 0̂`. -/
def lowerSemicomplements (x : L) : Set L :=
  {y | (y ≠ ⊥ ∧ y ≠ ⊤) ∧ x ⊓ y = ⊥}

variable {x : L}

private theorem mem_complements_of_isCompl (hbot : x ≠ ⊥) (htop : x ≠ ⊤) {y : L}
    (h : IsCompl x y) : y ∈ complements x := by
  refine ⟨⟨?_, ?_⟩, h.inf_eq_bot, h.sup_eq_top⟩
  · rintro rfl
    exact htop (by simpa using h.sup_eq_top)
  · rintro rfl
    exact hbot (by simpa using h.inf_eq_bot)

variable [Finite L]

/-- **Theorem 13.26** (p. 240). Let `L` be a finite lattice, `x` an element different from `0̂` and
`1̂`, and `B` a set that contains the complements of `x` and consists of upper semicomplements of
`x`. Then the order complex of `L ∖ B` without `0̂` and `1̂` is nonevasive. -/
theorem theorem_13_26 (hbot : x ≠ ⊥) (htop : x ≠ ⊤) {B : Set L} (hB : complements x ⊆ B)
    (hB' : B ⊆ upperSemicomplements x) :
    IsNonevasive (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B}).toPreAbstractSimplicialComplex :=
  isNonevasive_orderComplex_coe_iff.2 (isNonevasive_fullSub_of_sup_eq_top hbot htop
    (fun _ hy => hB (mem_complements_of_isCompl hbot htop hy)) fun _ hy => (hB' hy).2)

/-- **Theorem 13.26** (p. 240), the last clause: the complex is collapsible. -/
theorem theorem_13_26_collapsible (hbot : x ≠ ⊥) (htop : x ≠ ⊤) {B : Set L}
    (hB : complements x ⊆ B) (hB' : B ⊆ upperSemicomplements x) :
    Collapsible (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B}).toPreAbstractSimplicialComplex := by
  classical
  exact (theorem_13_26 hbot htop hB hB').collapsible

/-- **Remark 13.27 (1)** (p. 240). If `x` has no complements, the order complex of `L` without `0̂`
and `1̂` is nonevasive. -/
theorem remark_13_27_1 (hbot : x ≠ ⊥) (htop : x ≠ ⊤) (h : complements x = ∅) :
    IsNonevasive (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤}).toPreAbstractSimplicialComplex :=
  isNonevasive_orderComplex_coe_iff.2 (isNonevasive_fullSub_of_forall_not_isCompl hbot htop
    fun _ hy => (h ▸ mem_complements_of_isCompl hbot htop hy : _ ∈ (∅ : Set L)))

/-- **Remark 13.27 (2)** (p. 240). Theorem 13.26 remains true if upper semicomplements are replaced
with lower semicomplements. -/
theorem remark_13_27_2 (hbot : x ≠ ⊥) (htop : x ≠ ⊤) {B : Set L} (hB : complements x ⊆ B)
    (hB' : B ⊆ lowerSemicomplements x) :
    IsNonevasive (orderComplex {y : L | y ≠ ⊥ ∧ y ≠ ⊤ ∧ y ∉ B}).toPreAbstractSimplicialComplex :=
  isNonevasive_orderComplex_coe_iff.2 (isNonevasive_fullSub_of_inf_eq_bot hbot htop
    (fun _ hy => hB (mem_complements_of_isCompl hbot htop hy)) fun _ hy => (hB' hy).2)

end Lattice

end CombinatorialAlgebraicTopology
