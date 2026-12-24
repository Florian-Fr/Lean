module

public import TopComb.Shelling.LexInterior
public import TopComb.Shelling.ChangeOfLabels

/-!
# Chapter 12, Section 2: nerves of acyclic categories

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 12.2.4, pp. 223–224.

Let `C` be a finite acyclic category: it has finitely many objects and morphisms.
`TopComb.AcyclicCat.Augmentation C` is the category `Ĉ`, which is `C` with an initial object
`Augmentation.bot C` and a terminal object `Augmentation.top C` added. A labeling assigns to each
morphism of `Ĉ` an element of `Λ`; only the labels of the indecomposable morphisms are used.

A composable sequence of indecomposable morphisms is a `c : TopComb.AcyclicCat.ArrowChain x z` with
`c.IsSaturated`, and it is "in `m`" if `c.comp = m`. In the place of an interval of a poset there is
a morphism `m`. The nerve `Δ(C)` is `nerve C`; its simplices are the nondegenerate simplices of the
simplicial set, `(nerve C).N`.
-/

@[expose] public section

open TopComb TopComb.AcyclicCat TopComb.AcyclicCat.ArrowChain TopComb.FaceLabeling CategoryTheory
  SSet
open scoped ContinuousMap Simplicial

namespace CombinatorialAlgebraicTopology

universe w w' v u

section Conditions

variable {C : Type u} [Category.{v} C] {Λ : Type w} {ℓ : ArrowLabeling C Λ}

/-- A composable sequence `c` of indecomposable morphisms is lexicographically least in its
composition `m` if it precedes all other such sequences in `m` (p. 223). -/
theorem definition_12_16_least [LT Λ] {x z : C} {c : ArrowChain x z} {m : x ⟶ z}
    (h : c.comp = m) : IsLexLeast ℓ c ↔ ∀ d : ArrowChain x z, d.IsSaturated → d.comp = m → d ≠ c →
      LexPrec (c.labels ℓ) (d.labels ℓ) := by
  rw [← h]
  rfl

/-- The **LEX-condition for acyclic categories** (p. 223). Let `p, q, r` be nonempty composable
sequences of indecomposable morphisms. If `p, q` and `q, r` are lexicographically least in their
compositions, then `p, q, r` is lexicographically least in its composition. -/
theorem definition_12_16_lexCondition [LT Λ] : LexCondition ℓ ↔
    ∀ ⦃x y z t : C⦄ (p : ArrowChain x y) (q : ArrowChain y z) (r : ArrowChain z t), x ≠ y →
      y ≠ z → z ≠ t → p.IsSaturated → q.IsSaturated → r.IsSaturated → IsLexLeast ℓ (p ++ q) →
        IsLexLeast ℓ (q ++ r) → IsLexLeast ℓ (p ++ (q ++ r)) :=
  Iff.rfl

/-- The **prefix condition for acyclic categories** (p. 223): the label sequence of a composable
sequence of indecomposable morphisms is not a prefix of the label sequence of another one with the
same composition. For labels in a linear order this holds if and only if any two of these sequences
with the same composition are lexicographically comparable. -/
theorem definition_12_16_prefix [LinearOrder Λ] : PrefixCondition ℓ ↔ ∀ ⦃x z : C⦄ (m : x ⟶ z)
    (c d : ArrowChain x z), c.IsSaturated → d.IsSaturated → c.comp = m → d.comp = m → c ≠ d →
      LexPrec (c.labels ℓ) (d.labels ℓ) ∨ LexPrec (d.labels ℓ) (c.labels ℓ) :=
  isLexTotal_iff_prefixCondition.symm.trans
    ⟨fun h _ _ _ c d hc hd hcm hdm hne => h c d hc hd (hcm.trans hdm.symm) hne,
      fun h _ _ c d hc hd hcd hne => h _ c d hc hd rfl hcd.symm hne⟩

/-- **Proposition 12.13** (p. 220) for acyclic categories, as in the proof of Theorem 12.17
(p. 224). For labelings with the prefix condition the LEX-condition, the SLEX-condition, the
BS-condition and the SBS-condition are equivalent. -/
theorem theorem_12_17_conditions [IsAcyclicCat C] [Preorder Λ] (hp : PrefixCondition ℓ) :
    [LexCondition ℓ, ShortLexCondition ℓ, BadSubchainCondition ℓ,
      ShortBadSubchainCondition ℓ].TFAE :=
  lexCondition_tfae hp

/-- The notion of mediocre chains for acyclic categories (p. 224): a composable sequence of
indecomposable morphisms is mediocre if no two successive morphisms `f, g` of it are
lexicographically least in `f ≫ g`. -/
theorem definition_12_16_mediocre [LT Λ] {s t : C} {c : ArrowChain s t} : IsMediocre ℓ c ↔
    ∀ ⦃x y z : C⦄ (a : ArrowChain s x) (f : x ⟶ y) (hf : x ≠ y) (g : y ⟶ z) (hg : y ≠ z)
      (b : ArrowChain z t), c = a ++ cons f hf (cons g hg b) →
        ¬ IsLexLeast ℓ (cons f hf (single g hg)) :=
  Iff.rfl

end Conditions

variable {C : Type u} [Category.{v} C]

/-- **Definition 12.16** (p. 224). The category `C` is **lexshellable** if the indecomposable
morphisms of `Ĉ` can be labelled with elements of some poset such that the LEX-condition holds and
any two composable sequences of indecomposable morphisms with the same composition are
lexicographically comparable. For labels in a linear order the second condition is the prefix
condition. -/
def IsLexshellableCat (C : Type u) [Category.{v} C] : Prop :=
  ∃ (Λ : Type) (_ : PartialOrder Λ) (ℓ : ArrowLabeling (Augmentation C) Λ), IsLexLabeling ℓ

variable [IsAcyclicCat C] [Finite C] [∀ x y : C, Finite (x ⟶ y)] {Λ : Type w} [Preorder Λ]
  {ℓ : ArrowLabeling (Augmentation C) Λ}

omit [IsAcyclicCat C] in
/-- For **Definition 12.16** (p. 224). If there is a LEX-labeling with labels in any poset, there is
one with integers as labels. -/
theorem definition_12_16_int (h : IsLexLabeling ℓ) :
    (∃ ℓ' : ArrowLabeling (Augmentation C) ℤ, IsLexLabeling ℓ') ∧ IsLexshellableCat C :=
  let ⟨ℓ', h', _⟩ := h.exists_int
  ⟨⟨ℓ', h'⟩, ℤ, _, ℓ', h'⟩

/-- The maximal composable sequences of indecomposable morphisms of `Ĉ`. -/
abbrev MaximalSequence (C : Type u) [Category.{v} C] : Type (max u v) :=
  SaturatedChain (Augmentation.bot C) (Augmentation.top C)

/-- The list `e` of the maximal sequences follows the lexicographic order: a sequence that
lexicographically precedes another one comes first. -/
def FollowsLexOrderCat {Λ : Type w} [LT Λ] (ℓ : ArrowLabeling (Augmentation C) Λ) {t : ℕ}
    (e : Fin t ≃ MaximalSequence C) : Prop :=
  ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j

section Nerve

variable [Nonempty C]

/-- The simplex of the nerve `Δ(C)` that corresponds to a maximal sequence of `Ĉ`: the first and the
last morphism are omitted. -/
noncomputable def simplexOfSequence (c : MaximalSequence C) : (nerve C).N :=
  interiorSimplex (Augmentation.isInterior_incl C) (Augmentation.isInitialBot C)
    (Augmentation.isTerminalTop C) c

omit [∀ x y : C, Finite (x ⟶ y)] in
/-- The maximal simplices of `Δ(C)` correspond to the maximal sequences of `Ĉ`. The vertices of the
simplex are the objects of `C` that occur in the sequence, and its dimension is the number of the
morphisms of the sequence minus two. -/
theorem theorem_12_17_simplices : Function.Injective (simplexOfSequence (C := C)) ∧
    (∀ x, IsMax x ↔ ∃ c, simplexOfSequence (C := C) c = x) ∧
    (∀ (c : MaximalSequence C) (y : (nerve C) _⦋0⦌),
      y ∈ (nFaceLabeling (nerve C)).vert (simplexOfSequence c) ↔
        (Augmentation.incl C).obj (y.obj 0) ∈ c.1.objs) ∧
    ∀ c : MaximalSequence C, (simplexOfSequence c).dim + 2 = c.1.length :=
  ⟨interiorSimplex_injective _ _ _, fun _ => isMax_iff_exists_interiorSimplex _ _ _,
    fun _ _ => mem_vert_interiorSimplex _ _ _, dim_interiorSimplex _ _ _⟩

omit [∀ x y : C, Finite (x ⟶ y)] in
/-- **Theorem 12.17(1)** (p. 224) for a given labeling. Let any two composable sequences of
indecomposable morphisms of `Ĉ` with the same composition be lexicographically comparable. Then the
lexicographic order on the maximal sequences is a shelling order of `Δ(C)` if and only if the
labeling is a LEX-labeling. -/
theorem theorem_12_17_1 (hT : IsLexTotal ℓ) {t : ℕ} {e : Fin t ≃ MaximalSequence C}
    (he : FollowsLexOrderCat ℓ e) :
    (nFaceLabeling (nerve C)).IsShelling (fun i => simplexOfSequence (e i)) ↔ IsLexLabeling ℓ :=
  (isLexLabeling_iff_isShelling_interior _ _ _ hT he).symm

/-- **Theorem 12.17(1)** (p. 224). The category `C` is lexshellable if and only if the
indecomposable morphisms of `Ĉ` can be labelled with integers such that the prefix condition holds
and the lexicographic order on the maximal sequences is a shelling order. In particular `Δ(C)` is
shellable then. -/
theorem theorem_12_17_1_exists :
    ((∃ ℓ : ArrowLabeling (Augmentation C) ℤ, PrefixCondition ℓ ∧
      ∃ (t : ℕ) (e : Fin t ≃ MaximalSequence C), FollowsLexOrderCat ℓ e ∧
        (nFaceLabeling (nerve C)).IsShelling fun i => simplexOfSequence (e i)) ↔
          IsLexshellableCat C) ∧
    (IsLexshellableCat C → (nFaceLabeling (nerve C)).IsShellable) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ℓ, hp, t, e, he, hF⟩
    exact ⟨ℤ, _, ℓ, (theorem_12_17_1 (isLexTotal_iff_prefixCondition.mpr hp) he).mp hF⟩
  · rintro ⟨Λ, _, ℓ, h⟩
    obtain ⟨⟨ℓ', h'⟩, -⟩ := definition_12_16_int h
    obtain ⟨t, e, he⟩ := exists_equiv_fin_lexPrec fun c : MaximalSequence C => c.1.labels ℓ'
    exact ⟨ℓ', h'.1.prefixCondition, t, e, he, (theorem_12_17_1 h'.1 he).mpr h'⟩
  · rintro ⟨Λ, _, ℓ, h⟩
    exact h.hasImprovements.isShellable_interior (Augmentation.isInterior_incl C)
      (Augmentation.isInitialBot C) (Augmentation.isTerminalTop C)

omit [∀ x y : C, Finite (x ⟶ y)] in
/-- **Theorem 12.17(2)** (p. 224). In the shelling order of a LEX-labeling the spanning simplices
are those of the mediocre maximal sequences. -/
theorem theorem_12_17_2 (h : IsLexLabeling ℓ) {t : ℕ} {e : Fin t ≃ MaximalSequence C}
    (he : FollowsLexOrderCat ℓ e) (j : Fin t) :
    (nFaceLabeling (nerve C)).IsSpanning (fun i => simplexOfSequence (e i)) j ↔
      IsMediocre ℓ (e j).1 :=
  h.hasImprovements.isSpanning_interior_iff _ _ _ he

/-- **Theorem 12.17(2)** (p. 224), the basis of the cohomology. For a LEX-labeling the classes of
the elementary cochains `σ*`, for the simplices `σ` of the mediocre maximal sequences with `n + 2`
morphisms, which have dimension `n`, are a basis of the reduced simplicial cohomology of `Δ(C)` in
degree `n`. The coefficients are in a ring `R`, for instance `ℤ`. -/
theorem theorem_12_17_2_cohomology (h : IsLexLabeling ℓ) (R : Type w') [Ring R] (n : ℕ) :
    ∃ b : Module.Basis {c : MaximalSequence C // IsMediocre ℓ c.1 ∧ c.1.length = n + 2} R
        (reducedCellCohomology R R (nerve C) n),
      ∀ c, ∀ σ : (nerve C).nonDegenerate n, N.mk σ.1 σ.2 = simplexOfSequence c.1 → ∃ h', b c =
        (pointClasses R R (nerve C) n).mkQ
          (cellClass R R (nerve C) n ⟨elementaryCochain R σ.1, h'⟩) :=
  h.hasImprovements.exists_cohomologyBasis_interior _ _ _ R n

/-- **Theorem 12.17(2)** (p. 224) with Theorem 12.3(2). For a LEX-labeling the geometric realization
of the nerve `Δ(C)` is homotopy equivalent to a wedge of spheres, one of dimension `|c| - 2` for
each mediocre maximal sequence `c` of `Ĉ` with `|c|` morphisms. -/
theorem theorem_12_17_2_spheres (h : IsLexLabeling ℓ) :
    Nonempty (|nerve C| ≃ₕ TopCat.sphereWedge.{max u v}
      fun c : {c : MaximalSequence C // IsMediocre ℓ c.1} => c.1.1.length - 2) :=
  h.hasImprovements.nonempty_homotopyEquiv_sphereWedge_interior (Augmentation.isInterior_incl C)
    (Augmentation.isInitialBot C) (Augmentation.isTerminalTop C)

/-- **Theorem 12.17(2)** (p. 224) with the remarks after Theorem 12.3. For a LEX-labeling the value
of the Möbius function of `Ĉ` at the morphism from the initial to the terminal object is the number
of the mediocre maximal sequences of even length minus the number of those of odd length. -/
theorem theorem_12_17_2_moebius (h : IsLexLabeling ℓ) :
    moebius ℤ (Augmentation C) ((Augmentation.isTerminalTop C).from (Augmentation.bot C)) =
      ∑ᶠ c : {c : MaximalSequence C // IsMediocre ℓ c.1}, (-1 : ℤ) ^ c.1.1.length :=
  have := (Augmentation.isInterior_incl C).nonempty_deletion
  h.hasImprovements.moebius_eq (Augmentation.isInitialBot C) (Augmentation.isTerminalTop C)

end Nerve

end CombinatorialAlgebraicTopology
