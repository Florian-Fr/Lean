module

public import CombinatorialAlgebraicTopology.Chapter12.Section2
public import TopComb.Examples.OrderComplexSpheres
public import TopComb.Shelling.BooleanLabeling
public import TopComb.Shelling.BooleanLattice
public import TopComb.Shelling.Examples
public import TopComb.Shelling.LexRankSelection
public import TopComb.Shelling.SelectionCount
public import TopComb.Shelling.SelectionLexLabeling

/-!
# Chapter 12, Section 2: examples

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 12.2, pp. 216–223: the example for
Remark 12.7, Example 12.10, the labels in Remark 12.12, the second labeling of Example 12.10 (2) on
p. 222, and the remarks on p. 223. The notation is that of `Chapter12.Section2`.

The Boolean lattice `B_n` is the poset `Finset α` of the subsets of a finite linearly ordered set
`α` with `n` elements, for instance `Fin n`. The rank selection `P` of Example 12.10 (2) is
`TopComb.SizeSelection α k m`, and `P̂ = Hat P` is `TopComb.SizeSelectionHat α k m`. For a set
`S ∈ P` the corresponding element of `P̂` is written `S.hat`.
-/

@[expose] public section

open TopComb TopComb.AcyclicCat TopComb.AcyclicCat.ArrowChain TopComb.FaceLabeling
  TopComb.SizeSelection TauCeti.SetLike TauCeti.AbstractSimplicialComplex CategoryTheory SSet
open scoped ContinuousMap Simplicial

namespace CombinatorialAlgebraicTopology

universe w v u

/-! ### Remark 12.7 -/

/-- **Remark 12.7** (p. 216), the example in Figure 12.1 (p. 217). In a poset with labels that do
not satisfy the prefix condition there are maximal chains `c` and `d` of an interval `[x, y]` with
the labels `1, 1, 1` and `1, 1`, and a covering relation `e` from `y` to `t` with the label `2`,
such that `c, e` precedes `d, e`, but `c` does not precede `d`; in the dictionary order `d` comes
before `c`. -/
theorem remark_12_7_figure : ∃ (x y t : PrefixExample) (c d : ArrowChain x y) (e : ArrowChain y t),
    (c.IsSaturated ∧ d.IsSaturated ∧ e.IsSaturated) ∧
    (c.labels (edgeLabeling PrefixExample.label) = [1, 1, 1] ∧
      d.labels (edgeLabeling PrefixExample.label) = [1, 1] ∧
      e.labels (edgeLabeling PrefixExample.label) = [2]) ∧
    LexPrec ((c ++ e).labels (edgeLabeling PrefixExample.label))
      ((d ++ e).labels (edgeLabeling PrefixExample.label)) ∧
    ¬ LexPrec (c.labels (edgeLabeling PrefixExample.label))
      (d.labels (edgeLabeling PrefixExample.label)) ∧
    ¬ LexPrec (d.labels (edgeLabeling PrefixExample.label))
      (c.labels (edgeLabeling PrefixExample.label)) ∧
    d.labels (edgeLabeling PrefixExample.label) < c.labels (edgeLabeling PrefixExample.label) :=
  PrefixExample.exists_chains

/-! ### Example 12.10 (1) -/

section Boolean

variable {α : Type u} [LinearOrder α] [Fintype α]

/-- **Example 12.10 (1)** (p. 218). If each covering relation `A ⋖ B` of the Boolean lattice is
labelled by the element of `B ∖ A`, this is an EL-labeling, and there is exactly one weakly
decreasing maximal chain. -/
theorem example_12_10_1 {ℓ : Finset α → Finset α → α} (hℓ : ∀ ⦃A B⦄, A ⋖ B → ℓ A B ∈ B \ A) :
    IsELLabeling (edgeLabeling ℓ) ∧ ∃! c : ArrowChain (⊥ : Finset α) ⊤,
      c.IsSaturated ∧ IsWeaklyDecreasing (edgeLabeling ℓ) c :=
  have h : IsElementLabeling ℓ := hℓ
  ⟨h.isELLabeling, h.existsUnique_isWeaklyDecreasing bot_le⟩

/-- **Example 12.10 (1)** (p. 218). For `n ≥ 1` the poset `B_n ∖ {∅, [n]}` is EL-shellable. -/
theorem example_12_10_1_isELShellable [Nonempty α] :
    IsELShellable {S : Finset α // S ≠ ⊥ ∧ S ≠ ⊤} :=
  let ⟨_, hℓ⟩ := exists_isElementLabeling α
  definition_12_8_bounded hℓ.isELLabeling

/-- **Example 12.10 (1)** (p. 218). For `n ≥ 2` the order complex of `B_n ∖ {∅, [n]}` is homotopy
equivalent to a sphere of dimension `n - 2`. -/
theorem example_12_10_1_sphere (α : Type u) [LinearOrder α] [Fintype α] [Nontrivial α] :
    Nonempty (Nerve.Poly (orderComplex {S : Finset α //
      S ≠ ⊥ ∧ S ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphere.{u} (Fintype.card α - 2)) :=
  nonempty_homotopyEquiv_sphere_properSubset α

/-- **Example 12.10 (1)** (p. 218), the remark on homeomorphisms. For `n + 2` elements the space of
the order complex of `B_{n + 2} ∖ {∅, [n + 2]}` is homeomorphic to the sphere `S^n`: the complex is
the barycentric subdivision of the boundary of a simplex. -/
theorem example_12_10_1_homeomorph (n : ℕ) : Nonempty ((orderComplex {S : Finset (Fin (n + 2)) //
    S ≠ ∅ ∧ S ≠ Finset.univ}).Realization ≃ₜ Examples.Sphere n) :=
  nonempty_homeomorph_orderComplex_properSubset n

end Boolean

/-! ### Example 12.10 (2) -/

/-- **Example 12.10 (2)** (p. 218), first paragraph. For `k ≤ m` the order complex of the poset of
the sets `S ⊆ {0, …, n - 1}` with `k ≤ |S| ≤ m` is shellable. This includes the case `m = n`. -/
theorem example_12_10_2_shellable (n k m : ℕ) :
    IsNonpureShellable (orderComplex (SizeSelection (Fin n) k m)).toPreAbstractSimplicialComplex :=
  isNonpureShellable_orderComplex_card_mem n {i | k ≤ i ∧ i ≤ m}

section Selection

variable {α : Type u} [LinearOrder α] [Fintype α] {k m : ℕ}
  {ℓ : Hat (SizeSelection α k m) → Hat (SizeSelection α k m) → α}

/-- **Example 12.10 (2)** (p. 218), the labels. The covering relation `S ⋖ T` is labelled by the
element of `T ∖ S`, the relation `⊥ ⋖ S` by `max S`, and the relation `S ⋖ ⊤` by `min ([n] ∖ S)`.
For `1 ≤ k` and `m < n` there are such labels. -/
theorem example_12_10_2_labels :
    (IsSelectionLabeling ℓ ↔
      (∀ S : SizeSelection α k m, ⊥ ⋖ S.hat → IsGreatest (S.1 : Set α) (ℓ ⊥ S.hat)) ∧
      (∀ S T : SizeSelection α k m, S.hat ⋖ T.hat → ℓ S.hat T.hat ∈ T.1 \ S.1) ∧
      ∀ S : SizeSelection α k m, S.hat ⋖ ⊤ → IsLeast ((S.1 : Set α)ᶜ) (ℓ S.hat ⊤)) ∧
    (1 ≤ k → m < Fintype.card α →
      ∃ ℓ : Hat (SizeSelection α k m) → Hat (SizeSelection α k m) → α, IsSelectionLabeling ℓ) :=
  ⟨⟨fun h => ⟨h.bot, h.hat, h.top⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩, exists_isSelectionLabeling⟩

/-- **Example 12.10 (2)** (p. 218). This is an EL-labeling. -/
theorem example_12_10_2 (hkm : k ≤ m) (hm : m ≤ Fintype.card α) (hℓ : IsSelectionLabeling ℓ) :
    IsELLabeling (edgeLabeling ℓ) :=
  hℓ.isELLabeling hkm hm

/-- **Example 12.10 (2)** (p. 218). For `1 ≤ k ≤ m < n` the rank selection is EL-shellable. -/
theorem example_12_10_2_isELShellable (hk : 1 ≤ k) (hkm : k ≤ m) (hm : m < Fintype.card α) :
    IsELShellable (SizeSelection α k m) :=
  let ⟨_, hℓ⟩ := exists_isSelectionLabeling (α := α) hk hm
  definition_12_8_isELShellable (hℓ.isELLabeling hkm hm.le)

/-- **Example 12.10 (2)** (p. 219), the weakly decreasing chains. Such a chain is determined by its
least set `S` and its greatest set `U`, which is `[n] ∖ T` in the notation of the book. The pairs
`S, U` that occur are those with `S ⊆ U`, `|S| = k`, `|U| = m` such that `max S` is greater than all
elements of `U ∖ S`, `min ([n] ∖ U)` is less than all elements of `U ∖ S`, and
`max S > min ([n] ∖ U)`. -/
theorem example_12_10_2_decreasing (hkm : k ≤ m) (hm : m ≤ Fintype.card α)
    (hℓ : IsSelectionLabeling ℓ) :
    ∃ φ : {c : MaximalChain (SizeSelection α k m) // IsWeaklyDecreasing (edgeLabeling ℓ) c.1} ≃
        {p : Finset α × Finset α // p.1.card = k ∧ p.2.card = m ∧ p.1 ⊆ p.2 ∧
          (∀ e ∈ p.2 \ p.1, ∃ f ∈ p.1, e < f) ∧ (∀ e ∈ p.2 \ p.1, ∃ f, f ∉ p.2 ∧ f < e) ∧
            ∃ f ∈ p.1, ∃ e, e ∉ p.2 ∧ e < f},
      ∀ c, ∀ S U : SizeSelection α k m, (φ c).1 = (S.1, U.1) ↔ S.hat ∈ c.1.1.objs ∧
        U.hat ∈ c.1.1.objs ∧ ∀ T : SizeSelection α k m, T.hat ∈ c.1.1.objs →
          S.1 ⊆ T.1 ∧ T.1 ⊆ U.1 :=
  hℓ.exists_equiv_decreasing hkm hm

omit [Fintype α] in
/-- **Example 12.10 (2)** (p. 219), the inequalities for the weakly decreasing chains. For `k < m`
the condition `max S > min ([n] ∖ U)` follows from the other ones, which are those of the book. For
`k = m` the set `U ∖ S` is empty, and the condition is that `S = U` contains an element greater than
some element outside `S`. -/
theorem example_12_10_2_inequalities {S U : Finset α} :
    (k < m → (IsDecreasingPair k m S U ↔ S.card = k ∧ U.card = m ∧ S ⊆ U ∧
      (∀ e ∈ U \ S, ∃ f ∈ S, e < f) ∧ ∀ e ∈ U \ S, ∃ f, f ∉ U ∧ f < e)) ∧
    (IsDecreasingPair k k S U ↔ S = U ∧ S.card = k ∧ ∃ f ∈ S, ∃ e, e ∉ S ∧ e < f) :=
  ⟨fun h => isDecreasingPair_iff_of_lt h, isDecreasingPair_self_iff⟩

/-- **Example 12.10 (2)** (p. 219), the number of the weakly decreasing chains. For
`1 ≤ k ≤ m < n` it is the sum of `C(j, k - 1) · C(j - k, m - k)` over `m ≤ j < n`; for `k = m` this
is `C(n, k) - 1`. -/
theorem example_12_10_2_count (hk : 1 ≤ k) (hkm : k ≤ m) {n : ℕ} (hm : m < n)
    {ℓ : Hat (SizeSelection (Fin n) k m) → Hat (SizeSelection (Fin n) k m) → Fin n}
    (hℓ : IsSelectionLabeling ℓ) :
    Nat.card {c : MaximalChain (SizeSelection (Fin n) k m) //
      IsWeaklyDecreasing (edgeLabeling ℓ) c.1} =
        ∑ j ∈ Finset.Ico m n, j.choose (k - 1) * (j - k).choose (m - k) ∧
    (k = m → Nat.card {c : MaximalChain (SizeSelection (Fin n) k m) //
      IsWeaklyDecreasing (edgeLabeling ℓ) c.1} = n.choose k - 1) := by
  obtain ⟨φ, -⟩ := hℓ.exists_equiv_decreasing hkm (by simpa using hm.le)
  rw [Nat.card_congr φ]
  refine ⟨card_decreasingPair hk hkm n, ?_⟩
  rintro rfl
  simpa using card_decreasingPair_self (α := Fin n) (k := k) (by simpa using hm.le)

/-- **Example 12.10 (2)** (p. 219), some numbers: for `n = 4` and
`(k, m) = (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)` there are `3, 3, 1, 5, 3, 3` weakly
decreasing chains. -/
theorem example_12_10_2_small :
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 1 1 p.1 p.2} = 3 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 1 2 p.1 p.2} = 3 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 1 3 p.1 p.2} = 1 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 2 2 p.1 p.2} = 5 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 2 3 p.1 p.2} = 3 ∧
    Fintype.card {p : Finset (Fin 4) × Finset (Fin 4) // IsDecreasingPair 3 3 p.1 p.2} = 3 :=
  card_decreasingPair_four

/-- **Example 12.10 (2)** (p. 219) with Proposition 12.9. For `1 ≤ k ≤ m < n` the order complex of
the rank selection is homotopy equivalent to a wedge of spheres of dimension `m - k`, one for each
of the pairs in `example_12_10_2_decreasing`. -/
theorem example_12_10_2_spheres (hk : 1 ≤ k) (hkm : k ≤ m) (hm : m < Fintype.card α) :
    Nonempty (Nerve.Poly (orderComplex (SizeSelection α k m)).toPreAbstractSimplicialComplex ≃ₕ
      TopCat.sphereWedge.{u}
        fun _ : {p : Finset α × Finset α // IsDecreasingPair k m p.1 p.2} => m - k) :=
  nonempty_homotopyEquiv_sphereWedge_sizeSelection α hk hkm hm

/-- **Example 12.10 (2)** (p. 218): in this EL-labeling different maximal chains can have the same
labels, and the prefix condition does not hold. For `n = 4` and `k = m = 2` the maximal chains
through `{1, 3}` and `{2, 3}` have the labels `3, 0`. -/
theorem example_12_10_2_ties
    {ℓ : Hat (SizeSelection (Fin 4) 2 2) → Hat (SizeSelection (Fin 4) 2 2) → Fin 4}
    (hℓ : IsSelectionLabeling ℓ) :
    (∃ c d : MaximalChain (SizeSelection (Fin 4) 2 2), c ≠ d ∧
      c.1.labels (edgeLabeling ℓ) = [3, 0] ∧ d.1.labels (edgeLabeling ℓ) = [3, 0]) ∧
    ¬ PrefixCondition (edgeLabeling ℓ) := by
  obtain ⟨c, d, hne, hc, hd⟩ := hℓ.exists_labels_eq
  exact ⟨⟨c, d, hne, hc, hd⟩, fun h => h c.1 d.1 c.2 d.2 (Subsingleton.elim _ _)
    (fun e => hne (Subtype.ext e)) (by rw [hc, hd])⟩

/-! ### The labels in Definition 12.11 and Remark 12.12 -/

/-- An example for **Definition 12.11**, **Remark 12.12** (p. 219) and **Theorem 12.15** (p. 221).
Let `Q` be the poset of the sets `∅`, `{0}`, `{1}`, `{0, 1}`, `{2}`, `{3}`, `{2, 3}` and
`{0, 1, 2, 3}`, and let `P` consist of the elements other than `∅` and `{0, 1, 2, 3}`. If each
covering relation of `Q` is labelled by itself, where different labels are incomparable, then no
maximal chain precedes another one; so the LEX-condition and the prefix condition hold. But `Δ(P)`,
which has two components of dimension `1`, is not shellable, and no labeling of `Q` with integers
satisfies both conditions. So the comparability of the chains is needed if the labels are in a
partially ordered set. -/
theorem remark_12_12_example :
    (∃ (Λ : Type) (_ : PartialOrder Λ) (ℓ : TwoVeesHat → TwoVeesHat → Λ),
      LexCondition (edgeLabeling ℓ) ∧ PrefixCondition (edgeLabeling ℓ)) ∧
    ¬ IsNonpureShellable
      (orderComplex {x : TwoVeesHat // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex ∧
    ∀ ℓ : TwoVeesHat → TwoVeesHat → ℤ,
      ¬ (LexCondition (edgeLabeling ℓ) ∧ PrefixCondition (edgeLabeling ℓ)) :=
  ⟨⟨_, _, _, TwoVeesHat.lexCondition_and_prefixCondition⟩, TwoVeesHat.not_isNonpureShellable,
    fun ℓ h => TwoVeesHat.not_isLexLabeling (edgeLabeling ℓ)
      ⟨isLexTotal_iff_prefixCondition.mpr h.2, h.1⟩⟩

/-! ### After Theorem 12.15 -/

/-- After **Theorem 12.15** (p. 222), the second labeling of the rank selection. Let the labels of
`⊥ ⋖ S` be ordered as the sets `S`, lexicographically: `S` comes before `T` if the least element in
which they differ belongs to `S`. Let the labels of `S ⋖ T`, for each `S`, be ordered as the
elements of `T ∖ S`; and let the labels of `S ⋖ ⊤` be arbitrary. This is a LEX-labeling. -/
theorem section_12_2_lex_example {Λ : Type w} [LinearOrder Λ] (hk : 1 ≤ k) (hkm : k ≤ m)
    (hm : m < Fintype.card α) {ℓ : Hat (SizeSelection α k m) → Hat (SizeSelection α k m) → Λ}
    (h₁ : ∀ S T : SizeSelection α k m, ⊥ ⋖ S.hat → ⊥ ⋖ T.hat → ∀ e ∈ S.1, e ∉ T.1 →
      (∀ f < e, f ∈ S.1 ↔ f ∈ T.1) → ℓ ⊥ S.hat < ℓ ⊥ T.hat)
    (h₂ : ∀ S T T' : SizeSelection α k m, S.hat ⋖ T.hat → S.hat ⋖ T'.hat → ∀ e ∈ T.1 \ S.1,
      ∀ e' ∈ T'.1 \ S.1, e < e' → ℓ S.hat T.hat < ℓ S.hat T'.hat) :
    IsLexLabeling (edgeLabeling ℓ) :=
  let ⟨_, hℓ₀⟩ := exists_isSelectionLabeling (α := α) hk hm
  (IsLexSelectionLabeling.isLexLabeling ⟨fun S T hS hT e he he' h => h₁ S T hS hT e he he' h,
    fun S T T' hT hT' e e' he he' h => h₂ S T T' hT hT' e he e' he' h⟩ hkm hm.le hℓ₀).1

/-- After **Theorem 12.15** (p. 222): labels as in `section_12_2_lex_example` exist. The sets `S`
themselves can be used, in the lexicographic order. -/
theorem section_12_2_lex_example_exists (α : Type u) [LinearOrder α] (k m : ℕ) :
    ∃ (Λ : Type u) (_ : LinearOrder Λ)
      (ℓ : Hat (SizeSelection α k m) → Hat (SizeSelection α k m) → Λ), IsLexSelectionLabeling ℓ :=
  let ⟨ℓ, hℓ⟩ := exists_isLexSelectionLabeling α k m
  ⟨_, _, ℓ, hℓ⟩

end Selection

/-- After **Theorem 12.15** (p. 223), which labels are compared. Let `ℓ` and `ℓ'` be labelings such
that the covering relations `x ⋖ y` with the same `x` have different labels, and such that the
labels of these relations are ordered in the same way by `ℓ` and `ℓ'`. Then `ℓ` is a LEX-labeling if
and only if `ℓ'` is one. -/
theorem section_12_2_same_vertex {P : Type u} [PartialOrder P] {Λ : Type w} {Λ' : Type v}
    [Preorder Λ] [Preorder Λ'] {ℓ : Hat P → Hat P → Λ} {ℓ' : Hat P → Hat P → Λ'}
    (h : ∀ ⦃x y y' : Hat P⦄, x ⋖ y → x ⋖ y' → y ≠ y' → ℓ x y ≠ ℓ x y' ∧ ℓ' x y ≠ ℓ' x y' ∧
      (ℓ x y < ℓ x y' ↔ ℓ' x y < ℓ' x y')) :
    IsLexLabeling (edgeLabeling ℓ) ↔ IsLexLabeling (edgeLabeling ℓ') :=
  isLexLabeling_iff_of_same_vertex h

/-- After **Theorem 12.15** (p. 223), rank selections. Let `Q` be a finite poset with a rank
function `r`, for instance `P̂`, and let `ℓ` be a LEX-labeling with labels in a linear order. Let
`R` be a set of ranks. Label each covering relation `x ⋖ y` of the rank selection by the label
sequence of the lexicographically least maximal chain of `[x, y]` in `Q`. These sequences, in the
dictionary order, form a LEX-labeling of the rank selection. -/
theorem section_12_2_rank_selection {Q : Type u} [PartialOrder Q] [Finite Q] {Λ : Type w}
    [LinearOrder Λ] {ℓ : Q → Q → Λ} {r : Q → ℤ} (hr : ∀ x y : Q, x ⋖ y → r y = r x + 1)
    (hℓ : IsLexLabeling (edgeLabeling ℓ)) (R : Set ℤ)
    {ℓ' : {x : Q // r x ∈ R} → {x : Q // r x ∈ R} → List Λ}
    (hℓ' : ∀ x y, x ⋖ y → ∃ c : ArrowChain x.1 y.1, c.IsSaturated ∧
      IsLexLeast (edgeLabeling ℓ) c ∧ ℓ' x y = c.labels (edgeLabeling ℓ)) :
    IsLexLabeling (edgeLabeling ℓ') :=
  IsLexLabeling.rankSelection hr hℓ hℓ'

end CombinatorialAlgebraicTopology
