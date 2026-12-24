module

public import TopComb.Morse.Patchwork
public import TopComb.Morse.Simplicial
public import TopComb.Morse.SmallFibers
public import Mathlib.Data.Fin.VecNotation

/-!
# Chapter 11, Section 1: discrete Morse theory for posets

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 11.1, pp. 179–187.

A partial matching on a poset `P` is a `TopComb.PosetMatching P`: a set `M.lower` of elements `a`,
each with an element `M.up a` that covers it. So `u(a) = M.up a`, the set of pairs `(a, u(a))` is
`M.pairs`, and the set `C(P, M)` of critical elements is `M.critical`. The posets need not be
finite.

In display (11.1) every element `bᵢ₊₁` is required to be greater than `d(bᵢ)`, where the book has
the covering relation. For graded posets, in particular for face posets of simplicial complexes,
both versions define the same acyclic matchings (`definition_11_1_2_graded`); for other posets
Theorems 11.2, 11.4 and 11.7 need the version used here (`theorem_11_2_covBy_example`).
-/

@[expose] public section

open TopComb TopComb.PosetMatching Relation Set

namespace CombinatorialAlgebraicTopology

universe u v w

variable {P : Type u} [PartialOrder P] {M : PosetMatching P}

/-! ### Acyclic matchings in Hasse diagrams of posets -/

/-- **Definition 11.1(1)** (p. 180). A partial matching on `P` is a subset `S ⊆ P × P` such that `b`
covers `a` for all `(a, b) ∈ S` and every element of `P` belongs to at most one element of `S`;
these sets correspond to the elements of `PosetMatching P` by `S = M.pairs`. -/
theorem definition_11_1_1 {S : Set (P × P)} : (∃! M : PosetMatching P, M.pairs = S) ↔
    (∀ p ∈ S, p.1 ⋖ p.2) ∧
      ∀ x, ∀ p ∈ S, ∀ q ∈ S, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q :=
  existsUnique_pairs_eq_iff

/-- **Definition 11.1(2)**, display (11.1) (p. 180). A matching is acyclic if there is no cycle
`b₁ > d(b₁) < b₂ > d(b₂) < ⋯ < bₙ > d(bₙ) < b₁` with `n ≥ 2` and distinct `bᵢ`. Here the indices are
`0, …, n - 1`, with `b n = b 0`, and `(a, b i) ∈ M.pairs` says that `a = d(bᵢ)`. The condition is
`d(bᵢ) < bᵢ₊₁`; for the covering relation see `definition_11_1_2_graded`. -/
theorem definition_11_1_2 : M.IsAcyclic ↔
    ¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ InjOn b (Iio n) ∧
      ∀ i < n, ∃ a, (a, b i) ∈ M.pairs ∧ a < b (i + 1) :=
  isAcyclic_iff_not_exists_cycle

/-- **Definition 11.1(2)**, display (11.1) (p. 180), as printed, for graded posets: a matching is
acyclic if and only if there is no cycle as in (11.1) in which `bᵢ₊₁` covers `d(bᵢ)`. -/
theorem definition_11_1_2_graded (R : Type*) [LinearOrder R] [GradeOrder R P] : M.IsAcyclic ↔
    ¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → P, b n = b 0 ∧ InjOn b (Iio n) ∧
      ∀ i < n, ∃ a, (a, b i) ∈ M.pairs ∧ a ⋖ b (i + 1) :=
  isAcyclic_iff_not_exists_cycle_covBy R

/-- The reformulation of Definition 11.1(2) (p. 180): orient the edges of the Hasse diagram from the
larger to the smaller element, except for the matched pairs, which are oriented from the smaller to
the larger element. In a graded poset a matching is acyclic if and only if this directed graph has
no cycle. -/
theorem definition_11_1_2_hasse (R : Type*) [LinearOrder R] [GradeOrder R P] : M.IsAcyclic ↔
    ∀ x, ¬ TransGen (fun x y => (y ⋖ x ∧ (y, x) ∉ M.pairs) ∨ (x, y) ∈ M.pairs) x x :=
  isAcyclic_iff_hasse R

/-- **Theorem 11.2** (p. 181). A partial matching on `P` is acyclic if and only if there is a linear
extension `L` of `P` such that the elements `a` and `u(a)` follow consecutively in `L`. -/
theorem theorem_11_2 : M.IsAcyclic ↔ ∃ L : LinearOrder P, (∀ x y : P, x ≤ y → L.le x y) ∧
    ∀ a ∈ M.lower, L.lt a (M.up a) ∧ ∀ z, ¬ (L.lt a z ∧ L.lt z (M.up a)) :=
  isAcyclic_iff_exists_linearOrder

/-! ### Poset maps with small fibres -/

/-- **Definition 11.3** (p. 182). A poset map has small fibres if each fibre is empty, or consists
of a single element, or consists of two comparable elements. -/
theorem definition_11_3 {Q : Type v} [PartialOrder Q] {φ : P →o Q} : HasSmallFibers φ ↔
    ∀ q, φ ⁻¹' {q} = ∅ ∨ (∃ x, φ ⁻¹' {q} = {x}) ∨ ∃ x y, x < y ∧ φ ⁻¹' {q} = {x, y} := Iff.rfl

/-- The matching `M(φ)` of a poset map with small fibres (p. 182): its pairs are the fibres with two
elements. -/
theorem definition_11_3_matching {Q : Type v} [PartialOrder Q] {φ : P →o Q} (hφ : HasSmallFibers φ)
    {a b : P} : (a, b) ∈ (ofSmallFibers φ hφ).pairs ↔ a < b ∧ φ a = φ b :=
  mem_pairs_ofSmallFibers

/-- **Theorem 11.4** (p. 182), first part. For any poset map `φ` with small fibres, the partial
matching `M(φ)` is acyclic. -/
theorem theorem_11_4 {Q : Type v} [PartialOrder Q] (φ : P →o Q) (hφ : HasSmallFibers φ) :
    (ofSmallFibers φ hφ).IsAcyclic :=
  isAcyclic_ofSmallFibers φ hφ

/-- **Theorem 11.4** (p. 182), second part. Any acyclic matching can be represented as `M(φ)` for
some poset map `φ` with small fibres. -/
theorem theorem_11_4_converse (hM : M.IsAcyclic) : ∃ (Q : Type u) (_ : PartialOrder Q) (φ : P →o Q)
    (hφ : HasSmallFibers φ), ofSmallFibers φ hφ = M :=
  isAcyclic_iff_exists_smallFibers.mp hM

/-- **Definition 11.5** (p. 183). A collapsing order is a surjective poset map with small fibres to
a chain. -/
theorem definition_11_5 {Q : Type v} [LinearOrder Q] {φ : P →o Q} :
    IsCollapsingOrder φ ↔ HasSmallFibers φ ∧ Function.Surjective φ := Iff.rfl

/-- After **Definition 11.5** (p. 183). A collapsing order `φ` is a collapsing order for `M` if
`M(φ) = M`. -/
theorem definition_11_5_for {Q : Type v} [LinearOrder Q] {φ : P →o Q} : M.IsCollapsingOrderFor φ ↔
    IsCollapsingOrder φ ∧ ∃ hφ : HasSmallFibers φ, ofSmallFibers φ hφ = M := Iff.rfl

/-! ### The universal object associated to an acyclic matching -/

/-- **Definition 11.6** (p. 183). The elements of `U(P, M)` are the matched pairs, as subsets
`{a, u(a)}` of `P`, and the critical elements, as subsets `{c}`. The order is the transitive closure
of the relation given by `S ≤ T` if `x ≤ y` for some `x ∈ S` and `y ∈ T`. In the library `U(P, M)`
is the quotient `M.Universal` of `P`; for acyclic `M` it is this set with this order, and the
element that corresponds to a block `S` is the class of the elements of `S`. -/
theorem definition_11_6 (hM : M.IsAcyclic) :
    ∃ e : M.Universal ≃ {S : Set P | (∃ a ∈ M.lower, S = {a, M.up a}) ∨ ∃ c ∈ M.critical, S = {c}},
      (∀ X, (e X : Set P) = {x | M.toUniversal x = X}) ∧
      ∀ X Y, X ≤ Y ↔ ReflTransGen (fun S T => ∃ x ∈ S.1, ∃ y ∈ T.1, x ≤ y) (e X) (e Y) :=
  ⟨hM.blocksEquiv, fun _ => rfl, fun _ _ => hM.le_iff_blocksEquiv⟩

/-- **Theorem 11.7(1)** (p. 183). For an acyclic matching the partial order on `U(P, M)` is
well-defined: the transitive closure in Definition 11.6 is a partial order on the set of matched
pairs and critical elements. -/
theorem theorem_11_7_1 (hM : M.IsAcyclic) :
    IsPartialOrder {S : Set P | (∃ a ∈ M.lower, S = {a, M.up a}) ∨ ∃ c ∈ M.critical, S = {c}}
      (ReflTransGen fun S T => ∃ x ∈ S.1, ∃ y ∈ T.1, x ≤ y) :=
  hM.isPartialOrder_blocks

/-- **Theorem 11.7(2)** (p. 184). The quotient map `q : P → U(P, M)` is a poset map with small
fibres, and `M(q) = M`. -/
theorem theorem_11_7_2 (hM : M.IsAcyclic) :
    ∃ hq : HasSmallFibers M.toUniversal, ofSmallFibers M.toUniversal hq = M :=
  ⟨hM.hasSmallFibers_toUniversal, hM.ofSmallFibers_toUniversal⟩

/-- **Theorem 11.7(3)** (p. 184). The linear extensions of `U(P, M)` are in one-to-one
correspondence with the collapsing orders for `M`, by composition with the quotient map `q`. Here
linear extensions are bijective poset maps from `U(P, M)` to a chain `Q`, and the correspondence is
stated for each `Q`. -/
theorem theorem_11_7_3 (hM : M.IsAcyclic) (Q : Type v) [LinearOrder Q] :
    BijOn (fun l : M.Universal →o Q => l.comp M.toUniversal) {l | Function.Bijective l}
      {φ | M.IsCollapsingOrderFor φ} := by
  refine ⟨fun l hl => (hM.linearExtensionEquiv Q ⟨l, hl⟩).2, fun l _ l' _ h => ?_, fun φ hφ => ?_⟩
  · exact Universal.hom_ext fun x => DFunLike.congr_fun h x
  · obtain ⟨l, hl⟩ := (hM.linearExtensionEquiv Q).surjective ⟨φ, hφ⟩
    exact ⟨l.1, l.2, congrArg Subtype.val hl⟩

/-! ### Poset fibrations and the patchwork theorem -/

/-- **Definition 11.8** (p. 185) and the order on the total space (p. 186). A poset fibration is a
family of posets `F x` indexed by a poset `B`. Its total space `E(B, F)` is the lexicographic sum
`Σₗ x, F x`: for `α ∈ F x` and `β ∈ F y` one has `α ≤ β` if and only if `x < y`, or `x = y` and
`α ≤ β` in `F x`. -/
theorem definition_11_8 {B : Type v} {F : B → Type w} [PartialOrder B] [∀ x, PartialOrder (F x)]
    {x y : B} {α : F x} {β : F y} : (toLex ⟨x, α⟩ : Σₗ x, F x) ≤ toLex ⟨y, β⟩ ↔
      x < y ∨ ∃ h : x = y, h ▸ α ≤ β :=
  Sigma.Lex.le_def

/-- **Theorem 11.9** (p. 186). Poset maps `φ : P → E(B, F)` to the total space of a poset fibration
are in one-to-one correspondence with pairs of a poset map `ψ : P → B` and poset maps
`g x : ψ⁻¹(x) → F x` for all `x ∈ B`. Here `ψ` is the composition of `φ` with the projection to `B`,
and `g x` is the restriction of `φ`. The fibres of `φ` are the fibres of the maps `g x`. -/
theorem theorem_11_9 {B : Type v} {F : B → Type w} [PartialOrder B] [∀ x, PartialOrder (F x)] :
    ∃ e : (P →o Σₗ x, F x) ≃ (Σ ψ : P →o B, ∀ x, (ψ ⁻¹' {x} : Set P) →o F x),
      (∀ φ, (e φ).1 = sigmaLexFst.comp φ) ∧
      (∀ (φ : P →o Σₗ x, F x) x (p : ((e φ).1 ⁻¹' {x} : Set P)), φ p = toLex ⟨x, (e φ).2 x p⟩) ∧
      ∀ (φ : P →o Σₗ x, F x) x (f : F x),
        φ ⁻¹' {toLex ⟨x, f⟩} = Subtype.val '' ((e φ).2 x ⁻¹' {f}) :=
  ⟨sigmaLexHomEquiv, fun _ => rfl, fun φ _ p => sigmaLexHomEquiv_spec φ p.2,
    preimage_sigmaLexHomEquiv⟩

/-- **Theorem 11.10** (p. 186), the patchwork theorem. Let `φ : P → Q` be a poset map with acyclic
matchings on the subposets `φ⁻¹(q)` for all `q ∈ Q`. Then the union of these matchings is an acyclic
matching on `P`. -/
theorem theorem_11_10 {Q : Type v} [PartialOrder Q] (φ : P →o Q)
    (N : ∀ q, PosetMatching (φ ⁻¹' {q} : Set P)) (hN : ∀ q, (N q).IsAcyclic) :
    ∃ M : PosetMatching P, M.pairs = ⋃ q, Prod.map Subtype.val Subtype.val '' (N q).pairs ∧
      M.IsAcyclic :=
  ⟨patch φ N, pairs_patch, isAcyclic_patch hN⟩

/-! ### Examples -/

/-- **Figure 11.1** (p. 180). On the face poset of the hollow triangle with vertices `0`, `1`, `2`,
the matching of the vertices with the edges `{0, 1}`, `{1, 2}`, `{2, 0}` is not acyclic. -/
theorem figure_11_1 : ¬ (ofPairList (P := {σ : Finset (Fin 3) // σ.Nonempty ∧ σ.card ≤ 2})
    [(⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩), (⟨{1}, by decide⟩, ⟨{1, 2}, by decide⟩),
      (⟨{2}, by decide⟩, ⟨{2, 0}, by decide⟩)] (by decide) (by decide)).IsAcyclic := by
  decide

/-- **Figure 11.2** (p. 181). The poset of the figure is the face poset of a triangle; the vertices
`2`, `1`, `4` of the figure are here `0`, `1`, `2`. The matching with the pairs `(2, 3)`, `(4, 5)`,
`(6, 7)` is acyclic. -/
theorem figure_11_2 : (ofPairList (P := {σ : Finset (Fin 3) // σ.Nonempty})
    [(⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩), (⟨{2}, by decide⟩, ⟨{0, 2}, by decide⟩),
      (⟨{1, 2}, by decide⟩, ⟨{0, 1, 2}, by decide⟩)] (by decide) (by decide)).IsAcyclic := by
  decide

/-- A poset with five elements that is not graded, as a set of subsets of `{0, 1, 2, 3}`; the
elements are `a = {0}`, `a' = {1}`, `c = {1, 2}`, `b = {0, 1, 2}` and `b' = {0, 1, 3}`. -/
abbrev FivePoset : Type :=
  {σ : Finset (Fin 4) // σ ∈ ({{0}, {1}, {1, 2}, {0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4)))}

/-- The matching with the pairs `(a, b)` and `(a', b')` on the poset with five elements. -/
def fiveMatching : PosetMatching FivePoset :=
  ofPairList
    [(⟨{0}, by decide⟩, ⟨{0, 1, 2}, by decide⟩), (⟨{1}, by decide⟩, ⟨{0, 1, 3}, by decide⟩)]
    (by decide) (by decide)

/-- The strict order in display (11.1) cannot be replaced by the covering relation for posets that
are not graded. For the poset with elements `a`, `a'`, `c`, `b`, `b'` and relations `a < b`,
`a < b'`, `a' < b'`, `a' < c < b`, and the matching with pairs `(a, b)` and `(a', b')`, there is no
cycle (11.1) in which each element covers its smaller neighbours, but there is no linear extension
in which both pairs follow consecutively. -/
theorem theorem_11_2_covBy_example :
    (¬ ∃ n, 2 ≤ n ∧ ∃ b : ℕ → FivePoset, b n = b 0 ∧ InjOn b (Iio n) ∧
      ∀ i < n, ∃ a, (a, b i) ∈ fiveMatching.pairs ∧ a ⋖ b (i + 1)) ∧
    ¬ ∃ L : LinearOrder FivePoset, (∀ x y : FivePoset, x ≤ y → L.le x y) ∧
      ∀ a ∈ fiveMatching.lower, L.lt a (fiveMatching.up a) ∧
        ∀ z, ¬ (L.lt a z ∧ L.lt z (fiveMatching.up a)) := by
  constructor
  · rw [← forall_not_transGen_iff_not_exists_cycle (· ⋖ ·)]
    have key : ∀ x ∈ fiveMatching.lower, ∀ y ∈ fiveMatching.lower, ∀ z ∈ fiveMatching.lower,
        x ≠ y ∧ x ⋖ fiveMatching.up y → ¬ (y ≠ z ∧ y ⋖ fiveMatching.up z) := by
      unfold fiveMatching
      decide
    intro y hy
    obtain ⟨z, hyz, -⟩ := TransGen.head'_iff.mp hy
    obtain ⟨x, -, hxy⟩ := TransGen.tail'_iff.mp hy
    exact key x hxy.1 y hyz.1 z hyz.2.1 hxy.2.2 hyz.2.2
  · rw [← theorem_11_2]
    unfold fiveMatching
    decide

end CombinatorialAlgebraicTopology
