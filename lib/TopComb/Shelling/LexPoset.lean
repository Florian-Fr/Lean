module

public import TopComb.Shelling.LexInterior
public import TopComb.Shelling.RankSelection
public import TopComb.Morse.PartitionLatticeCohomology

/-!
# Lexicographic shellability of posets

Let `P` be a finite poset, and let `Q` be the poset that arises from `P` by adding a least element
`⊥` and a greatest element `⊤`. A labeling of the covering relations of `Q` is a function
`ℓ : Q → Q → Λ`, of which only the values `ℓ x y` with `x ⋖ y` matter. The definitions and results
of `TopComb.Shelling.Labeling` for acyclic categories apply to `Q` as a category: the indecomposable
arrows are the covering relations, the saturated chains `TopComb.AcyclicCat.ArrowChain x z` are the
maximal chains of the interval `[x, z]`, and any two of them have the same composition.

Here `Q` is any poset with `⊥` and `⊤`, and `ι : P ↪o Q` is an order embedding that has all elements
except `⊥` and `⊤` in its image; for instance `Q = WithBot (WithTop P)`
(`TopComb.exists_eq_coe_withBot_withTop_iff`), or `P` is the subtype of the elements of `Q` that
are different from `⊥` and `⊤` (`TopComb.exists_eq_subtype_iff`). The maximal chains of `Q` give the
maximal faces `TopComb.chainFace` of the order complex of `P`.

## Main results

* `TopComb.isShelling_chainFace`, `TopComb.isSpanning_chainFace_iff`: the lexicographic shellings of
  the order complex of `P` for labelings with improvements, in particular for EL-labelings and
  LEX-labelings, and their spanning simplices.
* `TopComb.isLexLabeling_iff_isShelling_chainFace`: if any two maximal chains of an interval are
  comparable, the lexicographic order is a shelling if and only if the labeling is a LEX-labeling.
* `TopComb.nonempty_homotopyEquiv_sphereWedge_orderComplex`: the homotopy type.
* `TopComb.mu_bot_top_eq_finsum_mediocre`: the value `μ ⊥ ⊤` of the Möbius function.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.
* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
-/

@[expose] public section

open CategoryTheory SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open scoped Simplicial ContinuousMap

universe w' w u

namespace TopComb

open AcyclicCat ArrowChain

/-- A labeling of the pairs of elements of a poset, as a labeling of the arrows of the poset as a
category. Only the labels of the covering relations are used. -/
def edgeLabeling {Q : Type u} [Preorder Q] {Λ : Type w} (ℓ : Q → Q → Λ) : ArrowLabeling Q Λ :=
  fun x y _ => ℓ x y

@[simp]
theorem edgeLabeling_apply {Q : Type u} [Preorder Q] {Λ : Type w} (ℓ : Q → Q → Λ) {x y : Q}
    (f : x ⟶ y) : edgeLabeling ℓ f = ℓ x y := rfl

/-- In `WithBot (WithTop P)` the elements different from `⊥` and `⊤` are those of `P`. -/
theorem exists_eq_coe_withBot_withTop_iff {P : Type*} (x : WithBot (WithTop P)) :
    (∃ p : P, ((p : WithTop P) : WithBot (WithTop P)) = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := by
  induction x with
  | bot => simp
  | coe x =>
    induction x with
    | top => simp
    | coe x => simp

/-- The elements of the subtype of the elements different from `⊥` and `⊤`. -/
theorem exists_eq_subtype_iff {Q : Type*} [PartialOrder Q] [BoundedOrder Q] (x : Q) :
    (∃ p : {x : Q // x ≠ ⊥ ∧ x ≠ ⊤}, OrderEmbedding.subtype _ p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := by
  simp

section Poset

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [BoundedOrder Q] {ι : P ↪o Q}

variable (ι) in
/-- An order embedding as a functor. -/
abbrev embeddingFunctor : P ⥤ Q := ι.monotone.functor

instance : (embeddingFunctor ι).Full :=
  ⟨fun f => ⟨homOfLE (ι.le_iff_le.mp (leOfHom f)), Subsingleton.elim _ _⟩⟩

instance : (embeddingFunctor ι).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩

variable (hι : ∀ x, (∃ p, ι p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤)

include hι in
theorem isInterior_embeddingFunctor : AcyclicCat.IsInterior (embeddingFunctor ι) ⊥ ⊤ := ⟨hι⟩

variable [Nonempty P]

/-- The maximal face of the order complex of `P` that corresponds to a maximal chain `c` of `Q`: the
set of the elements of `c` different from `⊥` and `⊤`. -/
noncomputable def chainFace (c : SaturatedChain (⊥ : Q) ⊤) :
    Face (orderComplex P).toPreAbstractSimplicialComplex :=
  nerveNOrderIsoFace P (interiorSimplex (isInterior_embeddingFunctor hι) Limits.isInitialBot
    Limits.isTerminalTop c)

/-- The elements of the face of a chain are the inner elements of the chain. -/
@[simp]
theorem mem_chainFace {c : SaturatedChain (⊥ : Q) ⊤} {p : P} :
    p ∈ (chainFace hι c).1 ↔ ι p ∈ c.1.objs := by
  have h := mem_vert_interiorSimplex (isInterior_embeddingFunctor hι) Limits.isInitialBot
    Limits.isTerminalTop (c := c) (z := ComposableArrows.mk₀ p)
  have h' := mem_vert_nerve (c := ComposableArrows.mk₀ p)
    (x := interiorSimplex (isInterior_embeddingFunctor hι) Limits.isInitialBot
      Limits.isTerminalTop c)
  exact (Set.ext_iff.mp (coe_nerveNEquivFace _) p).trans (h'.symm.trans h)

theorem chainFace_injective : Function.Injective (chainFace hι) :=
  (nerveNOrderIsoFace P).injective.comp (interiorSimplex_injective _ _ _)

/-- The face of a chain has one element less than the chain has steps. -/
theorem card_chainFace (c : SaturatedChain (⊥ : Q) ⊤) :
    (chainFace hι c).1.card + 1 = c.1.length := by
  rw [← dim_interiorSimplex (isInterior_embeddingFunctor hι) Limits.isInitialBot
    Limits.isTerminalTop c]
  exact congrArg (· + 1) (card_nerveNEquivFace _)

/-- The faces of the maximal chains of `Q` are exactly the maximal faces of the order complex. -/
theorem isMax_iff_exists_chainFace [Finite Q]
    {σ : Face (orderComplex P).toPreAbstractSimplicialComplex} :
    IsMax σ ↔ ∃ c, chainFace hι c = σ := by
  rw [← (nerveNOrderIsoFace P).symm.isMax_apply, isMax_iff_exists_interiorSimplex
    (isInterior_embeddingFunctor hι) Limits.isInitialBot Limits.isTerminalTop]
  exact exists_congr fun c => (nerveNOrderIsoFace P).eq_symm_apply

omit [Nonempty P] in
theorem card_vert_nerveNOrderIsoFace (x : (nerve P).N) :
    ((faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).vert
      (nerveNOrderIsoFace P x)).card = ((nFaceLabeling (nerve P)).vert x).card := by
  rw [card_vert_nFaceLabeling]
  exact card_nerveNEquivFace x

/-- A list of maximal chains gives a shelling of the order complex if and only if it gives a
shelling of the nerve. -/
theorem isShelling_chainFace_iff {I : Type w'} [LinearOrder I]
    {e : I → SaturatedChain (⊥ : Q) ⊤} :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling
      (fun i => chainFace hι (e i)) ↔ (nFaceLabeling (nerve P)).IsShelling fun i =>
        interiorSimplex (isInterior_embeddingFunctor hι) Limits.isInitialBot
          Limits.isTerminalTop (e i) := by
  refine ⟨fun h => ?_, fun h => h.map_orderIso (nerveNOrderIsoFace P) card_vert_nerveNOrderIsoFace⟩
  have h' := h.map_orderIso (L' := nFaceLabeling (nerve P)) (nerveNOrderIsoFace P).symm fun x => by
    rw [← card_vert_nerveNOrderIsoFace, OrderIso.apply_symm_apply]
  convert h' using 2 with i
  exact ((nerveNOrderIsoFace P).symm_apply_apply _).symm

variable [Finite Q] {Λ : Type w} [Preorder Λ] {ℓ : ArrowLabeling Q Λ} {I : Type w'} [LinearOrder I]
  {e : I ≃ SaturatedChain (⊥ : Q) ⊤}

/-- **Lexicographic shellings of posets.** Let `ℓ` be a labeling of the covering relations of `Q`
with improvements, for instance an EL-labeling or a LEX-labeling. Every linear order of the maximal
chains of `Q` in which `c` comes before `d` whenever the label sequence of `c` lexicographically
precedes that of `d` is a shelling of the order complex of `P`. Chains with equal or incomparable
label sequences may come in any order. -/
theorem isShelling_chainFace (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling fun i =>
      chainFace hι (e i) :=
  (isShelling_chainFace_iff hι).mpr (h.isShelling_interior _ _ _ he)

/-- The spanning simplices of a lexicographic shelling are the faces of the mediocre chains. -/
theorem isSpanning_chainFace_iff (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) {j : I} :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsSpanning
      (fun i => chainFace hι (e i)) j ↔ IsMediocre ℓ (e j).1 :=
  ((h.isShelling_interior _ _ _ he).isSpanning_map_orderIso (nerveNOrderIsoFace P)
    card_vert_nerveNOrderIsoFace).trans (h.isSpanning_interior_iff _ _ _ he)

/-- **LEX-labelings and shellings.** Let any two maximal chains of an interval of `Q` be
lexicographically comparable. The lexicographic order of the maximal chains of `Q` is a shelling of
the order complex of `P` if and only if `ℓ` is a LEX-labeling. -/
theorem isLexLabeling_iff_isShelling_chainFace (hT : IsLexTotal ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) :
    IsLexLabeling ℓ ↔ (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling
      fun i => chainFace hι (e i) :=
  (isLexLabeling_iff_isShelling_interior _ _ _ hT he).trans (isShelling_chainFace_iff hι).symm

include hι in
/-- The order complex of `P` is shellable if `Q` has a labeling with improvements. -/
theorem isNonpureShellable_orderComplex_of_hasImprovements (h : HasImprovements ℓ) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain (⊥ : Q) ⊤ => c.1.labels ℓ
  exact isNonpureShellable_iff_isShellable.mpr (isShelling_chainFace hι h he).isShellable

include hι in
/-- **The homotopy type.** If `ℓ` has improvements, the space of the order complex of `P` is
homotopy equivalent to a wedge of spheres, with one sphere of dimension `|c| - 2` for each mediocre
maximal chain `c` of `Q` with `|c|` steps. -/
theorem nonempty_homotopyEquiv_sphereWedge_orderComplex (h : HasImprovements ℓ) :
    Nonempty (Nerve.Poly (orderComplex P).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphereWedge.{u}
      fun c : {c : SaturatedChain (⊥ : Q) ⊤ // IsMediocre ℓ c.1} => c.1.1.length - 2) := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain (⊥ : Q) ⊤ => c.1.labels ℓ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (homOfLE (bot_le : (⊥ : Q) ≤ ⊤))
  have : Nonempty (Fin n) := ⟨e.symm ⟨c₀, h₀⟩⟩
  obtain ⟨φ⟩ := (isShelling_chainFace hι h he).nonempty_homotopyEquiv_sphereWedge_poly
  let G : {c : SaturatedChain (⊥ : Q) ⊤ // IsMediocre ℓ c.1} →
      (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).spanning
        fun i => chainFace hι (e i) := fun c => ⟨chainFace hι c.1, e.symm c.1,
    (isSpanning_chainFace_iff hι h he).mpr (by rw [e.apply_symm_apply]; exact c.2),
      congrArg _ (e.apply_symm_apply _)⟩
  have hG : Function.Bijective G := by
    refine ⟨fun c d hcd => Subtype.ext (chainFace_injective hι (congrArg Subtype.val hcd)), ?_⟩
    rintro ⟨_, i, hi, rfl⟩
    exact ⟨⟨e i, (isSpanning_chainFace_iff hι h he).mp hi⟩, rfl⟩
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph (.ofBijective G hG) fun σ => σ.1.1.card - 1
  have hd : (fun c : {c : SaturatedChain (⊥ : Q) ⊤ // IsMediocre ℓ c.1} => c.1.1.length - 2) =
      fun c => (Equiv.ofBijective G hG c).1.1.card - 1 := funext fun c => by
    rw [← card_chainFace hι]
    rfl
  rw [hd]
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

omit [Nonempty P] in
/-- **The Möbius function.** Let `Q` be a finite poset with `⊥` and `⊤` that has other elements, and
let `ℓ` be a labeling with improvements. Then `μ ⊥ ⊤` is the sum of `(-1) ^ |c|` over the mediocre
maximal chains `c` of `Q`. -/
theorem mu_bot_top_eq_finsum_mediocre [LocallyFiniteOrder Q] [DecidableEq Q]
    (hne : ∃ x : Q, x ≠ ⊥ ∧ x ≠ ⊤) (h : HasImprovements ℓ) : IncidenceAlgebra.mu ℤ (⊥ : Q) ⊤ =
      ∑ᶠ c : {c : SaturatedChain (⊥ : Q) ⊤ // IsMediocre ℓ c.1}, (-1 : ℤ) ^ c.1.1.length := by
  obtain ⟨x, hx⟩ := hne
  have : Nonempty (Deletion Q {⊥, ⊤}) := ⟨⟨x, not_or.mpr hx⟩⟩
  rw [← h.moebius_eq Limits.isInitialBot Limits.isTerminalTop, moebius_eq_mu]

end Poset

end TopComb
