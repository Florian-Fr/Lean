module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Pseudomanifolds with connected links, degrees and facet numbers

Finite simplicial complexes are PaperLib `PreAbstractSimplicialComplex`es, and their weak and
strong pseudomanifold conditions are PaperLib's `IsWeakPseudomanifold` (pure, every ridge in at
most two facets) and `IsPseudomanifold` (and strongly connected). This file adds the remaining
condition of the usual definition of a pseudomanifold, as in arXiv:1701.04955, §4: the links of
all faces of codimension at least two are connected.

* `IsConnectedComplex K`: `K` has a vertex, and any two vertices are joined by an edge path.
* `HasConnectedLinks K n`: the link of every face of `K` of dimension at most `n - 2` is
  connected.
* `IsPseudomanifoldWithBoundary K n`: a finite strongly connected weak `n`-pseudomanifold with
  connected links (every ridge lies in one or two facets).
* `IsClosedPseudomanifold K n`: the same, with every ridge in exactly two facets.
* `degree K v`: the number of vertices of the link of `v`; `numFacets K n`: the number of faces
  of `K` with `n + 1` vertices.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι : Type*} [DecidableEq ι]

/-- A simplicial complex is connected if it has a vertex and any two of its vertices are joined
by a path of edges. -/
def IsConnectedComplex (K : PreAbstractSimplicialComplex ι) : Prop :=
  (∃ x, ({x} : Finset ι) ∈ K) ∧
    ∀ x y, ({x} : Finset ι) ∈ K → ({y} : Finset ι) ∈ K →
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ι) ∈ K) x y

/-- The links of all faces of codimension at least two in an `n`-dimensional complex are
connected: the faces with at most `n - 1` vertices. -/
def HasConnectedLinks (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∀ τ ∈ K, τ.card + 1 ≤ n → IsConnectedComplex (link K τ)

/-- A finite `n`-pseudomanifold with boundary (arXiv:1701.04955, §4): pure of dimension `n`,
strongly connected, every ridge in one or two facets, and the links of faces of codimension at
least two connected. -/
def IsPseudomanifoldWithBoundary (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  K.faces.Finite ∧ K.IsPseudomanifold n ∧ HasConnectedLinks K n

/-- A finite `n`-pseudomanifold (arXiv:1701.04955, §4): pure of dimension `n`, strongly
connected, every ridge in exactly two facets, and the links of faces of codimension at least two
connected. -/
def IsClosedPseudomanifold (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  IsPseudomanifoldWithBoundary K n ∧ K.pseudomanifoldBoundary n = ⊥

/-- The degree of a vertex: the number of vertices of its link. -/
noncomputable def degree (K : PreAbstractSimplicialComplex ι) (v : ι) : ℕ :=
  Set.ncard {x | ({x} : Finset ι) ∈ link K {v}}

/-- The number `f_n(K)` of `n`-dimensional faces of `K`. -/
noncomputable def numFacets (K : PreAbstractSimplicialComplex ι) (n : ℕ) : ℕ :=
  Set.ncard {σ | σ ∈ K ∧ σ.card = n + 1}

theorem IsClosedPseudomanifold.finite {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : IsClosedPseudomanifold K n) : K.faces.Finite := h.1.1

theorem IsClosedPseudomanifold.isPseudomanifold {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : IsClosedPseudomanifold K n) : K.IsPseudomanifold n := h.1.2.1

theorem IsClosedPseudomanifold.isWeakPseudomanifold {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : IsClosedPseudomanifold K n) : K.IsWeakPseudomanifold n := h.1.2.1.isWeakPseudomanifold

theorem IsClosedPseudomanifold.hasConnectedLinks {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : IsClosedPseudomanifold K n) : HasConnectedLinks K n := h.1.2.2

omit [DecidableEq ι] in
/-- In a closed weak pseudomanifold every ridge lies in exactly two facets. -/
theorem isInteriorRidge_of_closed {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hK : K.IsWeakPseudomanifold n) (hb : K.pseudomanifoldBoundary n = ⊥) {ρ : Finset ι}
    (hρ : K.IsRidge n ρ) : K.IsInteriorRidge n ρ :=
  (hK.isBoundaryRidge_or_isInteriorRidge hρ).resolve_left fun h =>
    pseudomanifoldBoundary_eq_bot_iff.mp hb ρ h

/-- Along a path, a property that holds at the start and fails at the end changes along some
step. -/
theorem exists_step_of_reflTransGen {α : Type*} {r : α → α → Prop} {p : α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : p a) (hb : ¬ p b) :
    ∃ x y, r x y ∧ p x ∧ ¬ p y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail y z _ hyz ih =>
    by_cases hy : p y
    · exact ⟨y, z, hyz, hy, hb⟩
    · exact ih hy

omit [DecidableEq ι] in
/-- The vertices of the boundary of a simplex with at least two vertices are its vertices. -/
theorem singleton_mem_simplexBoundary {W : Finset ι} (hW : 2 ≤ W.card) {x : ι} :
    ({x} : Finset ι) ∈ simplexBoundary W ↔ x ∈ W := by
  rw [mem_simplexBoundary]
  constructor
  · rintro ⟨-, h⟩
    exact Finset.singleton_subset_iff.mp h.subset
  · intro hx
    refine ⟨Finset.singleton_nonempty x, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hx, fun h => ?_⟩⟩
    rw [← h, Finset.card_singleton] at hW
    omega

/-- A vertex whose link is the boundary of a simplex on `n + 1 ≥ 2` vertices has degree `n + 1`. -/
theorem degree_eq_of_link_eq {K : PreAbstractSimplicialComplex ι} {v : ι} {W : Finset ι}
    (hW : 2 ≤ W.card) (h : link K {v} = simplexBoundary W) : degree K v = W.card := by
  unfold degree
  rw [h]
  have : {x | ({x} : Finset ι) ∈ simplexBoundary W} = (W : Set ι) := by
    ext x
    exact singleton_mem_simplexBoundary hW
  rw [this, Set.ncard_coe_finset]

omit [DecidableEq ι] in
/-- The boundary of a simplex on `n + 2` vertices has `n + 2` facets. -/
theorem numFacets_simplexBoundary {V : Finset ι} {n : ℕ} (hV : V.card = n + 2) :
    numFacets (simplexBoundary V) n = n + 2 := by
  unfold numFacets
  have : {σ | σ ∈ simplexBoundary V ∧ σ.card = n + 1} = ((V.powersetCard (n + 1) : Finset _) :
      Set (Finset ι)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_simplexBoundary, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h⟩, hc⟩
      exact ⟨h.subset, hc⟩
    · rintro ⟨h, hc⟩
      refine ⟨⟨Finset.card_pos.mp (by omega), Finset.ssubset_iff_subset_ne.mpr ⟨h, ?_⟩⟩, hc⟩
      rintro rfl
      omega
  rw [this, Set.ncard_coe_finset, Finset.card_powersetCard, hV, Nat.choose_succ_self_right]

end TopComb.Pseudomanifold
