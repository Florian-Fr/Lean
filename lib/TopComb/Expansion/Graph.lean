module

public import TopComb.Expansion.Cochain
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Expansion in degree zero: the edge expansion of a graph

In degree `0` coboundary expansion is the edge expansion of the graph `skeletonGraph S` of the
vertices and edges of a complex `S`. A cochain on the vertices is the indicator function of a set
`A` of vertices; its coboundary is the set of edges between `A` and its complement, and its distance
to the coboundaries is `min (#A) (#Aᶜ)`, because the coboundaries are `0` and the constant function
`1`. All norms are Hamming norms.

* `isExpanding_one_iff`: `S` is `ε`-expanding on the vertices if and only if
  `ε · min (#A) (#Aᶜ) ≤ e(A, Aᶜ)` for all sets `A` of vertices;
* `edgeExpansion G`: the edge expansion (Cheeger constant) of a finite graph, and
  `expansionConst_one`: it is the expansion constant of `S` in degree `0`;
* `cohomologyVanishes_one_iff`: reduced cohomology in degree `0` vanishes if and only if the graph
  is connected.

The comparison is in N. Linial, R. Meshulam, *Homological connectivity of random 2-complexes*
(2006), and D. Dotterrer, M. Kahle, *Coboundary expanders* (arXiv:1012.5316).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

variable {α : Type*} [DecidableEq α] {S : Set (Finset α)}

/-- The graph of the vertices and edges of a complex. -/
def skeletonGraph (S : Set (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ {u, v} ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem skeletonGraph_adj {u v : α} : (skeletonGraph S).Adj u v ↔ u ≠ v ∧ {u, v} ∈ S := Iff.rfl

/-- It is the graph of the link of the empty face used in Garland's method. -/
theorem linkGraph_empty {β : Type*} [LinearOrder β] (S : Set (Finset β)) :
    SetChain.linkGraph S ∅ = skeletonGraph S := by
  ext u v
  simp [SetChain.linkGraph, skeletonGraph_adj]

theorem cobdTwo_singleton (φ : Finset α → ZMod 2) (v : α) : cobdTwo φ {v} = φ ∅ := by
  simp [cobdTwo_apply]

theorem cobdTwo_pair (φ : Finset α → ZMod 2) {u v : α} (h : u ≠ v) :
    cobdTwo φ {u, v} = φ {v} + φ {u} := by
  have h1 : ({u, v} : Finset α).erase u = {v} := by
    rw [Finset.erase_insert]; simpa using h
  have h2 : ({u, v} : Finset α).erase v = {u} := by
    rw [Finset.pair_comm, Finset.erase_insert]; simpa using h.symm
  rw [cobdTwo_apply, Finset.sum_pair h, h1, h2]

/-- **Reduced cohomology in degree zero vanishes if and only if the graph is connected** (in the
sense that any two vertices are joined by a path). -/
theorem cohomologyVanishes_one_iff (hV : ∀ v, {v} ∈ S) :
    CohomologyVanishes S 1 ↔ (skeletonGraph S).Preconnected := by
  classical
  constructor
  · intro h u v
    obtain ⟨ψ, hψ⟩ := h (fun s => if ∃ w, s = {w} ∧ (skeletonGraph S).Reachable u w then 1 else 0)
      fun t ht hc => by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
        have hadj : (skeletonGraph S).Adj a b := skeletonGraph_adj.2 ⟨hab, ht⟩
        have hiff : (skeletonGraph S).Reachable u a ↔ (skeletonGraph S).Reachable u b :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        rw [cobdTwo_pair _ hab]
        simp only [Finset.singleton_inj, exists_eq_left', hiff]
        exact CharTwo.add_self_eq_zero _
    have hu := hψ {u} (hV u) (Finset.card_singleton u)
    have hv := hψ {v} (hV v) (Finset.card_singleton v)
    rw [cobdTwo_singleton] at hu hv
    rw [← hu] at hv
    simp only [Finset.singleton_inj, exists_eq_left', SimpleGraph.Reachable.refl, ite_true] at hv
    by_contra hne
    rw [ite_eq_right hne] at hv
    exact zero_ne_one hv
  · intro h φ hφ
    rcases isEmpty_or_nonempty α with he | ⟨⟨u⟩⟩
    · refine ⟨0, fun s _ hc => ?_⟩
      obtain ⟨v, -⟩ := Finset.card_eq_one.1 hc
      exact he.elim v
    have hconst : ∀ {a b}, (skeletonGraph S).Reachable a b → φ {a} = φ {b} := by
      rintro a b ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        obtain ⟨hne, hmem⟩ := skeletonGraph_adj.1 hadj
        have := hφ _ hmem (Finset.card_pair hne)
        rw [cobdTwo_pair _ hne, CharTwo.add_eq_zero] at this
        rw [← this, ih]
    refine ⟨fun _ => φ {u}, fun s _ hc => ?_⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
    rw [cobdTwo_singleton]
    exact hconst (h v u)

variable [Fintype α]

/-- The set of vertices on which a cochain does not vanish. -/
def vertexSupport (φ : Finset α → ZMod 2) : Finset α := univ.filter fun v => φ {v} ≠ 0

omit [DecidableEq α] in
theorem mem_vertexSupport {φ : Finset α → ZMod 2} {v : α} :
    v ∈ vertexSupport φ ↔ φ {v} ≠ 0 := by simp [vertexSupport]

omit [DecidableEq α] in
theorem hammingNorm_vertices (hV : ∀ v, {v} ∈ S) (φ : Finset α → ZMod 2) :
    (hammingNorm α).norm S 1 φ = #(vertexSupport φ) := by
  rw [hammingNorm_norm, Nat.cast_inj]
  refine (Finset.card_bij (fun v _ => {v}) (fun v hv => ?_) (fun _ _ _ _ => by simp)
    fun s hs => ?_).symm
  · exact Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2 ⟨hV v, Finset.card_singleton v⟩,
      mem_vertexSupport.1 hv⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (SetChain.mem_facesFin.1 h1).2
    exact ⟨v, mem_vertexSupport.2 h2, rfl⟩

open scoped Classical in
/-- The coboundary of the indicator function of a set `A` of vertices is the set of edges between
`A` and its complement. -/
theorem hammingNorm_cobdTwo_vertices (φ : Finset α → ZMod 2) :
    (hammingNorm α).norm S 2 (cobdTwo φ) =
      #((skeletonGraph S).interedges (vertexSupport φ) (vertexSupport φ)ᶜ) := by
  have key : ∀ x y : ZMod 2, x + y ≠ 0 ↔ (x ≠ 0 ∧ y = 0) ∨ (y ≠ 0 ∧ x = 0) := by decide
  rw [hammingNorm_norm, Nat.cast_inj]
  refine (Finset.card_bij (fun e _ => {e.1, e.2}) ?_ ?_ ?_).symm
  · rintro ⟨u, v⟩ he
    obtain ⟨h1, h2, h3⟩ := SimpleGraph.mem_interedges_iff _ |>.1 he
    obtain ⟨hne, hmem⟩ := skeletonGraph_adj.1 h3
    rw [Finset.mem_compl, mem_vertexSupport, not_not] at h2
    refine Finset.mem_filter.2 ⟨SetChain.mem_facesFin.2 ⟨hmem, Finset.card_pair hne⟩, ?_⟩
    rw [cobdTwo_pair _ hne, h2, zero_add]
    exact mem_vertexSupport.1 h1
  · rintro ⟨u, v⟩ he ⟨u', v'⟩ he' h
    obtain ⟨h1, h2, -⟩ := SimpleGraph.mem_interedges_iff _ |>.1 he
    obtain ⟨h1', h2', -⟩ := SimpleGraph.mem_interedges_iff _ |>.1 he'
    simp only [Finset.mem_compl] at h1 h2 h1' h2' h
    have hu : u ∈ ({u', v'} : Finset α) := h ▸ Finset.mem_insert_self _ _
    have hv : v ∈ ({u', v'} : Finset α) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl
    · rcases hv with rfl | rfl
      · exact absurd h1 h2
      · rfl
    · exact absurd h1 h2'
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨h3, h4⟩ := SetChain.mem_facesFin.1 h1
    obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.1 h4
    rw [cobdTwo_pair _ hne, key] at h2
    rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine ⟨(v, u), (SimpleGraph.mem_interedges_iff _).2 ⟨mem_vertexSupport.2 h, ?_, ?_⟩,
        Finset.pair_comm v u⟩
      · simpa [mem_vertexSupport] using h'
      · exact (skeletonGraph_adj.2 ⟨hne, h3⟩).symm
    · refine ⟨(u, v), (SimpleGraph.mem_interedges_iff _).2 ⟨mem_vertexSupport.2 h, ?_, ?_⟩, rfl⟩
      · simpa [mem_vertexSupport] using h'
      · exact skeletonGraph_adj.2 ⟨hne, h3⟩

/-- The distance of the indicator function of `A` from the coboundaries is `min (#A) (#Aᶜ)`. -/
theorem classNorm_vertices (hV : ∀ v, {v} ∈ S) (φ : Finset α → ZMod 2) :
    classNorm (hammingNorm α) S 1 φ = min (#(vertexSupport φ) : ℝ) #(vertexSupport φ)ᶜ := by
  have h0 : ∀ ψ : Finset α → ZMod 2, ψ ∅ = 0 → vertexSupport (φ + cobdTwo ψ) = vertexSupport φ :=
    fun ψ h => by
      ext v
      rw [mem_vertexSupport, mem_vertexSupport, Pi.add_apply, cobdTwo_singleton, h, add_zero]
  have h1 : ∀ ψ : Finset α → ZMod 2, ψ ∅ = 1 →
      vertexSupport (φ + cobdTwo ψ) = (vertexSupport φ)ᶜ := fun ψ h => by
    have key : ∀ x : ZMod 2, x + 1 ≠ 0 ↔ ¬ x ≠ 0 := by decide
    ext v
    rw [Finset.mem_compl, mem_vertexSupport, mem_vertexSupport, Pi.add_apply, cobdTwo_singleton, h,
      key]
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [← hammingNorm_vertices hV]
    exact classNorm_le_norm φ
  · refine (classNorm_le φ 1).trans_eq ?_
    rw [hammingNorm_vertices hV, h1 1 rfl]
  · obtain ⟨ψ, hψ⟩ := exists_classNorm_eq (N := hammingNorm α) (S := S) (n := 1) φ
    rw [hψ, hammingNorm_vertices hV]
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases this (ψ ∅) with h | h
    · rw [h0 ψ h]; exact min_le_left _ _
    · rw [h1 ψ h]; exact min_le_right _ _

/-- Every set of vertices is the support of a cochain. -/
theorem exists_vertexSupport_eq (A : Finset α) : ∃ φ : Finset α → ZMod 2, vertexSupport φ = A := by
  refine ⟨fun s => if s ⊆ A then 1 else 0, ?_⟩
  ext v
  simp [mem_vertexSupport]

open scoped Classical in
/-- **Expansion in degree zero is edge expansion**: `S` is `ε`-expanding on the vertices if and only
if at least `ε · min (#A) (#Aᶜ)` edges join each set `A` of vertices to its complement. -/
theorem isExpanding_one_iff (hV : ∀ v, {v} ∈ S) {ε : ℝ} :
    IsExpanding (hammingNorm α) S 1 ε ↔ ∀ A : Finset α,
      ε * min (#A : ℝ) #Aᶜ ≤ #((skeletonGraph S).interedges A Aᶜ) := by
  constructor
  · intro h A
    obtain ⟨φ, rfl⟩ := exists_vertexSupport_eq A
    rw [← classNorm_vertices hV, ← hammingNorm_cobdTwo_vertices]
    exact h φ
  · intro h φ
    rw [classNorm_vertices hV, hammingNorm_cobdTwo_vertices]
    exact h _

open scoped Classical in
/-- The **edge expansion** (Cheeger constant) of a finite graph: the minimum of
`e(A, Aᶜ) / min (#A) (#Aᶜ)` over the sets `A` of vertices with `A` and `Aᶜ` nonempty (and `0` if
there is none). -/
def edgeExpansion (G : SimpleGraph α) : ℝ :=
  sInf {r | ∃ A : Finset α, A.Nonempty ∧ Aᶜ.Nonempty ∧ r = #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ}

/-- **The expansion constant in degree zero is the edge expansion of the graph**: the observation
before the definition of coboundary expansion in D. Dotterrer and M. Kahle, *Coboundary expanders*
(arXiv:1012.5316). -/
theorem expansionConst_one (hV : ∀ v, {v} ∈ S) :
    expansionConst (hammingNorm α) S 1 = edgeExpansion (skeletonGraph S) := by
  classical
  have hcob : ∀ φ : Finset α → ZMod 2, ¬ IsCoboundary S 1 φ ↔
      (vertexSupport φ).Nonempty ∧ (vertexSupport φ)ᶜ.Nonempty := fun φ => by
    rw [← classNorm_pos_iff (hammingNorm_faithful S), classNorm_vertices hV, lt_min_iff]
    simp only [Nat.cast_pos, Finset.card_pos]
  unfold expansionConst edgeExpansion
  congr 1
  ext r
  constructor
  · rintro ⟨φ, h1, rfl⟩
    refine ⟨vertexSupport φ, ((hcob φ).1 h1).1, ((hcob φ).1 h1).2, ?_⟩
    rw [classNorm_vertices hV, hammingNorm_cobdTwo_vertices]
  · rintro ⟨A, h1, h2, rfl⟩
    obtain ⟨φ, rfl⟩ := exists_vertexSupport_eq A
    refine ⟨φ, (hcob φ).2 ⟨h1, h2⟩, ?_⟩
    rw [classNorm_vertices hV, hammingNorm_cobdTwo_vertices]

end TopComb.Expansion
