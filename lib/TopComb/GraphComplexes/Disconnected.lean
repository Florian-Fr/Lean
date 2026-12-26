module

public import TopComb.Evasive.Disconnected
public import TopComb.GraphComplexes.CriticalGraphs
public import TopComb.Morse.PartitionLattice

/-!
# The complex of disconnected graphs

The disconnected graphs on a set `V` with `n ≥ 3` vertices form a simplicial complex whose points
are the potential edges. It is homotopy equivalent to a wedge of `(n - 1)!` spheres of dimension
`n - 3`.

The proof is an explicit acyclic matching. Fix a vertex `v` and let `N` be the set of its
neighbours.

* If `N` contains two vertices `x ≠ y`, then adding or removing the edge `xy` does not change
  whether the graph is connected, since `x` and `y` are neighbours of `v`. So for a given `N` all
  graphs are paired.
* If `N` is empty, the graph is disconnected, and any other edge can be added or removed.
* If `N = {x}`, the graph is connected if and only if the graph without `v` is, and the matching is
  constructed by induction.

The critical graphs are the forests with two components in which, for some order `v₁, …, vₙ` of the
vertices, each `vᵢ` with `i ≥ 3` is joined to one of `v₁, …, vᵢ₋₁`.

* `TopComb.GraphComplexes.disconnectedGraphs V`, `TopComb.GraphComplexes.disconnectedComplex V`: the
  monotone property and its complex; `TopComb.GraphComplexes.map_disconnectedComplex` is the
  comparison with `TopComb.disconnectedGraphComplex`, whose points are elements of `Sym2 V`.
* `TopComb.GraphComplexes.hasCriticalGraphs_disconnectedGraphs`: the matching, with `(n - 1)!`
  critical graphs with `n - 2` edges.
* `TopComb.GraphComplexes.hasSphereMatching_disconnectedComplex`,
  `TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex`: the homotopy type.
* `TopComb.GraphComplexes.nonempty_homotopyEquiv_disconnectedComplex_properPartition`: the complex
  is homotopy equivalent to the order complex of the proper part of the partition lattice.

## References

* E. Babson, A. Björner, S. Linusson, J. Shareshian, V. Welker, *Complexes of not i-connected
  graphs*, arXiv:math/9705219: Proposition 2.1 (i).
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Sections 11.2 and 13.2.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap Nat

namespace TopComb.GraphComplexes

universe u

variable {V W : Type u}

/-! ### The property -/

variable (V) in
/-- The set of the disconnected graphs on `V`. -/
def disconnectedGraphs : Set (SimpleGraph V) := {G | ¬ G.Preconnected}

theorem mem_disconnectedGraphs {G : SimpleGraph V} : G ∈ disconnectedGraphs V ↔ ¬ G.Preconnected :=
  Iff.rfl

theorem isLowerSet_disconnectedGraphs : IsLowerSet (disconnectedGraphs V) :=
  fun _ _ h hG h' => hG (h'.mono h)

theorem mem_disconnectedGraphs_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G ∈ disconnectedGraphs V) : H ∈ disconnectedGraphs W :=
  fun hH => h fun x y => (e.reachable_iff).1 (hH (e x) (e y))

theorem isGraphProperty_disconnectedGraphs : IsGraphProperty (disconnectedGraphs V) :=
  fun _ _ ⟨e⟩ h => mem_disconnectedGraphs_of_iso e h

/-- The graph without edges is disconnected if there are at least two vertices. -/
theorem bot_mem_disconnectedGraphs [Nontrivial V] : ⊥ ∈ disconnectedGraphs V := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨p⟩ := h a b
  cases p with
  | nil => exact hab rfl
  | cons h _ => exact h

variable (V) in
/-- **The complex of disconnected graphs**, with the potential edges as points. -/
def disconnectedComplex : PreAbstractSimplicialComplex (PotentialEdge V) :=
  graphPropertyComplex (disconnectedGraphs V) isLowerSet_disconnectedGraphs

theorem mem_disconnectedComplex {σ : Finset (PotentialEdge V)} : σ ∈ disconnectedComplex V ↔
    σ.Nonempty ∧ ¬ (graphOfEdges (σ : Set (PotentialEdge V))).Preconnected := Iff.rfl

/-- The complex `TopComb.disconnectedGraphComplex V` is the same complex with points in `Sym2 V`. -/
theorem map_disconnectedComplex [DecidableEq (Sym2 V)] :
    (disconnectedComplex V).map Subtype.val = disconnectedGraphComplex V := by
  classical
  have key : ∀ σ : Finset (PotentialEdge V), (graphOfEdges (σ : Set (PotentialEdge V))) =
      SimpleGraph.fromEdgeSet ((σ.image Subtype.val : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro σ
    rw [Finset.coe_image]
    rfl
  refine SetLike.ext fun S => ?_
  rw [mem_map_iff, mem_disconnectedGraphComplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨hσ.1.image _, fun e he => ?_, key σ ▸ hσ.2⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 he
    exact e.2
  · rintro ⟨hne, hdiag, hS⟩
    have hT : (S.subtype (¬ ·.IsDiag)).image Subtype.val = S := by
      ext e
      simpa using hdiag e
    refine ⟨S.subtype (¬ ·.IsDiag), ⟨?_, ?_⟩, hT⟩
    · rw [← Finset.image_nonempty (f := Subtype.val), hT]
      exact hne
    · change ¬ (graphOfEdges _).Preconnected
      rwa [key, hT]

/-! ### Removing a vertex with at most one neighbour -/

section Option

variable {σ : Finset (PotentialEdge (Option W))}

/-- If the new vertex has no neighbour, the graph is disconnected. -/
theorem not_preconnected_of_newNeighbors_eq_empty [Nonempty W] (h : newNeighbors σ = ∅) :
    ¬ (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Preconnected := by
  intro hσ
  have w := Classical.arbitrary W
  obtain ⟨p⟩ := hσ none (some w)
  cases p with
  | @cons _ b _ hadj _ =>
    cases b with
    | none => exact hadj.ne rfl
    | some b =>
      rw [adj_none_some, h] at hadj
      exact Finset.notMem_empty b hadj

/-- If the new vertex has exactly one neighbour, the graph is connected if and only if the graph
without the new vertex is. -/
theorem preconnected_iff_of_newNeighbors_eq_singleton {x : W} (h : newNeighbors σ = {x}) :
    (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Preconnected ↔
      (graphOfEdges (oldEdges σ : Set (PotentialEdge W))).Preconnected := by
  have hx : (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Adj none (some x) :=
    adj_none_some.2 (h ▸ Finset.mem_singleton_self x)
  constructor
  · intro hσ a b
    refine reachable_map_of_adj (fun o : Option W => o.getD x) ?_ (hσ (some a) (some b))
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact .rfl
      | some b =>
        rw [adj_none_some, h, Finset.mem_singleton] at hab
        exact hab ▸ .rfl
    | some a =>
      cases b with
      | none =>
        replace hab := hab.symm
        rw [adj_none_some, h, Finset.mem_singleton] at hab
        exact hab ▸ .rfl
      | some b => exact (adj_some_some.1 hab).reachable
  · intro hσ
    have key : ∀ a b, (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Reachable
        (some a) (some b) := fun a b =>
      reachable_map_of_adj some (fun _ _ h => (adj_some_some.2 h).reachable) (hσ a b)
    have key' : ∀ a, (graphOfEdges (σ : Set (PotentialEdge (Option W)))).Reachable
        (some x) a := fun a => by
      cases a with
      | none => exact hx.symm.reachable
      | some a => exact key x a
    exact fun a b => (key' a).symm.trans (key' b)

end Option

/-! ### The matching -/

/-- **The matching on the disconnected graphs.** On a set with `n = m + 2` vertices there is an
acyclic matching of the disconnected graphs whose critical graphs are `(n - 1)!` graphs with `n - 2`
edges. The empty graph takes part in the matching. -/
theorem hasCriticalGraphs_disconnectedGraphs (m : ℕ) (V : Type u) [Finite V]
    (hV : Nat.card V = m + 2) : HasCriticalGraphs (disconnectedGraphs V) m (m + 1)! := by
  classical
  induction m generalizing V with
  | zero =>
    -- the only disconnected graph with two vertices is the empty graph
    have hempty : ∀ σ : Finset (PotentialEdge V), σ ∈ edgeSets (disconnectedGraphs V) ↔ σ = ∅ := by
      obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 hV
      intro σ
      constructor
      · intro hσ
        by_contra hne
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
        obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
        have hadj : (graphOfEdges (σ : Set (PotentialEdge V))).Adj x y :=
          graphOfEdges_adj.2 ⟨hxy, he⟩
        have hall : ∀ z, z = x ∨ z = y := by
          have h : ∀ z, z = a ∨ z = b := fun z => by
            have : z ∈ ({a, b} : Set V) := huniv ▸ Set.mem_univ z
            simpa using this
          intro z
          rcases h x with rfl | rfl <;> rcases h y with rfl | rfl
          · exact (hxy rfl).elim
          · exact h z
          · exact (h z).symm
          · exact (hxy rfl).elim
        refine hσ fun z z' => ?_
        rcases hall z with rfl | rfl <;> rcases hall z' with rfl | rfl
        exacts [.rfl, hadj.reachable, hadj.symm.reachable, .rfl]
      · rintro rfl hσ
        obtain ⟨p⟩ := hσ a b
        cases p with
        | nil => exact hab rfl
        | cons h _ => simp at h
    refine ⟨{∅}, .of_subset fun σ hσ => ?_, fun σ hσ => ?_, by simp⟩
    · simpa using (hempty σ).1 hσ
    · obtain rfl := Finset.mem_singleton.1 hσ
      exact ⟨(hempty _).2 rfl, rfl⟩
  | succ m ih =>
    -- it is sufficient to consider the vertices `Option W`
    suffices h : ∀ (W : Type u) [Finite W], Nat.card W = m + 2 →
        HasCriticalGraphs (disconnectedGraphs (Option W)) (m + 1) (m + 2)! by
      let W : Type u := ULift (Fin (m + 2))
      have hW : Nat.card W = m + 2 := by simp [W]
      have hWV : Nat.card (Option W) = Nat.card V := by rw [Finite.card_option, hW, hV]
      exact (h W hW).transfer_of_iso (Finite.card_eq.1 hWV).some fun _ _ ⟨e⟩ =>
        ⟨mem_disconnectedGraphs_of_iso e.symm, mem_disconnectedGraphs_of_iso e⟩
    intro W _ hW
    have := Fintype.ofFinite W
    have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨C, hC, hC', hcard⟩ := ih W hW
    let F : W × Finset (PotentialEdge W) → Finset (PotentialEdge (Option W)) :=
      fun p => ({p.1} : Finset W).map newEdge ∪ p.2.map oldEdge
    have hFN : ∀ p, newNeighbors (F p) = {p.1} := fun p => newNeighbors_map_union_map _ _
    have hFO : ∀ p, oldEdges (F p) = p.2 := fun p => oldEdges_map_union_map _ _
    have hF : Function.Injective F := fun p q h => Prod.ext
      (Finset.singleton_injective ((hFN p).symm.trans ((congrArg _ h).trans (hFN q))))
      ((hFO p).symm.trans ((congrArg _ h).trans (hFO q)))
    refine ⟨(Finset.univ ×ˢ C).image F, .patch newNeighbors fun N => ?_, fun σ hσ => ?_, ?_⟩
    · by_cases hN : N.Nontrivial
      · -- two neighbours of the new vertex: toggle the edge between them
        obtain ⟨x, hx, y, hy, hxy⟩ := hN
        have hxy' : some x ≠ some y := (Option.some_injective W).ne hxy
        have hnew : ∀ w, newEdge w ≠ potentialEdge hxy' := fun w =>
          (oldEdge_ne_newEdge (potentialEdge hxy) w).symm
        refine (HasCriticalSets.of_toggle (potentialEdge hxy') ?_).congr (fun _ => Iff.rfl) ?_
        · rintro σ ⟨hσ, rfl⟩
          have h := toggle_iff hxy' (adj_none_some.2 hx) (adj_none_some.2 hy)
            (P := fun G => ¬ G.Preconnected) fun G H hGH h h₁ h₂ =>
              not_congr (preconnected_congr_of_adj hGH h h₁ h₂)
          refine ⟨⟨h.1.2 hσ, ?_⟩, h.2.2 hσ, ?_⟩
          · ext w
            simp [hnew]
          · ext w
            simp [hnew]
        · rintro σ ⟨-, rfl⟩
          refine iff_of_false (fun h => ?_) id
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
          rw [hFN, Finset.coe_singleton] at hx hy
          exact hxy (hx.trans hy.symm)
      · rcases N.eq_empty_or_nonempty with rfl | hne
        · -- no neighbour: toggle any edge between old vertices
          obtain ⟨x, y, hxy⟩ := exists_pair_ne W
          have hnew : ∀ w, newEdge w ≠ oldEdge (potentialEdge hxy) := fun w =>
            (oldEdge_ne_newEdge _ w).symm
          refine (HasCriticalSets.of_toggle (oldEdge (potentialEdge hxy)) ?_).congr
            (fun _ => Iff.rfl) ?_
          · rintro σ ⟨hσ, h0⟩
            have h₁ : newNeighbors (insert (oldEdge (potentialEdge hxy)) σ) = ∅ := by
              rw [← h0]
              ext w
              simp [hnew]
            have h₂ : newNeighbors (σ.erase (oldEdge (potentialEdge hxy))) = ∅ := by
              rw [← h0]
              ext w
              simp [hnew]
            exact ⟨⟨not_preconnected_of_newNeighbors_eq_empty h₁, h₁⟩,
              not_preconnected_of_newNeighbors_eq_empty h₂, h₂⟩
          · rintro σ ⟨-, h0⟩
            refine iff_of_false (fun h => ?_) id
            obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
            exact Finset.singleton_ne_empty _ ((hFN p).symm.trans h0)
        · -- one neighbour: remove the new vertex
          obtain ⟨x, rfl⟩ : ∃ x, N = {x} := by
            obtain ⟨x, hx⟩ := hne
            refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
            by_contra hxy
            exact hN ⟨y, hy, x, hx, hxy⟩
          refine (hC.image oldEdge (({x} : Finset W).map newEdge) fun e h => ?_).congr
            (fun σ => ?_) ?_
          · obtain ⟨w, -, h⟩ := Finset.mem_map.1 h
            exact oldEdge_ne_newEdge _ _ h.symm
          · rw [image_eq_fiber]
            exact ⟨fun h => ⟨h.2, mt (preconnected_iff_of_newNeighbors_eq_singleton h.2).2 h.1⟩,
              fun h => ⟨mt (preconnected_iff_of_newNeighbors_eq_singleton h.1).1 h.2, h.1⟩⟩
          · intro σ hσ
            rw [image_eq_fiber] at hσ ⊢
            constructor
            · intro h
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
              exact ⟨hσ.1, (hFO p).symm ▸ (Finset.mem_product.1 hp).2⟩
            · rintro ⟨h, h'⟩
              refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, oldEdges σ),
                Finset.mem_product.2 ⟨Finset.mem_univ _, h'⟩, ?_⟩)
              change ({x} : Finset W).map newEdge ∪ _ = σ
              rw [← h]
              exact eq_map_union_map σ
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσ
      have hp := hC' _ (Finset.mem_product.1 hp).2
      refine ⟨mt (preconnected_iff_of_newNeighbors_eq_singleton (hFN p)).1 ?_, ?_⟩
      · rw [hFO]
        exact hp.1
      · change (_ ∪ _ : Finset _).card = _
        rw [card_map_union_map, Finset.card_singleton, hp.2, add_comm]
    · rw [Finset.card_image_of_injective _ hF, Finset.card_product, hcard, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hW, ← Nat.factorial_succ]

/-! ### The homotopy type -/

/-- The complex of disconnected graphs on `n = m + 3` vertices has an acyclic matching with one
critical vertex and `(n - 1)!` critical faces of dimension `n - 3`. -/
theorem hasSphereMatching_disconnectedComplex [Finite V] {m : ℕ} (hV : Nat.card V = m + 3) :
    HasSphereMatching (disconnectedComplex V) m (m + 2)! :=
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  (hasCriticalGraphs_disconnectedGraphs (m + 1) V hV).hasSphereMatching _
    ⟨_, bot_mem_disconnectedGraphs⟩

/-- **The complex of disconnected graphs** on `n ≥ 3` vertices is homotopy equivalent to a wedge of
`(n - 1)!` spheres of dimension `n - 3` (arXiv:math/9705219, Proposition 2.1 (i)). -/
theorem nonempty_homotopyEquiv_disconnectedComplex {V : Type} [Finite V] (hV : 3 ≤ Nat.card V) :
    Nonempty (Nerve.Poly (disconnectedComplex V) ≃ₕ
      TopCat.sphereBouquet (Nat.card V - 1)! (Nat.card V - 3)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hV
  have h := (hasSphereMatching_disconnectedComplex hm).nonempty_homotopyEquiv_sphereBouquet
    (Set.toFinite _)
  rwa [hm]

/-- **Disconnected graphs and partitions.** For `n ≥ 3` vertices the complex of disconnected graphs
is homotopy equivalent to the order complex of the poset of the partitions of the set of vertices
that are different from the partition into points and the partition with one block. -/
theorem nonempty_homotopyEquiv_disconnectedComplex_properPartition {V : Type} [Finite V]
    (hV : 3 ≤ Nat.card V) : Nonempty (Nerve.Poly (disconnectedComplex V) ≃ₕ
      (orderComplex (ProperPartition V)).Realization) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_disconnectedComplex hV
  obtain ⟨f⟩ := nonempty_homotopyEquiv_sphereBouquet_properPartition hV
  exact ⟨e.trans f.symm⟩

end TopComb.GraphComplexes
