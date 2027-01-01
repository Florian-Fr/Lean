module

public import TopComb.TverbergGraphs.MainTheorem

/-!
# Tverberg graphs without additional vertices

Let `r ≥ 3`, let `b(r)` be the largest prime power that divides `r`, and let `H` be a graph on the
vertices of `Δ_n` each of whose connected components is a graph of maximum degree at most
`(b(r) - 1)/2` whose blocks are chordal graphs or cycles, a tree of maximum degree at most `b(r)/2`,
or a star with at most `b(r) - 2` leaves. The deficits `ε_r(H)` and `ε_{b(r)}(H)` are zero, and
therefore `H` is a Tverberg graph for affine maps if `n ≥ (d + 1)(r - 1)`. For a prime power `q ≥ 3`
in place of `r` the same holds for continuous maps.

* `TopComb.TverbergGraphs.IsSmallComponent`: the three kinds of components;
* `TopComb.TverbergGraphs.graphDeficit_eq_zero`: the deficits are zero;
* `TopComb.TverbergGraphs.isTverbergGraph_affineMaps_of_isSmallComponent`: **Corollary 1.3 of
  arXiv:2611.41670**;
* `TopComb.TverbergGraphs.isTverbergGraph_continuousMaps_of_isSmallComponent`: the second statement
  of **Corollary 1.6 of arXiv:2611.41670**. -/

@[expose] public section

noncomputable section

open Finset TopComb.Chessboard

namespace TopComb.TverbergGraphs

open TverbergCounts

/-! ### Degrees and cycles in a component -/

section

variable {V : Type*} {H : SimpleGraph V} {C : H.ConnectedComponent}

/-- The degree of a vertex in its connected component is its degree in the graph. -/
theorem ncard_neighborSet_induce_supp (w : C.supp) :
    ((H.induce C.supp).neighborSet w).ncard = (H.neighborSet w).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext y
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · have hw : H.connectedComponentMk w.1 = C := w.2
    exact ⟨⟨y, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans hw⟩,
      h, rfl⟩

/-- An induced cycle of length at least four through a vertex of a component lies in the component.
-/
theorem OnLongInducedCycle.induce_supp {w : V} (h : OnLongInducedCycle H w) (hw : w ∈ C.supp) :
    OnLongInducedCycle (H.induce C.supp) ⟨w, hw⟩ := by
  obtain ⟨n, hn, e, i, rfl⟩ := h
  have hmem (j : Fin n) : e j ∈ C.supp := by
    have h1 := (SimpleGraph.preconnected_cycleGraph j i).map e.toHom
    exact (SimpleGraph.ConnectedComponent.sound h1).trans hw
  exact ⟨n, hn, ⟨⟨fun j => ⟨e j, hmem j⟩, fun j k h => e.injective (congrArg Subtype.val h)⟩,
    e.map_rel_iff⟩, i, rfl⟩

/-- A tree with at least two vertices has a vertex of degree one. -/
theorem exists_ncard_neighborSet_eq_one {W : Type*} [Finite W] [Nontrivial W] {T : SimpleGraph W}
    (hT : T.IsTree) : ∃ v, (T.neighborSet v).ncard = 1 := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact ⟨v, by rw [Set.ncard_eq_toFinset_card', ← hv]; rfl⟩

/-- In a complete graph every vertex is adjacent to all others. -/
theorem ncard_neighborSet_top {W : Type*} [Finite W] (v : W) :
    ((⊤ : SimpleGraph W).neighborSet v).ncard = Nat.card W - 1 := by
  have h : (⊤ : SimpleGraph W).neighborSet v = {v}ᶜ := by
    ext w
    simp [eq_comm]
  rw [h, Set.ncard_compl, Set.ncard_singleton]

/-- A complete graph that is a tree has at most two vertices. -/
theorem card_le_two_of_isTree_top {W : Type*} [Finite W] (h : (⊤ : SimpleGraph W).IsTree) :
    Nat.card W ≤ 2 := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact (Finite.card_le_one_iff_subsingleton.2 hW).trans one_le_two
  · obtain ⟨v, hv⟩ := exists_ncard_neighborSet_eq_one h
    rw [ncard_neighborSet_top] at hv
    omega

theorem ncard_neighborSet_lt_card {W : Type*} [Finite W] (G : SimpleGraph W) (v : W) :
    (G.neighborSet v).ncard < Nat.card W := by
  rw [← Set.ncard_univ]
  exact Set.ncard_lt_ncard
    (Set.ssubset_univ_iff.2 fun h => G.irrefl (v := v) (Set.eq_univ_iff_forall.1 h v))
    (Set.toFinite _)

end

/-! ### The three kinds of components -/

variable {V : Type*} (H : SimpleGraph V)

/-- The three kinds of components in Corollary 1.3 of arXiv:2611.41670 for an integer `b`:
(A) a graph whose blocks are chordal graphs or cycles and whose maximum degree is at most `(b -
1)/2`, (B) a tree of maximum degree at most `b/2`, (C) a star `K_{1,k}` with `k ≤ b - 2`. -/
def IsSmallComponent (b : ℕ) (C : H.ConnectedComponent) : Prop :=
  (IsBlockChordalOrCycle (H.induce C.supp) ∧
    ∀ v, ((H.induce C.supp).neighborSet v).ncard ≤ (b - 1) / 2) ∨
  ((H.induce C.supp).IsTree ∧ ∀ v, ((H.induce C.supp).neighborSet v).ncard ≤ b / 2) ∨
  ∃ u k, H.induce C.supp = SimpleGraph.starGraph u ∧ C.supp.ncard = k + 1 ∧ k ≤ b - 2

variable {H} {b m : ℕ} {C : H.ConnectedComponent}

theorem IsSmallComponent.isBlockChordalOrCycle (h : IsSmallComponent H b C) :
    IsBlockChordalOrCycle (H.induce C.supp) := by
  rcases h with h | h | ⟨u, k, h, -, -⟩
  · exact h.1
  · exact isBlockChordalOrCycle_of_isAcyclic h.1.isAcyclic
  · rw [h]
    exact isBlockChordalOrCycle_of_isAcyclic (SimpleGraph.isAcyclic_starGraph u)

variable [Fintype V]

/-- The degrees in the components of the three kinds are at most `b - 1`. -/
theorem IsSmallComponent.ncard_neighborSet_le (h : IsSmallComponent H b C) (hb : 3 ≤ b) {w : V}
    (hw : w ∈ C.supp) : (H.neighborSet w).ncard ≤ b - 1 := by
  rw [← ncard_neighborSet_induce_supp ⟨w, hw⟩]
  rcases h with h | h | ⟨u, k, -, hk, hkb⟩
  · have := h.2 ⟨w, hw⟩
    omega
  · have := h.2 ⟨w, hw⟩
    omega
  · have := ncard_neighborSet_lt_card (H.induce C.supp) ⟨w, hw⟩
    rw [Nat.card_coe_set_eq] at this
    omega

/-- The deficit `ε_m(C, u)` is zero if `2 deg(w) + χ_u(w) ≤ m` for all `w ∈ C`. -/
theorem componentDeficit_eq_zero_of_rooted (u : C.supp) (h : rootedDeficit H m C u = 0)
    (hcomplete : IsCompleteComponent H C → 2 * C.supp.ncard ≤ m + 1) :
    componentDeficit H m C = 0 := by
  rw [componentDeficit]
  split_ifs with h1 h2
  · rw [connBound_eq_left (hcomplete h1), Nat.sub_self]
  · rfl
  · exact Nat.le_zero.1 ((Nat.sInf_le (Set.mem_range_self u)).trans h.le)

/-- The deficits of the components of the three kinds are zero for all `m ≥ b ≥ 3`. -/
theorem IsSmallComponent.componentDeficit_eq_zero (h : IsSmallComponent H b C) (hb : 3 ≤ b)
    (hbm : b ≤ m) : componentDeficit H m C = 0 := by
  classical
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  have hcard : Nat.card C.supp = C.supp.ncard := Nat.card_coe_set_eq _
  -- a complete tree has at most two vertices
  have htree (hT : (H.induce C.supp).IsTree) (hC : IsCompleteComponent H C) :
      2 * C.supp.ncard ≤ m + 1 := by
    rw [show H.induce C.supp = ⊤ from hC] at hT
    have := card_le_two_of_isTree_top hT
    omega
  rcases h with ⟨-, h⟩ | ⟨hT, h⟩ | ⟨u, k, h, hk, hkb⟩
  · let u : C.supp := Classical.arbitrary _
    refine componentDeficit_eq_zero_of_rooted u (sum_eq_zero fun w hw => ?_) fun hC => ?_
    · have := h ⟨w, (mem_filter.1 hw).2⟩
      rw [ncard_neighborSet_induce_supp] at this
      change (H.neighborSet w).ncard ≤ _ at this
      split_ifs <;> omega
    · have := h u
      rw [show H.induce C.supp = ⊤ from hC, ncard_neighborSet_top, hcard] at this
      omega
  · -- the root is a leaf
    obtain ⟨u, hu⟩ : ∃ u : C.supp, ((H.induce C.supp).neighborSet u).ncard ≤ 1 := by
      rcases subsingleton_or_nontrivial C.supp with hs | hs
      · let u : C.supp := Classical.arbitrary _
        have h1 := ncard_neighborSet_lt_card (H.induce C.supp) u
        have h2 := Finite.card_le_one_iff_subsingleton.2 hs
        exact ⟨u, by omega⟩
      · obtain ⟨u, hu⟩ := exists_ncard_neighborSet_eq_one hT
        exact ⟨u, hu.le⟩
    refine componentDeficit_eq_zero_of_rooted u (sum_eq_zero fun w hw => ?_) (htree hT)
    have hw := (mem_filter.1 hw).2
    have h1 := h ⟨w, hw⟩
    have h2 : ¬OnLongInducedCycle H w := fun h' =>
      not_onLongInducedCycle_of_isAcyclic hT.isAcyclic _ (h'.induce_supp hw)
    rw [ncard_neighborSet_induce_supp] at h1 hu
    change (H.neighborSet w).ncard ≤ _ at h1
    split_ifs with h3
    · rcases h3 with rfl | h3
      · omega
      · exact absurd h3 h2
    · omega
  · rw [componentDeficit]
    split_ifs with h1 h2
    · rw [connBound_eq_left (htree (h ▸ SimpleGraph.isTree_starGraph u) h1), Nat.sub_self]
    · rfl
    · exact absurd ⟨u, h, by omega⟩ h2

/-- If all components are of the three kinds for `b ≥ 3`, the deficits `ε_m(H)`, `m ≥ b`, are zero.
-/
theorem graphDeficit_eq_zero (h : ∀ C : H.ConnectedComponent, IsSmallComponent H b C)
    (hb : 3 ≤ b) (hbm : b ≤ m) : graphDeficit H m = 0 :=
  sum_eq_zero fun C _ => (h C).componentDeficit_eq_zero hb hbm

/-! ### Tverberg graphs -/

variable {n d r : ℕ} {H : SimpleGraph (Fin (n + 1))}

/-- **Corollary 1.3 of arXiv:2611.41670.** Let `r ≥ 3`, `d ≥ 1`, `n ≥ N = (d + 1)(r - 1)`, and let
`b(r)` be the largest prime power that divides `r`. Let `H` be a graph on the vertices of `Δ_n` each
of whose connected components is (A) a graph of maximum degree at most `(b(r) - 1)/2` whose blocks
are chordal graphs or cycles, or (B) a tree of maximum degree at most `b(r)/2`, or (C) a star
`K_{1,k}` with `k ≤ b(r) - 2`. Then `H` is a Tverberg graph for affine maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_affineMaps_of_isSmallComponent (hr : 3 ≤ r) (hd : 1 ≤ d)
    (hn : (d + 1) * (r - 1) ≤ n)
    (h : ∀ C : H.ConnectedComponent, IsSmallComponent H (largestPrimePower r) C) :
    IsTverbergGraph r (affineMaps n d) H := by
  have hb := three_le_largestPrimePower hr
  have hbr : largestPrimePower r ≤ r :=
    Nat.le_of_dvd (by omega) (largestPrimePower_spec (by omega)).2
  refine isTverbergGraph_affineMaps_of_graphDeficit (by omega) hd
    (isBlockChordalOrCycle_of_components fun C => (h C).isBlockChordalOrCycle)
    (fun v => ((h (H.connectedComponentMk v)).ncard_neighborSet_le hb rfl).trans (by omega)) ?_
  rw [graphDeficit_eq_zero h hb hbr, graphDeficit_eq_zero h hb le_rfl]
  simpa using hn

/-- **Corollary 1.6 of arXiv:2611.41670, second statement.** Let `q ≥ 3` be a prime power, `d ≥ 1`,
and `n ≥ N = (d + 1)(q - 1)`. Let `H` be a graph on the vertices of `Δ_n` each of whose connected
components is (A) a graph of maximum degree at most `(q - 1)/2` whose blocks are chordal graphs or
cycles, or (B) a tree of maximum degree at most `q/2`, or (C) a star `K_{1,k}` with `k ≤ q - 2`.
Then `H` is a Tverberg graph for continuous maps `Δ_n → ℝ^d`. -/
theorem isTverbergGraph_continuousMaps_of_isSmallComponent {q : ℕ} (hq : IsPrimePow q)
    (hq3 : 3 ≤ q) (hd : 1 ≤ d) (hn : (d + 1) * (q - 1) ≤ n)
    (h : ∀ C : H.ConnectedComponent, IsSmallComponent H q C) :
    IsTverbergGraph q (continuousMaps n d) H := by
  refine isTverbergGraph_continuousMaps_of_graphDeficit hq hd
    (isBlockChordalOrCycle_of_components fun C => (h C).isBlockChordalOrCycle)
    (fun v => (h (H.connectedComponentMk v)).ncard_neighborSet_le hq3 rfl) ?_
  rwa [graphDeficit_eq_zero h hq3 le_rfl, add_zero]

end TopComb.TverbergGraphs
