module

public import TopComb.BoundedIndependence.Basic
public import TopComb.BoundedIndependence.CriticalSets

/-!
# Graphs with bounded degree and bounded independence number

Let `Iₙ(G)` be the complex of the sets of vertices of `G` without an independent set of size `n`,
and let `C(Iₙ(G))` be its collapsibility number.

* `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_colorable`:
  `C(Iₙ(G)) ≤ k (n - 1)` if `G` is `k`-colorable;
* `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_of_degree_le`:
  **`C(Iₙ(G)) ≤ Δ (n - 1)` if all degrees of `G` are at most `Δ ≥ 1`**;
* `TopComb.BoundedIndependence.isCollapsible_link_boundedIndepComplex_of_degree_le`: the bound
  `Δ (n - 1) - |A|` for the links of independent sets `A` outside the critical sets;
* `TopComb.BoundedIndependence.isCollapsible_boundedIndepComplex_two_of_degree_le`:
  `C(I₂(G)) ≤ ⌈(Δ + 1) / 2⌉` if all degrees of `G` are at most `Δ`.

## Proof

If `G` is `Δ`-colorable, then all faces of `Iₙ(G)` have at most `Δ (n - 1)` elements. In general the
proof is by induction on the number of vertices, for the links of the independent sets `A` with
`|A| < n` that are disjoint from all `Δ`-critical sets. If there is a critical set `C`, let `M` be a
maximum independent set of `G[C]`. The vertices of `M` are deleted or replaced by their links one
after the other. After the deletion of `u ∈ M` the other elements of `M` are in no critical set. The
link of `M` in `Iₙ(G)` is the join of the simplex on `C ∖ M` and of the complex `Iₙ₋ᵣ` of the graph
without `C`, where `r = |M|`, since no edge leaves `C`. This argument covers all `Δ ≥ 1`; Brooks'
theorem is not needed.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 5.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ}

/-! ### Colorable graphs -/

/-- A face of `Iₙ(G)` with a proper coloring with `k` colors has at most `k (n - 1)` elements. -/
theorem card_le_mul_of_isColorableOn {U : Finset V} (hU : U ∈ boundedIndepComplex G n)
    (hk : IsColorableOn G k U) : #U ≤ k * (n - 1) := by
  classical
  obtain ⟨c, hc, hc'⟩ := hk
  have h1 := card_le_mul_card_image_of_maps_to (s := U) (t := range k) (f := c)
    (fun x hx => mem_range.2 (hc x hx)) (n - 1) fun j _ => by
      have h2 := hU {x ∈ U | c x = j} (filter_subset _ _) fun x hx y hy _ hxy => by
        obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
        obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
        exact hc' x hx1 y hy1 hxy (hx2.trans hy2.symm)
      omega
  rwa [card_range, mul_comm] at h1

/-- **Colorable graphs** (Proposition 5.1 of arXiv:1912.12605): if the finite graph `G` is
`k`-colorable, then `C(Iₙ(G)) ≤ k (n - 1)`. -/
theorem isCollapsible_boundedIndepComplex_of_colorable [Finite V] (hG : G.Colorable k) (n : ℕ) :
    IsCollapsible (k * (n - 1)) (boundedIndepComplex G n) :=
  isCollapsible_of_card_le (Set.toFinite _) fun U hU =>
    card_le_mul_of_isColorableOn hU (isColorableOn_of_colorable hG U)

/-! ### Sets without outgoing edges -/

/-- Let `C` be a set of vertices that no edge leaves, let `M` be a maximum independent set in `C`,
and let `M ⊆ T`. Then `T` contains no independent set of size `n` if and only if `T ∖ C` contains no
independent set of size `n - |M|`. -/
theorem mem_boundedIndepComplex_iff_sdiff [DecidableEq V] {C M T : Finset V}
    (hC : ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C) (hMC : M ⊆ C) (hM : G.IsIndepSet (M : Set V))
    (hmax : ∀ I ⊆ C, G.IsIndepSet (I : Set V) → #I ≤ #M) (hMT : M ⊆ T) :
    T ∈ boundedIndepComplex G n ↔ T \ C ∈ boundedIndepComplex G (n - #M) := by
  constructor
  · intro h I hI hI'
    have hIC : ∀ x ∈ I, x ∉ C := fun x hx => (mem_sdiff.1 (hI hx)).2
    have h1 := h (I ∪ M) (union_subset (hI.trans sdiff_subset) hMT) (by
      rw [coe_union, SimpleGraph.IsIndepSet, Set.pairwise_union]
      refine ⟨hI', hM, fun x hx y hy _ => ⟨fun hxy => ?_, fun hyx => ?_⟩⟩
      · exact hIC x hx (hC y (hMC hy) x hxy.symm)
      · exact hIC x hx (hC y (hMC hy) x hyx))
    rw [card_union_of_disjoint (disjoint_left.2 fun x hx hxM => hIC x hx (hMC hxM))] at h1
    omega
  · intro h I hI hI'
    have h1 := h (I \ C) (sdiff_subset_sdiff hI Subset.rfl) (isIndepSet_mono sdiff_subset hI')
    have h2 := hmax (I ∩ C) inter_subset_right (isIndepSet_mono inter_subset_left hI')
    have h3 := card_sdiff_add_card_inter I C
    omega

/-- The union of an independent set in `C` and an independent set outside `C` is independent if no
edge leaves `C`. -/
theorem isIndepSet_union [DecidableEq V] {C A U : Finset V} (hC : ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C)
    (hA : G.IsIndepSet (A : Set V)) (hU : G.IsIndepSet (U : Set V)) (hAC : Disjoint A C)
    (hUC : U ⊆ C) : G.IsIndepSet ((A ∪ U : Finset V) : Set V) := by
  rw [coe_union, SimpleGraph.IsIndepSet, Set.pairwise_union]
  have h1 : ∀ x ∈ A, ∀ y ∈ U, ¬ G.Adj y x := fun x hx y hy h =>
    disjoint_left.1 hAC hx (hC y (hUC hy) x h)
  exact ⟨hA, hU, fun x hx y hy _ => ⟨fun h => h1 x hx y hy h.symm, h1 x hx y hy⟩⟩

/-- Let `C ⊆ W` be a set of vertices that no edge leaves, let `M` be a maximum independent set in
`C` and let `A` be disjoint from `C`. The link of `A ∪ M` in `Iₙ(G[W])` is the join of the simplex
on `C ∖ M` and of the link of `A` in `Iₙ₋ᵣ(G[W ∖ C])`, where `r = |M|`. -/
theorem isCollapsible_link_union_iff [DecidableEq V] {W C A M : Finset V} (hCW : C ⊆ W)
    (hC : ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C) (hMC : M ⊆ C) (hM : G.IsIndepSet (M : Set V))
    (hmax : ∀ I ⊆ C, G.IsIndepSet (I : Set V) → #I ≤ #M) (hAC : Disjoint A C) {d : ℕ} :
    IsCollapsible d (link (induced (boundedIndepComplex G n) W) (A ∪ M)) ↔
      IsCollapsible d (link (induced (boundedIndepComplex G (n - #M)) (W \ C)) A) := by
  have hL : IsLowerSet (link (induced (boundedIndepComplex G n) W) (A ∪ M)) :=
    isLowerSet_link (isLowerSet_induced (isLowerSet_boundedIndepComplex G n) W) _
  have hface : ∀ s : Finset V, s ∪ (A ∪ M) ∈ boundedIndepComplex G n ↔
      s \ C ∪ A ∈ boundedIndepComplex G (n - #M) := fun s => by
    rw [mem_boundedIndepComplex_iff_sdiff hC hMC hM hmax
      (subset_union_right.trans subset_union_right), union_sdiff_distrib, union_sdiff_distrib,
      sdiff_eq_empty_iff_subset.2 hMC, union_empty, sdiff_eq_self_of_disjoint hAC]
  rw [isCollapsible_iff_deletion (U := C \ M) hL fun s hs => ?_]
  · refine iff_of_eq (congrArg _ (Set.ext fun s => ?_))
    simp only [mem_deletion, mem_link, mem_induced, hface, union_subset_iff, disjoint_union_right,
      disjoint_union_left, subset_sdiff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4, h5, h6⟩, h7⟩
      have h8 : Disjoint s C := by
        rw [← union_sdiff_of_subset hMC]
        exact disjoint_union_right.2 ⟨h2, h7⟩
      rw [sdiff_eq_self_of_disjoint h8] at h3
      exact ⟨h1, h3, ⟨h4, h5⟩, h8, hAC⟩
    · rintro ⟨h1, h2, ⟨h3, h5⟩, h4, -⟩
      refine ⟨⟨⟨h1, disjoint_of_subset_right hMC h4⟩, ?_, h3, h5, hMC.trans hCW⟩,
        disjoint_of_subset_right sdiff_subset h4⟩
      rwa [sdiff_eq_self_of_disjoint h4]
  · obtain ⟨h1, h2, h3⟩ := hs
    have h4 : (s \ (C \ M)) \ C = s \ C := by
      rw [sdiff_sdiff_left, union_eq_right.2 sdiff_subset]
    refine ⟨disjoint_left.2 fun x hx hx' => ?_, ?_, union_subset (fun x hx => ?_)
      (subset_union_right.trans h3)⟩
    · refine disjoint_left.1 h1 (mem_sdiff.2 ⟨hx, fun h => ?_⟩) hx'
      rcases mem_union.1 hx' with h' | h'
      · exact disjoint_left.1 hAC h' (mem_sdiff.1 h).1
      · exact (mem_sdiff.1 h).2 h'
    · have h5 := (hface _).1 h2
      rw [h4] at h5
      exact (hface s).2 h5
    · by_cases hxC : x ∈ C
      · exact hCW hxC
      · exact h3 (mem_union_left _ (mem_sdiff.2 ⟨hx, fun h => hxC (mem_sdiff.1 h).1⟩))

/-! ### Bounded degree -/

section Degree

variable [Fintype V] [DecidableRel G.Adj] {Δ : ℕ}

/-- The bound for the links of independent sets outside the critical sets, for the graph induced on
a set `W` of vertices. -/
theorem isCollapsible_link_induced_of_degree_le [DecidableEq V] (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (W : Finset V) {n : ℕ} {A : Finset V} (hAW : A ⊆ W)
    (hA : G.IsIndepSet (A : Set V)) (hAn : #A < n)
    (hAC : ∀ C ⊆ W, IsCriticalSet G Δ C → Disjoint A C) :
    IsCollapsible (Δ * (n - 1) - #A) (link (induced (boundedIndepComplex G n) W) A) := by
  induction W using Finset.strongInduction generalizing n A with
  | H W ih =>
  have hX : IsLowerSet (induced (boundedIndepComplex G n) W) :=
    isLowerSet_induced (isLowerSet_boundedIndepComplex G n) W
  by_cases hcol : IsColorableOn G Δ W
  · -- all faces are small
    refine isCollapsible_of_card_le ((finite_induced _ W).subset (link_subset hX A)) fun s hs => ?_
    obtain ⟨h1, h2, h3⟩ := hs
    have h4 := card_le_mul_of_isColorableOn h2 (hcol.mono h3)
    rw [card_union_of_disjoint h1] at h4
    omega
  obtain ⟨C, hCW, hC⟩ := exists_isCriticalSet_subset hcol
  have hCadj : ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C := fun v hv w => hC.mem_of_adj hdeg hv
  have hAdC := hAC C hCW hC
  have hmul : ∀ m, m ≤ Δ * m := fun m => Nat.le_mul_of_pos_left m hΔ
  -- a maximum independent set of `G[C]`
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    (C.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)) card
    ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
  obtain ⟨hMC, hMi⟩ := mem_filter.1 hM
  rw [mem_powerset] at hMC
  replace hmax : ∀ I ⊆ C, G.IsIndepSet (I : Set V) → #I ≤ #M := fun I hI hI' =>
    hmax I (mem_filter.2 ⟨mem_powerset.2 hI, hI'⟩)
  suffices key : ∀ j, ∀ U ⊆ M, #U + j = #M → #(A ∪ U) < n → IsCollapsible
      (Δ * (n - 1) - #(A ∪ U)) (link (induced (boundedIndepComplex G n) W) (A ∪ U)) by
    simpa using key #M ∅ (empty_subset M) (by simp) (by simpa using hAn)
  intro j
  induction j with
  | zero =>
    intro U hU hc hUn
    obtain rfl := eq_of_subset_of_card_le hU (by omega)
    rw [card_union_of_disjoint (disjoint_of_subset_right hMC hAdC)] at hUn ⊢
    rw [isCollapsible_link_union_iff hCW hCadj hMC hMi hmax hAdC]
    refine (ih (W \ C) (sdiff_ssubset hCW hC.nonempty) (n := n - #U)
      (subset_sdiff.2 ⟨hAW, hAdC⟩) hA (by omega)
      fun D hD => hAC D (hD.trans sdiff_subset)).mono ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + #U := ⟨n - 1 - #U, by omega⟩
    have h1 := hmul #U
    have h2 : Δ * (m + 1 + #U - 1) = Δ * m + Δ * #U := by
      rw [show m + 1 + #U - 1 = m + #U by omega, mul_add]
    rw [h2, show m + 1 + #U - #U - 1 = m by omega]
    omega
  | succ j ihj =>
    intro U hU hc hUn
    obtain ⟨u, huM, huU⟩ := exists_mem_notMem_of_card_lt_card (show #U < #M by omega)
    have huAU : u ∉ A ∪ U := fun h => (mem_union.1 h).elim
      (fun h => disjoint_left.1 hAdC h (hMC huM)) huU
    have hUi : ∀ U' ⊆ M, G.IsIndepSet ((A ∪ U' : Finset V) : Set V) := fun U' hU' =>
      isIndepSet_union hCadj hA (isIndepSet_mono hU' hMi) hAdC (hU'.trans hMC)
    -- the deletion of `u`
    have h1 := ih (W.erase u) (erase_ssubset (hCW (hMC huM))) (n := n) (A := A ∪ U)
      (subset_erase.2 ⟨union_subset hAW ((hU.trans hMC).trans hCW), huAU⟩) (hUi U hU) hUn
      fun D hD hD' => by
        refine disjoint_union_left.2 ⟨hAC D (hD.trans (erase_subset _ _)) hD', ?_⟩
        refine disjoint_left.2 fun x hx hxD => ?_
        have h2 := hC.eq_of_mem hdeg hD' (hMC (hU hx)) hxD
        exact notMem_erase u W (hD (h2 ▸ hMC huM))
    have hdel : link (induced (boundedIndepComplex G n) (W.erase u)) (A ∪ U) =
        vertexDeletion (link (induced (boundedIndepComplex G n) W) (A ∪ U)) u := by
      rw [← link_vertexDeletion huAU, ← deletion_singleton, deletion_induced,
        sdiff_singleton_eq_erase]
    rw [hdel] at h1
    have hlk : link (link (induced (boundedIndepComplex G n) W) (A ∪ U)) {u} =
        link (induced (boundedIndepComplex G n) W) (A ∪ insert u U) := by
      rw [link_link_singleton _ huAU, union_insert]
    have hU' : insert u U ⊆ M := insert_subset huM hU
    have hcard : #(A ∪ insert u U) = #(A ∪ U) + 1 := by
      rw [union_insert, card_insert_of_notMem huAU]
    by_cases hn : #(A ∪ U) + 1 < n
    · have h2 := ihj (insert u U) hU' (by
        rw [card_insert_of_notMem huU]
        omega) (by omega)
      rw [← hlk, hcard] at h2
      have h3 := hmul (n - 1)
      exact .of_vertexDeletion_of_link (isLowerSet_link hX _) (by omega) h1 h2
    · rwa [vertexDeletion_eq_of_link_eq_empty (isLowerSet_link hX _)] at h1
      rw [hlk]
      exact link_eq_empty hX fun h =>
        notMem_boundedIndepComplex Subset.rfl (hUi _ hU') (by omega) h.1

/-- **Links of independent sets in graphs with bounded degree.** Let all degrees of the finite graph
`G` be at most `Δ ≥ 1`, and let `A` be an independent set with fewer than `n` elements such that
every `a ∈ A` can be joined in `G` to a vertex with degree less than `Δ`. Then
`C(lk(Iₙ(G), A)) ≤ Δ (n - 1) - |A|`.

For `Δ = 2` this is Proposition 5.3 of arXiv:1912.12605: a component of a finite graph with degrees
at most two is a path if and only if it contains a vertex with degree less than two. -/
theorem isCollapsible_link_boundedIndepComplex_of_degree_le [DecidableEq V] (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) {n : ℕ} {A : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hAn : #A < n) (hAdeg : ∀ a ∈ A, ∃ w, G.Reachable a w ∧ G.degree w < Δ) :
    IsCollapsible (Δ * (n - 1) - #A) (link (boundedIndepComplex G n) A) := by
  have h := isCollapsible_link_induced_of_degree_le hΔ hdeg univ (subset_univ A) hA hAn
    fun C _ hC => disjoint_left.2 fun a ha haC => by
      obtain ⟨w, hw, hw'⟩ := hAdeg a ha
      exact hw'.not_ge (hC.le_degree (hC.mem_of_reachable hdeg haC hw))
  rwa [show induced (boundedIndepComplex G n) univ = boundedIndepComplex G n from
    Set.ext fun s => and_iff_left (subset_univ s)] at h

/-- **Graphs with bounded degree** (Theorem 1.6 of arXiv:1912.12605): if all degrees of the finite
graph `G` are at most `Δ ≥ 1`, then `Iₙ(G)` is `Δ (n - 1)`-collapsible, that is,
`C(Iₙ(G)) ≤ Δ (n - 1)`.

The theorem is stated for `Δ ≥ 1`; for `Δ = 0` see `not_isCollapsible_boundedIndepComplex_bot`. For
`Δ = 2` this is Theorem 5.2 of arXiv:1912.12605. -/
theorem isCollapsible_boundedIndepComplex_of_degree_le (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (n : ℕ) : IsCollapsible (Δ * (n - 1)) (boundedIndepComplex G n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [boundedIndepComplex_zero]
    exact isCollapsible_empty _
  · have h := isCollapsible_link_boundedIndepComplex_of_degree_le hΔ hdeg (A := ∅) (n := n)
      (by simp [SimpleGraph.IsIndepSet]) (by simpa using hn) (by simp)
    simpa using h

/-- For `Δ = 0` the bound `C(Iₙ(G)) ≤ Δ (n - 1)` does not hold: for the graph with two vertices and
no edge the complex `I₂` consists of two points and is not `0`-collapsible. -/
theorem not_isCollapsible_boundedIndepComplex_bot :
    ¬ IsCollapsible 0 (boundedIndepComplex (⊥ : SimpleGraph (Fin 2)) 2) := by
  intro h
  have h1 := (le_collapsibilityNumber_boundedIndepComplex (G := (⊥ : SimpleGraph (Fin 2)))
    (A := univ) (fun x _ y _ _ h => h) rfl).trans h.collapsibilityNumber_le
  norm_num at h1

/-- In a finite graph with all degrees at most `Δ ≥ 1` every family of `Δ (n - 1) + 1` independent
sets with `n` elements has a rainbow independent set with `n` elements (Theorem 1.6 and Proposition
1.2 of arXiv:1912.12605). -/
theorem rainbowIndepNumber_le_of_degree_le (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (n : ℕ) :
    rainbowIndepNumber G n ≤ ((Δ * (n - 1) + 1 : ℕ) : ℕ∞) :=
  rainbowIndepNumber_le_of_isCollapsible (isCollapsible_boundedIndepComplex_of_degree_le hΔ hdeg n)

/-! ### Clique complexes -/

/-- **Clique complexes of graphs with bounded degree** (Theorem 1.7 of arXiv:1912.12605): if all
degrees of the finite graph `G` are at most `Δ`, then `C(I₂(G)) ≤ ⌈(Δ + 1) / 2⌉`. The bound is
written as `Δ / 2 + 1` with the division of natural numbers. -/
theorem isCollapsible_boundedIndepComplex_two_of_degree_le (hdeg : ∀ v, G.degree v ≤ Δ) :
    IsCollapsible (Δ / 2 + 1) (boundedIndepComplex G 2) := by
  classical
  suffices key : ∀ W : Finset V, IsCollapsible (Δ / 2 + 1) (induced (boundedIndepComplex G 2) W) by
    have h := key univ
    rwa [show induced (boundedIndepComplex G 2) univ = boundedIndepComplex G 2 from
      Set.ext fun s => and_iff_left (subset_univ s)] at h
  intro W
  induction W using Finset.induction_on with
  | empty =>
    refine isCollapsible_of_card_le (finite_induced _ _) fun s hs => ?_
    simp [subset_empty.1 hs.2]
  | insert v W hv ih =>
    have hX : IsLowerSet (induced (boundedIndepComplex G 2) (insert v W)) :=
      isLowerSet_induced (isLowerSet_boundedIndepComplex G 2) _
    refine .of_vertexDeletion_of_link hX (v := v) (k := Δ / 2) le_rfl ?_ ?_
    · rwa [← deletion_singleton, deletion_induced, sdiff_singleton_eq_erase, erase_insert hv]
    -- the link of `v` is a clique complex with vertices in the set of the neighbours of `v`
    have hclique : ∀ s ∈ link (induced (boundedIndepComplex G 2) (insert v W)) {v},
        s ⊆ G.neighborFinset v ∩ W := fun s hs x hx => by
      obtain ⟨h1, h2, h3⟩ := hs
      have hxv : x ≠ v := fun h => disjoint_singleton_right.1 h1 (h ▸ hx)
      have hvx := mem_boundedIndepComplex_two_iff.1 h2 (show v ∈ _ by simp)
        (show x ∈ _ by simp [hx]) hxv.symm
      exact mem_inter.2 ⟨(G.mem_neighborFinset v x).2 hvx,
        (mem_insert.1 (h3 (mem_union_left _ hx))).resolve_left hxv⟩
    refine (isCollapsible_of_isMissingFace_card_le (d := 1) (isLowerSet_link hX {v}) hclique
      fun t ht htm => ?_).mono ?_
    · by_contra! hcard
      refine htm.1 ⟨disjoint_singleton_right.2 fun h => ?_, ?_, union_subset (fun x hx => ?_)
        (by simp)⟩
      · exact G.irrefl ((G.mem_neighborFinset v v).1 (mem_inter.1 (ht h)).1)
      · rw [mem_boundedIndepComplex_two_iff]
        have hadj : ∀ x ∈ t, G.Adj v x := fun x hx =>
          (G.mem_neighborFinset v x).1 (mem_inter.1 (ht hx)).1
        rw [coe_union, coe_singleton, Set.union_singleton, SimpleGraph.isClique_insert]
        refine ⟨fun x hx y hy hxy => ?_, fun x hx _ => hadj x hx⟩
        have h1 : {x, y} ⊂ t := ssubset_of_subset_of_ne
          (insert_subset hx (singleton_subset_iff.2 hy)) fun h => by
            rw [← h, card_pair hxy] at hcard
            omega
        exact mem_boundedIndepComplex_two_iff.1 (htm.2 _ h1).2.1 (by simp) (by simp) hxy
      · exact mem_insert_of_mem (mem_inter.1 (ht hx)).2
    · have h1 := (card_le_card (inter_subset_left : G.neighborFinset v ∩ W ⊆ _)).trans (hdeg v)
      omega

/-- In a finite graph with all degrees at most `Δ` every family of `⌈(Δ + 1) / 2⌉ + 1` independent
pairs has a rainbow independent pair (Theorem 1.7 and Proposition 1.2 of arXiv:1912.12605). -/
theorem rainbowIndepNumber_two_le_of_degree_le (hdeg : ∀ v, G.degree v ≤ Δ) :
    rainbowIndepNumber G 2 ≤ ((Δ / 2 + 2 : ℕ) : ℕ∞) :=
  rainbowIndepNumber_le_of_isCollapsible (isCollapsible_boundedIndepComplex_two_of_degree_le hdeg)

end Degree

/-- In a finite `k`-colorable graph every family of `k (n - 1) + 1` independent sets with `n`
elements has a rainbow independent set with `n` elements (Propositions 5.1 and 1.2 of
arXiv:1912.12605). -/
theorem rainbowIndepNumber_le_of_colorable [Finite V] (hG : G.Colorable k) (n : ℕ) :
    rainbowIndepNumber G n ≤ ((k * (n - 1) + 1 : ℕ) : ℕ∞) :=
  rainbowIndepNumber_le_of_isCollapsible (isCollapsible_boundedIndepComplex_of_colorable hG n)

end TopComb.BoundedIndependence
