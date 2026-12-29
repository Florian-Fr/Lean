module

public import TopComb.Leray.ColorfulHelly
public import TopComb.Leray.FaceNumbers
public import TopComb.WeakSaturation.CompleteMultipartite

/-!
# Collapses and weak saturation: the colorful fractional Helly theorem

Let `S` be a `d`-collapsible complex. The sets of `d + 1` vertices that are not faces of `S` form a
hypergraph, and a `d`-collapsing sequence of `S` adds the other sets of `d + 1` vertices one after
the other. An elementary collapse at `σ ⊆ τ`, where `σ` has `d` vertices, adds the sets `σ ∪ {w}`
with `w ∈ τ ∖ σ`, while the sets `σ ∪ {v}` with `v ∉ τ` are present before. This shows that the
hypergraph is weakly saturated, and the weak saturation numbers bound the number of the faces.

* `TopComb.Leray.IsCollapsible.isWeaklySaturated_nonfaces`: the sets of `d + 1` vertices that are
  not faces form a weakly saturated hypergraph for `K_{(1, …, 1, n - d - r + 1)}`, if all faces have
  at most `d + r` vertices.
* `TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le`: the fractional Helly
  theorem for `d`-collapsible complexes, by weak saturation.
* `TopComb.Leray.IsCollapsible.isWeaklySaturated_rainbow_nonfaces`: the rainbow sets that are not
  faces form a directed weakly saturated hypergraph for the family of the hypergraphs
  `K_{(1, …, n i - r i + 1, …, 1)}`, if all faces with vertices of color `i` only have at most `r i`
  vertices, for the colors `i`.
* `TopComb.Leray.IsCollapsible.ncard_rainbow_faces_add_prod_le`: **the colorful fractional Helly
  theorem for `d`-collapsible complexes**: at most `∏ n i - ∏ (n i - r i)` of the rainbow sets are
  faces.
* `TopComb.Leray.IsCollapsible.exists_colorClass_mem`: the colorful Helly theorem for
  `d`-collapsible complexes.

## References

* D. Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*,
  arXiv:2408.15093.
* D. Bulavka, A. Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*,
  arXiv:2010.15765.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
-/

@[expose] public section

noncomputable section

open Finset Module TopComb.SetChain TopComb.WeakSaturation

namespace TopComb.Leray

variable {α : Type*} [DecidableEq α]

/-- **The first collapse that removes a missing edge.** Let `S` be a `d`-collapsible complex, let
`G` be a family of sets with `d + 1` vertices, and let `A` be a family that contains the members of
`G` that are not faces of `S`, but not all members of `G`. Then some `e ∈ G` outside `A` lies in a
face `τ` and has a vertex `w` such that all members of `G` of the form `(e ∖ {w}) ∪ {v}` with
`v ∉ τ` belong to `A`. -/
theorem IsCollapsible.exists_mem_notMem {d : ℕ} {S : Set (Finset α)} (hS : IsLowerSet S)
    (h : IsCollapsible d S) {G A : Finset (Finset α)} (hG : ∀ e ∈ G, #e = d + 1)
    (hA : ∀ e ∈ G, e ∉ S → e ∈ A) (hne : ¬ G ⊆ A) :
    ∃ e ∈ G, e ∉ A ∧ ∃ w ∈ e, ∃ τ ∈ S, e ⊆ τ ∧
      ∀ v ∉ τ, insert v (e.erase w) ∈ G → insert v (e.erase w) ∈ A := by
  replace h := h.exists_steps hS
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (fun e he => hA e he (Set.notMem_empty e)) hne
  | @head S S' hstep _ ih =>
    by_cases hA' : ∀ e ∈ G, e ∉ S' → e ∈ A
    · obtain ⟨e, he, heA, w, hw, τ, hτ, h1⟩ := ih (hstep.isLowerSet hS) hA'
      obtain ⟨σ, ρ, -, -, -, -, rfl⟩ := hstep
      exact ⟨e, he, heA, w, hw, τ, hτ.1, h1⟩
    push Not at hA'
    obtain ⟨e, he, heS', heA⟩ := hA'
    obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
    have heS : e ∈ S := by
      by_contra h
      exact heA (hA e he h)
    have hσe : σ ⊆ e := by
      by_contra h
      exact heS' ⟨heS, h⟩
    have heτ := hu e heS hσe
    have hσ : #σ = d := by
      rcases hc with hc | ⟨rfl, hc⟩
      · exact hc
      · have := card_le_card heτ
        have := hG e he
        omega
    obtain ⟨w, hw⟩ := card_eq_one.1 (show #(e \ σ) = 1 by
      rw [card_sdiff_of_subset hσe, hG e he, hσ, Nat.add_sub_cancel_left])
    have hwe : w ∈ e \ σ := hw ▸ mem_singleton_self w
    have hσw : e.erase w = σ := by rw [erase_eq, ← hw, Finset.sdiff_sdiff_eq_self hσe]
    refine ⟨e, he, heA, w, (mem_sdiff.1 hwe).1, τ, hτ, heτ, fun v hv hvG => hA _ hvG fun h => hv ?_⟩
    exact hu _ h (hσw ▸ subset_insert v _) (mem_insert_self v _)

/-- **The reduction of the fractional Helly theorem to weak saturation** (D. Chakraborti, M. Cho, J.
Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*, arXiv:2408.15093, Theorem 1.5
(1)). Let `S` be a `d`-collapsible complex on `n` vertices whose faces have at most `d + r ≤ n`
vertices. The hypergraph of the sets of `d + 1` vertices that are not faces of `S` is weakly
`K_{(1, …, 1, n - d - r + 1)}`-saturated in the complete `(d + 1)`-uniform hypergraph. -/
theorem IsCollapsible.isWeaklySaturated_nonfaces [Fintype α] {d r : ℕ} {S : Set (Finset α)}
    [DecidablePred (· ∈ S)] (hS : IsLowerSet S) (h : IsCollapsible d S)
    (hr : ∀ s ∈ S, #s ≤ d + r) (hn : d + r ≤ Fintype.card α) :
    IsWeaklySaturated (copies (completeMultipartite
      (starSizes (Fin.last d) (Fintype.card α - d - r + 1)))) (powersetCard (d + 1) univ)
        {e ∈ powersetCard (d + 1) (univ : Finset α) | e ∉ S} := by
  refine isWeaklySaturated_iff.2 ⟨filter_subset _ _, fun A hA hAG => ?_⟩
  have hcard : ∀ e ∈ powersetCard (d + 1) (univ : Finset α), #e = d + 1 :=
    fun e he => (mem_powersetCard.1 he).2
  obtain ⟨e, he, heA, w, hw, τ, hτ, heτ, h1⟩ := h.exists_mem_notMem hS hcard
    (fun e he heS => hA (mem_filter.2 ⟨he, heS⟩)) (fun h => hAG.2 h)
  have h2 : #(e.erase w) = d := by rw [card_erase_of_mem hw, hcard e he, Nat.add_sub_cancel]
  obtain ⟨X, hXτ, hX⟩ := exists_subset_card_eq (s := univ \ τ) (n := Fintype.card α - d - r) (by
    have := hr τ hτ
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega)
  have hXτ' : ∀ x ∈ X, x ∉ τ := fun x hx => (mem_sdiff.1 (hXτ hx)).2
  have hwX : w ∉ X := fun h => hXτ' w h (heτ hw)
  refine ⟨e, he, heA, star (e.erase w) (insert w X), ?_, ?_, fun f hf => ?_⟩
  · rw [← hX, ← card_insert_of_notMem hwX]
    refine star_mem_copies _ (by rw [h2, Fintype.card_fin]) (insert_nonempty w X)
      (disjoint_insert_right.2 ⟨notMem_erase w e, ?_⟩)
    exact disjoint_right.2 fun x hx h => hXτ' x hx (heτ (mem_of_mem_erase h))
  · exact mem_image.2 ⟨w, mem_insert_self w X, insert_erase hw⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
    rcases mem_insert.1 hx with rfl | hx
    · rw [insert_erase hw]
      exact mem_insert_self e A
    · refine mem_insert_of_mem (h1 x (hXτ' x hx) (mem_powersetCard.2 ⟨subset_univ _, ?_⟩))
      rw [card_insert_of_notMem fun h => hXτ' x hx (heτ (mem_of_mem_erase h)), h2]

/-- **The fractional Helly theorem for `d`-collapsible complexes** (G. Kalai, *Intersection patterns
of convex sets* (1984)), with the proof by weak saturation of D. Chakraborti, M. Cho, J. Kim, M.
Kim, *Colorful fractional Helly theorem via weak saturation*, arXiv:2408.15093, Theorem 1.3 (1). Let
`S` be a `d`-collapsible complex on `n` vertices whose faces have at most `d + r ≤ n` vertices. Then
at most `C(n, d + 1) - C(n - r, d + 1)` faces have `d + 1` vertices. The theorem
`TopComb.Leray.IsCollapsible.ncard_faces_succ_add_choose_le` has another proof, with set pairs. -/
theorem IsCollapsible.ncard_faces_succ_add_choose_le_of_add_le [Fintype α] {d r : ℕ}
    {S : Set (Finset α)} (hS : IsLowerSet S) (h : IsCollapsible d S) (hr : ∀ s ∈ S, #s ≤ d + r)
    (hn : d + r ≤ Fintype.card α) :
    (faces S (d + 1)).ncard + (Fintype.card α - r).choose (d + 1) ≤
      (Fintype.card α).choose (d + 1) := by
  classical
  have h1 := (h.isWeaklySaturated_nonfaces hS hr hn).weakSaturationNumber_le
  rw [weakSaturationNumber_complete hn] at h1
  have h2 : faces S (d + 1) =
      (({e ∈ powersetCard (d + 1) (univ : Finset α) | e ∈ S} : Finset (Finset α)) :
        Set (Finset α)) := by
    ext s
    simp [faces, and_comm]
  have h3 : #(powersetCard (d + 1) (univ : Finset α)) = (Fintype.card α).choose (d + 1) := by
    rw [card_powersetCard, card_univ]
  rw [h2, Set.ncard_coe_finset, ← h3,
    ← card_filter_add_card_filter_not (s := powersetCard (d + 1) (univ : Finset α)) (· ∈ S)]
  exact Nat.add_le_add_left h1 _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The reduction of the colorful fractional Helly theorem to weak saturation** (D. Chakraborti,
M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak saturation*, arXiv:2408.15093,
Theorem 1.5 (2)). Let `S` be a `d`-collapsible complex whose vertices are colored with `d + 1`
colors, with `n i` vertices of color `i`, such that every face with vertices of color `i` only has
at most `r i` vertices. The hypergraph of the rainbow sets that are not faces of `S` is
directed weakly saturated in the complete `(d + 1)`-partite hypergraph, for the family of the
hypergraphs `K_{(1, …, n i - r i + 1, …, 1)}`, for the `d + 1` colors `i`. -/
theorem IsCollapsible.isWeaklySaturated_rainbow_nonfaces [Fintype α] {d : ℕ} {S : Set (Finset α)}
    [DecidablePred (· ∈ S)] (hS : IsLowerSet S) (h : IsCollapsible d S)
    (hι : Fintype.card ι = d + 1) (c : α → ι) {n r : ι → ℕ} (hn : ∀ i, #{v | c v = i} = n i)
    (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ r i) :
    IsWeaklySaturated (⋃ i, directedCopies Sigma.fst c (completeMultipartite
      (starSizes i (n i - r i + 1)))) (rainbowSets c) {e ∈ rainbowSets c | e ∉ S} := by
  refine isWeaklySaturated_iff.2 ⟨filter_subset _ _, fun A hA hAG => ?_⟩
  have hcard : ∀ e ∈ rainbowSets c, #e = d + 1 := fun e he => (card_of_mem_rainbowSets he).trans hι
  obtain ⟨e, he, heA, w, hw, τ, hτ, heτ, h1⟩ := h.exists_mem_notMem hS hcard
    (fun e he heS => hA (mem_filter.2 ⟨he, heS⟩)) (fun h => hAG.2 h)
  obtain ⟨X, hXτ, hX⟩ := exists_subset_card_eq
      (s := ({v | c v = c w} : Finset α) \ {v ∈ τ | c v = c w}) (n := n (c w) - r (c w)) (by
    have := hr _ (hS (filter_subset (c · = c w) τ) hτ) (c w) (by simp)
    rw [card_sdiff_of_subset (filter_subset_filter _ (subset_univ τ)), hn]
    omega)
  have hXc : ∀ x ∈ X, c x = c w := fun x hx => (mem_filter.1 (mem_sdiff.1 (hXτ hx)).1).2
  have hXτ' : ∀ x ∈ X, x ∉ τ := fun x hx h =>
    (mem_sdiff.1 (hXτ hx)).2 (mem_filter.2 ⟨h, hXc x hx⟩)
  have hwX : w ∉ X := fun h => hXτ' w h (heτ hw)
  refine ⟨e, he, heA, star (e.erase w) (insert w X), ?_, ?_, fun f hf => ?_⟩
  · refine Set.mem_iUnion.2 ⟨c w, ?_⟩
    rw [← hX, ← card_insert_of_notMem hwX]
    obtain ⟨h2, h3⟩ := card_filter_erase_of_mem_rainbowSets he hw
    refine star_mem_directedCopies h2 h3 (insert_nonempty w X) fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    exacts [rfl, hXc x hx]
  · exact mem_image.2 ⟨w, mem_insert_self w X, insert_erase hw⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hf
    rcases mem_insert.1 hx with rfl | hx
    · rw [insert_erase hw]
      exact mem_insert_self e A
    · exact mem_insert_of_mem (h1 x (hXτ' x hx) (insert_erase_mem_rainbowSets he hw (hXc x hx)).2)

/-- **The colorful fractional Helly theorem for `d`-collapsible complexes** (D. Bulavka, A.
Goodarzi, M. Tancer, *Optimal bounds for the colorful fractional Helly theorem*, arXiv:2010.15765,
Proposition 9; D. Chakraborti, M. Cho, J. Kim, M. Kim, *Colorful fractional Helly theorem via weak
saturation*, arXiv:2408.15093, Theorem 1.4). Let `S` be a `d`-collapsible complex whose vertices are
colored with `d + 1` colors, with `n i` vertices of color `i`, such that every face with vertices of
color `i` only has at most `r i` vertices. Then at most `∏ n i - ∏ (n i - r i)` faces have exactly
one vertex of every color. -/
theorem IsCollapsible.ncard_rainbow_faces_add_prod_le [Finite α] {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (hι : Fintype.card ι = d + 1) (c : α → ι)
    {n r : ι → ℕ} (hn : ∀ i, {v | c v = i}.ncard = n i)
    (hr : ∀ s ∈ S, ∀ i, (∀ v ∈ s, c v = i) → #s ≤ r i) :
    {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = 1}.ncard + ∏ i, (n i - r i) ≤ ∏ i, n i := by
  classical
  have := Fintype.ofFinite α
  have hn' : ∀ i, #{v | c v = i} = n i := fun i => by
    rw [← hn i, ← Set.ncard_coe_finset, coe_filter_univ]
  have h1 := (h.isWeaklySaturated_rainbow_nonfaces hS hι c hn' hr).weakSaturationNumber_le
  rw [weakSaturationNumber_multipartite c hn'] at h1
  have h2 : #(rainbowSets c) = ∏ i, n i := by
    have := card_filter_rainbowSets c univ
    rw [filter_true_of_mem fun e _ => subset_univ e] at this
    rw [this]
    exact prod_congr rfl fun i _ => hn' i
  have h3 : {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = 1} =
      (({e ∈ rainbowSets c | e ∈ S} : Finset (Finset α)) : Set (Finset α)) := by
    ext s
    simp [rainbowSets, and_comm]
  rw [h3, Set.ncard_coe_finset, ← h2,
    ← card_filter_add_card_filter_not (s := rainbowSets c) (· ∈ S)]
  exact Nat.add_le_add_left h1 _

/-- **The colorful Helly theorem for `d`-collapsible complexes** (see arXiv:2408.15093, Theorem 1.3
(2)): if the vertices of a nonempty `d`-collapsible complex are colored with `d + 1` colors and all
rainbow sets of `d + 1` vertices are faces, then the set of all vertices of some color is a face. -/
theorem IsCollapsible.exists_colorClass_mem [Fintype α] {d : ℕ} {S : Set (Finset α)}
    (hS : IsLowerSet S) (h : IsCollapsible d S) (hne : S.Nonempty) (hι : Fintype.card ι = d + 1)
    (c : α → ι) (hc : ∀ s : Finset α, (∀ i, #{v ∈ s | c v = i} = 1) → s ∈ S) :
    ∃ i, univ.filter (fun v => c v = i) ∈ S := by
  classical
  by_contra hcon
  push Not at hcon
  have hpos : ∀ i, 0 < #{v | c v = i} := fun i => by
    rw [card_pos, nonempty_iff_ne_empty]
    intro h0
    obtain ⟨s, hs⟩ := hne
    exact hcon i (h0 ▸ hS (empty_subset s) hs)
  have h1 := h.ncard_rainbow_faces_add_prod_le hS hι c (n := fun i => #{v | c v = i})
    (r := fun i => #{v | c v = i} - 1) (fun i => by rw [← Set.ncard_coe_finset, coe_filter_univ])
    (fun s hs i hi => ?_)
  · have h2 : {s | s ∈ S ∧ ∀ i, #{v ∈ s | c v = i} = 1} =
        ((rainbowSets c : Finset (Finset α)) : Set (Finset α)) := by
      ext s
      simp only [rainbowSets, Set.mem_ofPred_eq, coe_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hc s h, h⟩⟩
    have h3 := card_filter_rainbowSets c univ
    rw [filter_true_of_mem fun e _ => subset_univ e] at h3
    rw [h2, Set.ncard_coe_finset, h3] at h1
    have h4 : 0 < ∏ i, (#{v | c v = i} - (#{v | c v = i} - 1)) := prod_pos fun i _ => by
      have := hpos i
      omega
    omega
  · have h2 : s ⊆ ({v | c v = i} : Finset α) := fun v hv => mem_filter.2 ⟨mem_univ v, hi v hv⟩
    have h3 := card_lt_card (h2.ssubset_of_ne fun h => hcon i (h ▸ hs))
    omega

/-- **The fractional Helly theorem** with the bound of G. Kalai, *Intersection patterns of convex
sets* (1984) (see arXiv:2408.15093, Theorem 1.1). Let `U i` be `n` convex sets in a real vector
space of dimension `d`, and let `d + r ≤ n`. If no `d + r + 1` of the sets have a common point, then
at most `C(n, d + 1) - C(n - r, d + 1)` of the families of `d + 1` sets have a common point. -/
theorem ncard_nonempty_iInter_add_choose_le_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ] {U : κ → Set E} (hU : ∀ i, Convex ℝ (U i))
    {r : ℕ} (hr : finrank ℝ E + r ≤ Fintype.card κ)
    (h : ∀ s : Finset κ, #s = finrank ℝ E + r + 1 → ¬ (⋂ i ∈ s, U i).Nonempty) :
    {s : Finset κ | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty}.ncard +
      (Fintype.card κ - r).choose (finrank ℝ E + 1) ≤
        (Fintype.card κ).choose (finrank ℝ E + 1) := by
  have hset : {s : Finset κ | #s = finrank ℝ E + 1 ∧ (⋂ i ∈ s, U i).Nonempty} =
      faces (nerveFaces U) (finrank ℝ E + 1) := by
    ext s
    exact and_comm
  rw [hset]
  classical
  refine (isCollapsible_nerveFaces_of_convex hU).ncard_faces_succ_add_choose_le_of_add_le
    (isLowerSet_nerveFaces U) (fun s hs => ?_) hr
  by_contra hcard
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (s := s) (n := finrank ℝ E + r + 1) (by omega)
  exact h t ht (isLowerSet_nerveFaces U hts hs)

end TopComb.Leray
