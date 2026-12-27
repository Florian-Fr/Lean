module

public import TopComb.BoundedIndependence.Basic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Rainbow independent sets in claw-free graphs

A graph is claw-free if no vertex has three pairwise nonadjacent neighbours. For a claw-free graph
`G` with all degrees at most `Δ`, every family of `⌊(Δ / 2 + 1) (n - 1)⌋ + 1` independent sets with
`n` elements has a rainbow independent set with `n` elements.

* `TopComb.BoundedIndependence.IsClawFree G`: `G` is claw-free;
* `TopComb.BoundedIndependence.card_le_two_of_isMissingFace_link`: a link of `Iₙ(G)` that is a flag
  complex;
* `TopComb.BoundedIndependence.IsClawFree.isCollapsible_link_boundedIndepComplex`: for a claw-free
  graph `G` and an independent set `A` with `n - 1` elements, `C(lk(Iₙ(G), A)) ≤ ⌊(n - 1) Δ / 2⌋`;
* `TopComb.BoundedIndependence.IsClawFree.rainbowIndepNumber_le`: **the bound
  `f_G(n) ≤ ⌊(Δ / 2 + 1) (n - 1)⌋ + 1` for claw-free graphs**.

## Proof

Let `A` be an independent set with `n - 1` elements, and let `B` be the set of the vertices with at
least two neighbours in `A`. After the deletion of a part of `B` the link of `A` and the other part
of `B` is a flag complex, and its vertices have exactly one neighbour in `A`. A flag complex with
`u` vertices is `⌊u / 2⌋`-collapsible, and the number of the edges at `A` bounds `u + 2 |B|`.

For the rainbow sets the proof is by induction on `n`. Let `A` be a rainbow independent set with
`n - 1` elements. The theorem of Kalai and Meshulam is applied to the members of the family that are
not used by `A` and to the complex `{σ | σ ∪ A ∈ Iₙ(G)}`. This complex is the join of the link of
`A` and the simplex on `A`, so it has the same collapsibility number as the link.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Sections 5 and 6.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-! ### Claw-free graphs -/

variable (G) in
/-- A graph is **claw-free** if every independent set of neighbours of a vertex has at most two
elements, that is, no vertex has three pairwise nonadjacent neighbours. -/
def IsClawFree : Prop :=
  ∀ (v : V) (s : Finset V), (∀ u ∈ s, G.Adj v u) → G.IsIndepSet (s : Set V) → #s ≤ 2

/-- A graph is claw-free if and only if it has no induced subgraph isomorphic to `K₁,₃`. -/
theorem isClawFree_iff_isEmpty_embedding :
    IsClawFree G ↔ IsEmpty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G) := by
  classical
  constructor
  · refine fun h => ⟨fun f => ?_⟩
    have h1 := h (f (.inl 0)) (univ.image fun i : Fin 3 => f (.inr i)) (fun u hu => ?_) ?_
    · have h2 : Function.Injective fun i : Fin 3 => f (.inr i) :=
        f.injective.comp Sum.inr_injective
      rw [card_image_of_injective _ h2] at h1
      simp at h1
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      exact f.map_adj_iff.2 (by simp)
    · intro x hx y hy _
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      exact fun h => by simpa using f.map_adj_iff.1 h
  · intro h v s hs hsi
    by_contra! hcard
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show 3 ≤ #s from hcard)
    let e := (t.equivFinOfCardEq ht).symm
    have hadj : ∀ i, G.Adj v (e i) := fun i => hs _ (hts (e i).2)
    have hne : ∀ i, v ≠ e i := fun i => (hadj i).ne
    have hnadj : ∀ i j, ¬ G.Adj (e i) (e j) := fun i j hij =>
      hsi (hts (e i).2) (hts (e j).2) hij.ne hij
    refine h.false ⟨⟨Sum.elim (fun _ => v) (fun i => (e i : V)), ?_⟩, ?_⟩
    · rintro (i | i) (j | j) hij
      · exact congrArg _ (Subsingleton.elim i j)
      · exact absurd hij (hne j)
      · exact absurd hij.symm (hne i)
      · exact congrArg _ (e.injective (Subtype.ext hij))
    · rintro (i | i) (j | j)
      · exact iff_of_false G.irrefl (by simp)
      · exact iff_of_true (hadj j) (by simp)
      · exact iff_of_true (hadj i).symm (by simp)
      · exact iff_of_false (hnadj i j) (by simp)

/-! ### Links that are flag complexes -/

section Link

variable [DecidableEq V] [DecidableRel G.Adj]

/-- The counting argument for `card_le_two_of_isMissingFace_link`: `A` is an independent set with
`n - 1` elements, the vertices of `B` outside `A` have at most two neighbours in `A`, and those of
`τ` have at most one. If `τ` is minimal with `τ ∪ (A ∪ B) ∉ Iₙ(G)`, then `τ` has at most two
elements. -/
theorem card_le_two_of_forall_ssubset {A B τ : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hAn : #A + 1 = n) (hB : ∀ v ∈ B, v ∉ A → #{a ∈ A | G.Adj v a} ≤ 2)
    (hτA : ∀ v ∈ τ, v ∉ A) (hτ1 : ∀ v ∈ τ, #{a ∈ A | G.Adj v a} ≤ 1)
    (hτ : τ ∪ (A ∪ B) ∉ boundedIndepComplex G n)
    (hmin : ∀ σ ⊂ τ, σ ∪ (A ∪ B) ∈ boundedIndepComplex G n) : #τ ≤ 2 := by
  -- an independent set with `n` elements and as many elements of `A` as possible
  obtain ⟨I₀, hI₀, hI₀i, hI₀n⟩ := notMem_boundedIndepComplex_iff.1 hτ
  obtain ⟨I, hI, hmax⟩ := ({I ∈ (τ ∪ (A ∪ B)).powerset | G.IsIndepSet (I : Set V) ∧ #I = n} :
    Finset (Finset V)).exists_max_image (fun I => #(A ∩ I))
    ⟨I₀, mem_filter.2 ⟨mem_powerset.2 hI₀, hI₀i, hI₀n⟩⟩
  obtain ⟨hIs, hIi, hIn⟩ := mem_filter.1 hI
  rw [mem_powerset] at hIs
  have hτI : τ ⊆ I := by
    by_contra hcon
    refine notMem_boundedIndepComplex (I := I) (fun x hx => ?_) hIi hIn.ge
      (hmin (τ ∩ I) (ssubset_of_subset_of_ne inter_subset_left fun h =>
        hcon (inter_eq_left.1 h)))
    rcases mem_union.1 (hIs hx) with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨h, hx⟩)
    · exact mem_union_right _ h
  -- the elements of `A ∖ I` have at least two neighbours in `I ∖ A`
  have htwo : ∀ a ∈ A \ I, 2 ≤ #{v ∈ I \ A | G.Adj a v} := by
    intro a ha
    obtain ⟨haA, haI⟩ := mem_sdiff.1 ha
    by_contra! hlt
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ I \ A, ∀ v ∈ I \ A, G.Adj a v → v = u := by
      rcases ({v ∈ I \ A | G.Adj a v} : Finset V).eq_empty_or_nonempty with h | ⟨u, hu⟩
      · have : (I \ A).Nonempty := by
          rw [← card_pos]
          have := le_card_sdiff A I
          omega
        obtain ⟨u, hu⟩ := this
        exact ⟨u, hu, fun v hv hav => absurd (mem_filter.2 ⟨hv, hav⟩ : v ∈ filter _ _)
          (h ▸ notMem_empty v)⟩
      · exact ⟨u, (mem_filter.1 hu).1, fun v hv hav =>
          card_le_one.1 (Nat.le_of_lt_succ hlt) v (mem_filter.2 ⟨hv, hav⟩) u hu⟩
    obtain ⟨huI, huA⟩ := mem_sdiff.1 hu
    have hnadj : ∀ v ∈ I.erase u, ¬ G.Adj a v := fun v hv hav => by
      obtain ⟨hvu, hvI⟩ := mem_erase.1 hv
      by_cases hvA : v ∈ A
      · exact hA haA hvA hav.ne hav
      · exact hvu (huv v (mem_sdiff.2 ⟨hvI, hvA⟩) hav)
    have haI' : a ∉ I.erase u := fun h => haI (mem_of_mem_erase h)
    have h1 := hmax (insert a (I.erase u)) (mem_filter.2 ⟨mem_powerset.2 ?_, ?_, ?_⟩)
    · have h2 : A ∩ insert a (I.erase u) = insert a (A ∩ I) := by
        ext x
        simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h3, h4 | h4⟩
          · exact .inl h4
          · exact .inr ⟨h3, h4.2⟩
        · rintro (rfl | h3)
          · exact ⟨haA, .inl rfl⟩
          · exact ⟨h3.1, .inr ⟨fun h => huA (h ▸ h3.1), h3.2⟩⟩
      change #(A ∩ insert a (I.erase u)) ≤ #(A ∩ I) at h1
      rw [h2, card_insert_of_notMem fun h => haI (mem_inter.1 h).2] at h1
      omega
    · exact insert_subset (mem_union_right _ (mem_union_left _ haA))
        ((erase_subset _ _).trans hIs)
    · rw [coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
      exact ⟨isIndepSet_mono (erase_subset _ _) hIi,
        fun v hv _ => ⟨hnadj v hv, fun h => hnadj v hv h.symm⟩⟩
    · rw [card_insert_of_notMem haI', card_erase_add_one huI, hIn]
  -- counting the edges between `A ∖ I` and `I ∖ A`
  have h1 : 2 * #(A \ I) ≤ ∑ v ∈ I \ A, #{a ∈ A | G.Adj v a} := by
    calc 2 * #(A \ I) = ∑ a ∈ A \ I, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ A \ I, #((I \ A).bipartiteAbove G.Adj a) := sum_le_sum htwo
      _ = ∑ v ∈ I \ A, #((A \ I).bipartiteBelow G.Adj v) :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ _ := sum_le_sum fun v _ => card_le_card fun a ha => by
        obtain ⟨h3, h4⟩ := mem_filter.1 ha
        exact mem_filter.2 ⟨(mem_sdiff.1 h3).1, h4.symm⟩
  have hτsub : τ ⊆ I \ A := fun x hx => mem_sdiff.2 ⟨hτI hx, hτA x hx⟩
  have h2 : ∑ v ∈ I \ A, #{a ∈ A | G.Adj v a} ≤ #((I \ A) \ τ) * 2 + #τ * 1 := by
    rw [← sum_sdiff hτsub]
    refine Nat.add_le_add (sum_le_card_nsmul _ _ _ fun v hv => ?_)
      (sum_le_card_nsmul _ _ _ hτ1)
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hv
    obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
    refine hB v ?_ h6
    rcases mem_union.1 (hIs h5) with h | h
    · exact absurd h h4
    · exact (mem_union.1 h).resolve_left h6
  have h3 := card_sdiff_add_card_eq_card hτsub
  have h4 := card_sdiff_add_card_inter I A
  have h5 := card_sdiff_add_card_inter A I
  rw [inter_comm] at h5
  omega

/-- **A flag complex** (Lemma 5.4 of arXiv:1912.12605). Let `A` be an independent set with `n - 1`
elements such that every vertex outside `A` has at most two neighbours in `A`, and let `B` be the
set of the vertices with two different neighbours in `A`. Then the missing faces of `lk(Iₙ(G), A ∪
B)` have at most two elements. -/
theorem card_le_two_of_isMissingFace_link {A B : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hAn : #A + 1 = n) (h2 : ∀ v ∉ A, #{a ∈ A | G.Adj v a} ≤ 2)
    (hB : ∀ v, v ∈ B ↔ ∃ u ∈ A, ∃ w ∈ A, u ≠ w ∧ G.Adj u v ∧ G.Adj w v) {τ : Finset V}
    (hτ : IsMissingFace (link (boundedIndepComplex G n) (A ∪ B)) τ) : #τ ≤ 2 := by
  by_cases hdisj : Disjoint τ (A ∪ B)
  · refine card_le_two_of_forall_ssubset hA hAn (fun v _ => h2 v)
      (fun v hv hvA => disjoint_left.1 hdisj hv (mem_union_left _ hvA)) (fun v hv => ?_)
      (fun h => hτ.1 ⟨hdisj, h⟩) fun σ hσ => (hτ.2 σ hσ).2
    refine card_le_one.2 fun a ha b hb => by_contra fun hab => ?_
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    exact disjoint_left.1 hdisj hv (mem_union_right _
      ((hB v).2 ⟨a, ha1, b, hb1, hab, ha2.symm, hb2.symm⟩))
  · -- a vertex of `A ∪ B` is not in the link
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hdisj
    by_contra! hcard
    have h1 : {x} ⊂ τ := ssubset_of_subset_of_ne (singleton_subset_iff.2 hx) fun h => by
      rw [← h, card_singleton] at hcard
      omega
    exact disjoint_singleton_left.1 (hτ.2 _ h1).1 hx'

end Link

/-! ### The collapsibility number of the link -/

/-- In a claw-free graph a vertex has at most two neighbours in an independent set. -/
theorem IsClawFree.card_filter_adj_le [DecidableRel G.Adj] (hG : IsClawFree G) {A : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (v : V) : #{a ∈ A | G.Adj v a} ≤ 2 :=
  hG v _ (fun _ hu => (mem_filter.1 hu).2) (isIndepSet_mono (filter_subset _ _) hA)

section Degree

variable [Fintype V] [DecidableRel G.Adj] {Δ : ℕ}

/-- **Links in claw-free graphs** (Proposition 5.5 of arXiv:1912.12605): for a claw-free graph `G`
with all degrees at most `Δ` and an independent set `A` with `n - 1` elements,
`C(lk(Iₙ(G), A)) ≤ ⌊(n - 1) Δ / 2⌋`. -/
theorem IsClawFree.isCollapsible_link_boundedIndepComplex [DecidableEq V] (hG : IsClawFree G)
    (hdeg : ∀ v, G.degree v ≤ Δ) {A : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hAn : #A + 1 = n) :
    IsCollapsible ((n - 1) * Δ / 2) (link (boundedIndepComplex G n) A) := by
  have o : LinearOrder V := by classical exact linearOrderOfSTO WellOrderingRel
  obtain rfl : ‹DecidableEq V› = o.toDecidableEq := Subsingleton.elim _ _
  set S := link (boundedIndepComplex G n) A with hS
  have hSl : IsLowerSet S := isLowerSet_link (isLowerSet_boundedIndepComplex G n) A
  -- the vertices with one and with two neighbours in `A`
  set U : Finset V := {v | #{a ∈ A | G.Adj v a} = 1} with hU
  set B : Finset V := {v | #{a ∈ A | G.Adj v a} = 2} with hB
  have hA0 : ∀ v ∈ A, #{a ∈ A | G.Adj v a} = 0 := fun v hv =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha h => hA hv ha h.ne h)
  have hUB : Disjoint U B := disjoint_left.2 fun v h1 h2 => by
    have h3 := (mem_filter.1 h1).2
    have h4 := (mem_filter.1 h2).2
    omega
  -- the number of the edges at `A`
  have hcount : #U + 2 * #B ≤ (n - 1) * Δ := by
    calc #U + 2 * #B = ∑ v ∈ U, #{a ∈ A | G.Adj v a} + ∑ v ∈ B, #{a ∈ A | G.Adj v a} := by
          rw [sum_congr rfl fun v hv => (mem_filter.1 hv).2,
            sum_congr rfl fun v (hv : v ∈ B) => (mem_filter.1 hv).2]
          rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
      _ = ∑ v ∈ U ∪ B, #{a ∈ A | G.Adj v a} := (sum_union hUB).symm
      _ ≤ ∑ v, #(A.bipartiteBelow (fun a v => G.Adj v a) v) :=
        sum_le_sum_of_subset (subset_univ _)
      _ = ∑ a ∈ A, #(univ.bipartiteAbove (fun a v => G.Adj v a) a) :=
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).symm
      _ ≤ #A • Δ := sum_le_card_nsmul _ _ _ fun a _ => by
        refine le_trans (le_of_eq ?_) (hdeg a)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext v
        simp [bipartiteAbove, G.adj_comm]
      _ = (n - 1) * Δ := by rw [smul_eq_mul, ← hAn, Nat.add_sub_cancel]
  refine .of_partitions hSl B fun B₂ hB₂ _ => ⟨#U / 2, ?_, ?_⟩
  · have := card_le_card hB₂
    omega
  set X := link (deletion S (B \ B₂)) B₂ with hX
  have hmem : ∀ s, s ∈ X ↔ Disjoint s B₂ ∧ (Disjoint (s ∪ B₂) A ∧
      s ∪ (A ∪ B₂) ∈ boundedIndepComplex G n) ∧ Disjoint (s ∪ B₂) (B \ B₂) := fun s => by
    rw [hX, mem_link, mem_deletion, hS, mem_link, union_assoc, union_comm B₂ A]
  have hB₂A : Disjoint B₂ A := disjoint_left.2 fun v h1 h2 => by
    have h3 := (mem_filter.1 (hB₂ h1)).2
    have h4 := hA0 v h2
    omega
  -- the vertices have one neighbour in `A`
  have hXU : ∀ s ∈ X, s ⊆ U := by
    intro s hs v hv
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := (hmem s).1 hs
    have hvA : v ∉ A := fun h => disjoint_left.1 h2 (mem_union_left _ hv) h
    have h5 := hG.card_filter_adj_le hA v
    have h6 : #{a ∈ A | G.Adj v a} ≠ 2 := fun h => by
      have hvB : v ∈ B := mem_filter.2 ⟨mem_univ v, h⟩
      by_cases hv2 : v ∈ B₂
      · exact disjoint_left.1 h1 hv hv2
      · exact disjoint_left.1 h4 (mem_union_left _ hv) (mem_sdiff.2 ⟨hvB, hv2⟩)
    have h7 : #{a ∈ A | G.Adj v a} ≠ 0 := fun h => by
      refine notMem_boundedIndepComplex (I := insert v A) (insert_subset (mem_union_left _ hv)
        fun x hx => mem_union_right _ (mem_union_left _ hx)) ?_
        (by rw [card_insert_of_notMem hvA, hAn]) h3
      rw [coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
      have h8 := filter_eq_empty_iff.1 (card_eq_zero.1 h)
      exact ⟨hA, fun a ha _ => ⟨h8 ha, fun h => h8 ha h.symm⟩⟩
    exact mem_filter.2 ⟨mem_univ v, by omega⟩
  have h := isCollapsible_of_isMissingFace_card_le (d := 1) (S := X)
    (isLowerSet_link (isLowerSet_deletion hSl _) _) hXU fun t ht htm => ?_
  · simpa using h
  have hUA : Disjoint U A := disjoint_left.2 fun v h1 h2 => by
    have h3 := (mem_filter.1 h1).2
    have h4 := hA0 v h2
    omega
  have htmem : ∀ s ⊆ t, s ∈ X ↔ s ∪ (A ∪ B₂) ∈ boundedIndepComplex G n := fun s hs => by
    have h1 := hs.trans ht
    refine (hmem s).trans ⟨fun h => h.2.1.2, fun h => ⟨hUB.mono h1 hB₂, ⟨?_, h⟩, ?_⟩⟩
    · exact disjoint_union_left.2 ⟨hUA.mono_left h1, hB₂A⟩
    · exact disjoint_union_left.2 ⟨hUB.mono h1 sdiff_subset, disjoint_sdiff⟩
  exact card_le_two_of_forall_ssubset hA hAn (fun v _ _ => hG.card_filter_adj_le hA v)
    (fun v hv => disjoint_left.1 hUA (ht hv)) (fun v hv => (mem_filter.1 (ht hv)).2.le)
    (fun h => htm.1 ((htmem t Subset.rfl).2 h)) fun σ hσ => (htmem σ hσ.1).1 (htm.2 σ hσ)

/-! ### Rainbow independent sets -/

/-- In a claw-free graph with all degrees at most `Δ` every family of at least
`⌊(Δ / 2 + 1) (n - 1)⌋ + 1` independent sets with at least `n` elements has a rainbow independent
set with `n` elements (Theorem 1.9 of arXiv:1912.12605). -/
theorem IsClawFree.exists_isRainbow_isIndepSet (hG : IsClawFree G) (hdeg : ∀ v, G.degree v ≤ Δ)
    (n : ℕ) {ι : Type*} [Fintype ι] (hι : (Δ + 2) * (n - 1) / 2 < Fintype.card ι)
    (J : ι → Finset V) (hJ : ∀ i, G.IsIndepSet (J i : Set V)) (hJn : ∀ i, n ≤ #(J i)) :
    ∃ I, IsRainbow J I ∧ G.IsIndepSet (I : Set V) ∧ #I = n := by
  classical
  induction n with
  | zero => exact ⟨∅, isRainbow_empty J, by simp [SimpleGraph.IsIndepSet], card_empty⟩
  | succ m ih =>
  rw [Nat.add_sub_cancel] at hι
  -- a rainbow independent set with one element less
  obtain ⟨A, ⟨c, hc, hcA⟩, hA, hAm⟩ := ih (lt_of_le_of_lt (Nat.div_le_div_right
    (Nat.mul_le_mul_left _ (Nat.sub_le m 1))) hι) fun i => (Nat.le_succ m).trans (hJn i)
  -- the indices that are not used
  let κ := {i // i ∉ univ.image c}
  have hκ : m * Δ / 2 < Fintype.card κ := by
    have h1 : Fintype.card κ = Fintype.card ι - m := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, card_image_of_injective _ hc,
        card_univ, Fintype.card_coe, hAm]
    have h2 : (Δ + 2) * m = m * Δ + 2 * m := by ring
    rw [h2] at hι
    omega
  have hcol : IsCollapsible (m * Δ / 2) {σ | σ ∪ A ∈ boundedIndepComplex G (m + 1)} :=
    (isCollapsible_setOf_union_mem_iff (isLowerSet_boundedIndepComplex G (m + 1)) A).2
      (hG.isCollapsible_link_boundedIndepComplex hdeg hA (by rw [hAm]))
  obtain ⟨R, ⟨e, he, heR⟩, hR⟩ := IsCollapsible.exists_isRainbow_notMem
    (X := {σ | σ ∪ A ∈ boundedIndepComplex G (m + 1)})
    (fun _ _ hba ha => isLowerSet_boundedIndepComplex G (m + 1) (union_subset_union_left hba) ha)
    hcol hκ (fun i => J i) fun i => show J i ∪ A ∉ boundedIndepComplex G (m + 1) from
      notMem_boundedIndepComplex subset_union_left (hJ i) (hJn i)
  obtain ⟨I, hIs, hI, hIn⟩ := notMem_boundedIndepComplex_iff.1 hR
  refine ⟨I, ⟨fun x => if hx : (x : V) ∈ A then c ⟨x, hx⟩ else
    e ⟨x, (mem_union.1 (hIs x.2)).resolve_right hx⟩, fun x y hxy => ?_, fun x => ?_⟩, hI, hIn⟩
  · by_cases hx : (x : V) ∈ A <;> by_cases hy : (y : V) ∈ A
    · simp only [hx, hy, dite_true] at hxy
      have h1 := congrArg Subtype.val (hc hxy)
      exact Subtype.ext h1
    · simp only [hx, hy, dite_true, dite_false] at hxy
      exact absurd (mem_image.2 ⟨_, mem_univ _, hxy⟩) (e _).2
    · simp only [hx, hy, dite_true, dite_false] at hxy
      exact absurd (mem_image.2 ⟨_, mem_univ _, hxy.symm⟩) (e _).2
    · simp only [hx, hy, dite_false] at hxy
      have h1 := congrArg Subtype.val (he (Subtype.ext hxy))
      exact Subtype.ext h1
  · by_cases hx : (x : V) ∈ A
    · simp only [hx, dite_true]
      exact hcA ⟨x, hx⟩
    · simp only [hx, dite_false]
      exact heR ⟨x, _⟩

/-- **Rainbow independent sets in claw-free graphs** (Theorem 1.9 of arXiv:1912.12605): if `G` is
claw-free and all degrees are at most `Δ`, then `f_G(n) ≤ ⌊(Δ / 2 + 1) (n - 1)⌋ + 1`. -/
theorem IsClawFree.rainbowIndepNumber_le (hG : IsClawFree G) (hdeg : ∀ v, G.degree v ≤ Δ) (n : ℕ) :
    rainbowIndepNumber G n ≤ (((Δ + 2) * (n - 1) / 2 + 1 : ℕ) : ℕ∞) :=
  rainbowIndepNumber_le_iff.2 fun J hJ hJn =>
    hG.exists_isRainbow_isIndepSet hdeg n (by simp) J hJ fun i => (hJn i).ge

end Degree

end TopComb.BoundedIndependence
