module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Order.Prod.Lex.Basic
public import TopComb.Combinatorics.IndependentDomination
public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.ExclusionSequences

/-!
# Non-cover complexes of graphs

Let `G` be a finite graph. The sets of vertices that are not vertex covers of `G` form the
*non-cover complex* of `G`. It is the combinatorial Alexander dual of the independence complex. If
`G` has no isolated vertices, then it is `(|V(G)| - iγ(G) - 1)`-collapsible, where `iγ(G)` is the
independent domination number. This is a theorem of I. Choi, J. Kim and B. Park, which answers a
question of R. Aharoni.

* `TopComb.Leray.nonCoverComplex`: the non-cover complex;
* `TopComb.Leray.isCollapsible_nonCoverComplex`: the theorem for graphs without isolated vertices;
* `TopComb.Leray.isCollapsible_nonCoverComplex_weak`: the corresponding theorem for every graph,
  with the weak independent domination number `iγ_w(G)`;
* `TopComb.Leray.acyc_nonCoverComplex`: the reduced homology of the non-cover complex vanishes in
  the degrees `i ≥ |V(G)| - iγ(G) - 1`, for every graph;
* `TopComb.Leray.acyc_indepSets`: `H̃ⱼ` of the independence complex vanishes for `j ≤ iγ(G) - 2`,
  for every graph.

The proof applies the theorem on minimal exclusion sequences to the complements of the edges, the
facets of the non-cover complex. Let `I` be a maximal independent set with `γ_w(G; I) = iγ_w(G)`.
The vertices outside `I` precede the vertices of `I`, and the edges outside `I` precede the edges
that meet `I`. Let `S` be the set of the vertices outside `I` that are not in the face `σ`. The
vertices of the exclusion sequence of `σ` lie outside `I` or are neighbours of `S`. The number of
the neighbours of `S` in `I` is at most `|S| + |I| - iγ_w(G)`, since `S` and the other vertices of
`I` together weakly dominate `I`.

## References

* I. Choi, J. Kim, B. Park, *Collapsibility of non-cover complexes of graphs*, arXiv:1904.10320.
* R. Aharoni, P. Haxell, *Hall's theorem for hypergraphs*, J. Graph Theory 35 (2000), 83–88.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Domination TopComb.SetChain

namespace TopComb.Leray

variable {V : Type*}

/-- The **non-cover complex** of the graph `G`: the finite sets of vertices that are not vertex
covers of `G`. -/
def nonCoverComplex (G : SimpleGraph V) : Set (Finset V) := {W | ¬ G.IsVertexCover W}

theorem mem_nonCoverComplex_iff {G : SimpleGraph V} {W : Finset V} :
    W ∈ nonCoverComplex G ↔ ∃ a b, G.Adj a b ∧ a ∉ W ∧ b ∉ W := by
  simp [nonCoverComplex, SimpleGraph.IsVertexCover]

theorem isLowerSet_nonCoverComplex (G : SimpleGraph V) : IsLowerSet (nonCoverComplex G) :=
  fun _ _ hba ha h => ha (h.subset (coe_subset.2 hba))

/-- The non-cover complex of a graph without edges is the void complex. -/
theorem nonCoverComplex_bot : nonCoverComplex (⊥ : SimpleGraph V) = ∅ := by
  simp [nonCoverComplex]

variable [Fintype V]

/-- The non-cover complex is the combinatorial Alexander dual of the independence complex. -/
theorem dualOn_indepSets [DecidableEq V] (G : SimpleGraph V) :
    dualOn univ {s : Finset V | G.IsIndepSet s} = nonCoverComplex G := by
  ext W
  simp [mem_dualOn, nonCoverComplex, ← compl_eq_univ_sdiff]

/-- The non-cover complex is the Alexander dual of the independence complex as defined in
`TopComb.Bier`. -/
theorem alexanderDual_indepSets [DecidableEq V] (G : SimpleGraph V) :
    Bier.alexanderDual {s : Finset V | G.IsIndepSet s} = nonCoverComplex G := by
  rw [← dualOn_univ, dualOn_indepSets]

/-! ### The exclusion sequences -/

/-- There is a linear order for which the elements outside a given set precede its elements. -/
theorem exists_linearOrder_notMem_lt_mem {α : Type*} (I : Finset α) :
    ∃ _ : LinearOrder α, ∀ a ∉ I, ∀ b ∈ I, a < b := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  refine ⟨LinearOrder.lift' (fun v => toLex (decide (v ∈ I), v))
    fun a b hab => congrArg Prod.snd (toLex.injective hab), fun a ha b hb => ?_⟩
  change toLex (decide (a ∈ I), a) < toLex (decide (b ∈ I), b)
  exact Prod.Lex.toLex_lt_toLex.2 (.inl (by simp [ha, hb]))

/-- The bound for a maximal independent set `I`, all of whose weakly dominating sets have at least
`t` elements. -/
theorem isCollapsible_nonCoverComplex_of_maximal {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet I) (hmax : ∀ a ∉ I, ∃ b ∈ I, G.Adj a b) {t : ℕ}
    (ht : ∀ D, WeaklyDominates G D I → t ≤ #D) :
    IsCollapsible (Fintype.card V - t - 1) (nonCoverComplex G) := by
  obtain ⟨_, hlt⟩ := exists_linearOrder_notMem_lt_mem I
  classical
  -- the complements of the edges outside `I`, and of the other edges
  let F : (V × V → Prop) → List (Finset V) := fun P =>
    ((univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∉ I ∧ P p).image fun p =>
      ({p.1, p.2} : Finset V)ᶜ).toList
  have hF : ∀ P τ, τ ∈ F P ↔ ∃ a b, G.Adj a b ∧ a ∉ I ∧ P (a, b) ∧ {a, b}ᶜ = τ := fun P τ => by
    simp [F, and_assoc]
  have hsub : ∀ (σ : Finset V) a b, σ ⊆ ({a, b} : Finset V)ᶜ ↔ a ∉ σ ∧ b ∉ σ := fun σ a b => by
    rw [subset_compl_comm, insert_subset_iff, singleton_subset_iff, mem_compl, mem_compl]
  set L := F (fun p => p.2 ∉ I) ++ F fun p => p.2 ∈ I with hL
  have hNC : nonCoverComplex G = {σ | ∃ τ ∈ L, σ ⊆ τ} := by
    ext σ
    rw [mem_nonCoverComplex_iff]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      by_cases haI : a ∈ I
      · exact ⟨{b, a}ᶜ, List.mem_append_right _ ((hF _ _).2 ⟨b, a, hab.symm,
          fun h => hI haI h hab.ne hab, haI, rfl⟩), (hsub σ b a).2 ⟨hb, ha⟩⟩
      · refine ⟨{a, b}ᶜ, List.mem_append.2 ?_, (hsub σ a b).2 ⟨ha, hb⟩⟩
        by_cases hbI : b ∈ I
        · exact .inr ((hF _ _).2 ⟨a, b, hab, haI, hbI, rfl⟩)
        · exact .inl ((hF _ _).2 ⟨a, b, hab, haI, hbI, rfl⟩)
    · rintro ⟨τ, hτ, hστ⟩
      rcases List.mem_append.1 hτ with h | h <;>
      · obtain ⟨a, b, hab, -, -, rfl⟩ := (hF _ _).1 h
        exact ⟨a, b, hab, (hsub σ a b).1 hστ⟩
  rw [hNC]
  refine isCollapsible_of_exclusionSequence_length_le L fun σ hσ => ?_
  -- `T` and `S` are the vertices outside `I` in `σ` and not in `σ`; `N` are the neighbours of `S`
  set M := ((exclusionSequence L σ).map Prod.fst).toFinset with hM
  have hMcard : (exclusionSequence L σ).length = #M := by
    rw [hM, exclusionSequence, List.toFinset_card_of_nodup (nodup_exclusionSequenceFrom ∅ L σ),
      List.length_map]
  let T := univ.filter fun v => v ∈ σ ∧ v ∉ I
  let S := univ.filter fun v => v ∉ σ ∧ v ∉ I
  let N := I.filter fun v => ∃ a ∈ S, G.Adj a v
  have hcard : #T + #S + #I = Fintype.card V := by
    rw [← card_univ, ← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1
      ext v
      simp only [T, S, mem_union, mem_filter, mem_univ, true_and, iff_true]
      tauto
    · simp only [T, S, disjoint_left, mem_union, mem_filter, mem_univ, true_and]
      tauto
    · simp only [T, S, disjoint_left, mem_filter, mem_univ, true_and]
      tauto
  have hdom : t + #N ≤ #S + #I := by
    have h1 := (ht (S ∪ (I \ N)) fun v hv => ?_).trans (card_union_le _ _)
    · have h2 := card_sdiff_add_card_eq_card (show N ⊆ I from filter_subset _ _)
      omega
    · by_cases hvN : v ∈ N
      · obtain ⟨a, ha, hav⟩ := (mem_filter.1 hvN).2
        exact .inr ⟨a, mem_union_left _ ha, hav.symm⟩
      · exact .inl (mem_union_right _ (mem_sdiff.2 ⟨hv, hvN⟩))
  rw [hMcard]
  by_cases hS : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b
  · -- the sequence ends before the edges that meet `I`
    obtain ⟨a, ha, b, hb, hab⟩ := hS
    obtain ⟨⟨haσ, haI⟩, hbσ, hbI⟩ := And.intro (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have hMT : M ⊆ T := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      have h1 := (sublist_exclusionSequenceFrom ∅ L σ).subset (List.mem_map_of_mem (f := Prod.snd)
        hp)
      have h2 : p.2 ∈ F fun p => p.2 ∉ I := by
        rw [hL, List.takeWhile_append, ite_eq_right] at h1
        · exact (List.takeWhile_sublist _).subset h1
        · intro h3
          have h4 := (hF (fun p => p.2 ∉ I) _).2 ⟨a, b, hab, haI, hbI, rfl⟩
          rw [← (List.takeWhile_sublist _).eq_of_length h3] at h4
          exact absurd ((hsub σ a b).2 ⟨haσ, hbσ⟩)
            (by simpa only [decide_eq_true_eq] using List.mem_takeWhile_imp h4)
      obtain ⟨-, -, h3, h4, -⟩ := of_mem_exclusionSequenceFrom hp
      obtain ⟨c, d, -, hc, hd, h5⟩ := (hF _ _).1 h2
      rw [← h5, notMem_compl, mem_insert, mem_singleton] at h4
      exact mem_filter.2 ⟨mem_univ _, h3, by rcases h4 with h4 | h4 <;> rwa [h4]⟩
    obtain ⟨c, hc, hac⟩ := hmax a haI
    have h1 : 0 < #N := card_pos.2 ⟨c, mem_filter.2 ⟨hc, a, ha, hac⟩⟩
    have h2 := card_le_card hMT
    omega
  · -- an edge that is disjoint from `σ` meets `I` in an element of `N`
    obtain ⟨b, hbN, hbσ⟩ : ∃ b ∈ N, b ∉ σ := by
      obtain ⟨τ, hτ, hστ⟩ := hσ
      rcases List.mem_append.1 hτ with h | h <;> obtain ⟨a, b, hab, haI, hbI, rfl⟩ := (hF _ _).1 h
      · obtain ⟨ha, hb⟩ := (hsub σ a b).1 hστ
        exact absurd ⟨a, mem_filter.2 ⟨mem_univ a, ha, haI⟩, b,
          mem_filter.2 ⟨mem_univ b, hb, hbI⟩, hab⟩ hS
      · obtain ⟨ha, hb⟩ := (hsub σ a b).1 hστ
        exact ⟨b, mem_filter.2 ⟨hbI, a, mem_filter.2 ⟨mem_univ a, ha, haI⟩, hab⟩, hb⟩
    have hMT : M ⊆ T ∪ N.erase b := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      obtain ⟨h2, -, h3, h4, h5⟩ := of_mem_exclusionSequenceFrom hp
      by_cases hpI : p.1 ∈ I
      swap
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, hpI⟩)
      -- the least vertex of `σ` on the edge is in `I`, so the other vertex is not in `σ`
      refine mem_union_right _ (mem_erase.2 ⟨fun h => hbσ (h ▸ h3), mem_filter.2 ⟨hpI, ?_⟩⟩)
      rcases List.mem_append.1 h2 with h | h <;>
        obtain ⟨c, d, hcd, hc, hd, h6⟩ := (hF _ _).1 h <;>
        rw [← h6, notMem_compl, mem_insert, mem_singleton] at h4
      · rcases h4 with h4 | h4 <;> rw [h4] at hpI <;> contradiction
      · have h7 : p.1 = d := h4.resolve_left fun h => hc (h ▸ hpI)
        refine ⟨c, mem_filter.2 ⟨mem_univ c, fun hcσ => ?_, hc⟩, h7 ▸ hcd⟩
        exact absurd (h5 c hcσ (by simp [← h6])) (not_le.2 (hlt c hc _ hpI))
    have h1 := (card_le_card hMT).trans (card_union_le _ _)
    have h2 := card_erase_add_one hbN
    omega

/-! ### Collapsibility -/

/-- **Collapsibility of non-cover complexes** of arbitrary graphs (I. Choi, J. Kim, B. Park, the
first corollary in Section 3 of arXiv:1904.10320): the non-cover complex of a finite graph `G` is
`(|V(G)| - iγ_w(G) - 1)`-collapsible for the weak independent domination number `iγ_w(G)`. If `G`
has an edge, this number is not negative (`weakIndepDominationNumber_add_one_le`); otherwise the
complex is void. -/
theorem isCollapsible_nonCoverComplex_weak (G : SimpleGraph V) :
    IsCollapsible (Fintype.card V - (weakIndepDominationNumber G).toNat - 1)
      (nonCoverComplex G) := by
  obtain ⟨I, hI, hmax, hIw⟩ := exists_weakDominationNumber_eq G
  refine isCollapsible_nonCoverComplex_of_maximal hI hmax fun D hD => ?_
  rw [← hIw]
  exact ENat.toNat_le_of_le_natCast (weakDominationNumber_le hD)

/-- **Collapsibility of non-cover complexes** (I. Choi, J. Kim, B. Park, Theorem 1.3 of
arXiv:1904.10320): the non-cover complex of a finite graph `G` without isolated vertices is
`(|V(G)| - iγ(G) - 1)`-collapsible for the independent domination number `iγ(G)`. -/
theorem isCollapsible_nonCoverComplex {G : SimpleGraph V} (h : ∀ v, ∃ w, G.Adj v w) :
    IsCollapsible (Fintype.card V - (indepDominationNumber G).toNat - 1) (nonCoverComplex G) := by
  rw [← weakIndepDominationNumber_eq h]
  exact isCollapsible_nonCoverComplex_weak G

/-! ### Homology -/

section Homology

variable [LinearOrder V]

/-- The non-cover complex of a graph without isolated vertices is `(|V(G)| - iγ(G) - 1)`-Leray over
every commutative ring (H. Dao and J. Schweig, see Section 3 of arXiv:1904.10320). In particular,
the homology of the subcomplexes induced on sets of vertices vanishes in the degrees
`i ≥ |V(G)| - iγ(G) - 1`. -/
theorem isLeray_nonCoverComplex (R : Type*) [CommRing R] {G : SimpleGraph V}
    (h : ∀ v, ∃ w, G.Adj v w) :
    IsLeray R (Fintype.card V - (indepDominationNumber G).toNat - 1) (nonCoverComplex G) :=
  (isCollapsible_nonCoverComplex h).isLeray (isLowerSet_nonCoverComplex G)

/-- **Homology of non-cover complexes** (statement (1.1) of arXiv:1904.10320). Let `G` be a finite
graph and `|V(G)| ≤ n + iγ(G)`. Then every cycle of the non-cover complex on faces with `n` vertices
is a boundary, so that `H̃ᵢ` vanishes for `i = n - 1 ≥ |V(G)| - iγ(G) - 1`. If `G` has an isolated
vertex, then `iγ(G) = ∞` and the reduced homology vanishes in all degrees. -/
theorem acyc_nonCoverComplex (R : Type*) [CommRing R] (G : SimpleGraph V) {n : ℕ}
    (hn : (Fintype.card V : ℕ∞) ≤ n + indepDominationNumber G) : Acyc R (nonCoverComplex G) n := by
  by_cases hiso : ∃ v, ∀ w, ¬ G.Adj v w
  · obtain ⟨v, hv⟩ := hiso
    refine acyc_of_cone R (v := v) (fun W hW => ?_) n
    obtain ⟨a, b, hab, ha, hb⟩ := mem_nonCoverComplex_iff.1 hW
    refine mem_nonCoverComplex_iff.2 ⟨a, b, hab, ?_, ?_⟩ <;> rw [mem_insert, not_or]
    · exact ⟨fun h => hv b (h ▸ hab), ha⟩
    · exact ⟨fun h => hv a (h ▸ hab.symm), hb⟩
  push Not at hiso
  by_cases hG : G = ⊥
  · subst hG
    exact acyc_of_card_ne fun s hs => absurd hs (nonCoverComplex_bot ▸ Set.notMem_empty s)
  have h1 := weakIndepDominationNumber_add_one_le hG
  rw [weakIndepDominationNumber_eq hiso] at h1
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1
    (weakIndepDominationNumber_eq hiso ▸ weakIndepDominationNumber_ne_top G)
  have h2 := isLeray_nonCoverComplex R hiso
  rw [← hk] at h1 h2 hn
  rw [ENat.toNat_natCast] at h2
  norm_cast at h1 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h2.hZero (by omega)

/-- **Domination and homological connectivity of independence complexes** (R. Aharoni, P. Haxell,
M. Chudnovsky; Theorem 1.1 of arXiv:1904.10320, `η(𝓘(G)) ≥ iγ(G)`). Let `G` be a finite graph and
`n < iγ(G)`. Then every cycle of the independence complex on faces with `n` vertices is a boundary
over a given field, so that `H̃ⱼ` vanishes for `-1 ≤ j = n - 1 ≤ iγ(G) - 2`. -/
theorem acyc_indepSets (K : Type*) [Field K] (G : SimpleGraph V) {n : ℕ}
    (hn : (n : ℕ∞) < indepDominationNumber G) : Acyc K {s : Finset V | G.IsIndepSet s} n := by
  by_cases hnV : n < Fintype.card V
  · obtain ⟨m, hm⟩ : ∃ m, m + n + 1 = #(univ : Finset V) := by
      rw [card_univ]
      exact ⟨Fintype.card V - n - 1, by omega⟩
    refine (acyc_dualOn_iff K (fun s _ => subset_univ s) hm).1 ?_
    rw [dualOn_indepSets]
    refine acyc_nonCoverComplex K G ?_
    calc (Fintype.card V : ℕ∞) = m + (n + 1) := by
          rw [← card_univ, ← hm]
          push_cast
          ring
      _ ≤ m + indepDominationNumber G := by gcongr; exact Order.add_one_le_of_lt hn
  · -- all independent sets with `n` vertices contain all vertices
    by_cases hiso : ∃ v, ∀ w, ¬ G.Adj v w
    · obtain ⟨v, hv⟩ := hiso
      refine acyc_of_cone K (v := v) (fun s hs => ?_) n
      change G.IsIndepSet (insert v s : Finset V)
      rw [coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
      exact ⟨hs, fun b _ _ => ⟨hv b, fun h => hv b h.symm⟩⟩
    · push Not at hiso
      have := hn.trans_le (weakIndepDominationNumber_eq hiso ▸ weakIndepDominationNumber_le_card G)
      exact absurd (Nat.cast_lt.1 this) hnV

end Homology

end TopComb.Leray
