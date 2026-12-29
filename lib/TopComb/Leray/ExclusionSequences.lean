module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Preorder.Finite
public import TopComb.Leray.CollapsibilityNumber

/-!
# Minimal exclusion sequences and collapsibility

Let `X` be a simplicial complex on a linearly ordered set of vertices, given by a list
`L = (τ₁, …, τₘ)` of faces such that every face is contained in one of them. For a face `σ` go
through the list until the first `τᵢ` that contains `σ`. For every earlier `τⱼ` that contains all
vertices chosen so far, choose the least vertex of `σ` outside `τⱼ`. The chosen vertices, each with
its set `τⱼ`, form the *minimal exclusion sequence* of `σ`. If all these sequences have length at
most `d`, then `X` is `d`-collapsible. For nerves of finite set systems this is due to J. Matoušek
and M. Tancer; the general form and the proof with deletions and links of vertices are due to
A. Lew.

* `TopComb.Leray.exclusionSequence L σ`: the list of the chosen vertices `x` with their sets `τ`;
* `TopComb.Leray.isCollapsible_of_exclusionSequence_length_le`: **the theorem on minimal exclusion
  sequences**;
* `TopComb.Leray.IsExclusionSequence X v τ`: vertices `v₀, …, v_{k-1}` and maximal faces
  `τ₀, …, τₖ` of `X` with `vᵢ ∉ τᵢ` and `vᵢ ∈ τⱼ` for `i < j`;
* `TopComb.Leray.isCollapsible_of_isExclusionSequence_le`: if `k ≤ d` for all of them, then `X` is
  `d`-collapsible.

In the literature the sequence has an entry for every `j < i`: if a vertex chosen before is not in
`τⱼ`, the first such vertex is repeated. The set of the vertices of that sequence, which is used in
the theorem, is the set of the vertices of `exclusionSequence L σ`.

## References

* A. Lew, *Collapsibility of simplicial complexes of hypergraphs*, arXiv:1810.11802, Section 2.
* J. Matoušek, M. Tancer, *Dimension gaps between representability and collapsibility*, Discrete
  Comput. Geom. 42 (2009), 631–639.
-/

@[expose] public section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

section LinearOrder

variable [LinearOrder α]

/-- The part of the minimal exclusion sequence of `σ` that belongs to the list `L`, when the
vertices in `M` have been chosen before. -/
def exclusionSequenceFrom (M : Finset α) : List (Finset α) → Finset α → List (α × Finset α)
  | [], _ => []
  | τ :: L, σ =>
    if h : σ ⊆ τ then []
    else if M ⊆ τ then
      ((σ \ τ).min' (sdiff_nonempty.2 h), τ) ::
        exclusionSequenceFrom (insert ((σ \ τ).min' (sdiff_nonempty.2 h)) M) L σ
    else exclusionSequenceFrom M L σ

/-- The **minimal exclusion sequence** of the set `σ` with respect to the list `L` of sets: go
through `L` until the first member that contains `σ`; for every earlier member `τ` that contains
all vertices chosen before, choose the least vertex of `σ` outside `τ`. The sequence consists of the
pairs of the chosen vertices and the sets `τ`. -/
def exclusionSequence (L : List (Finset α)) (σ : Finset α) : List (α × Finset α) :=
  exclusionSequenceFrom ∅ L σ

theorem exclusionSequenceFrom_cons_of_subset (M : Finset α) {τ σ : Finset α} (h : σ ⊆ τ)
    (L : List (Finset α)) : exclusionSequenceFrom M (τ :: L) σ = [] := by
  rw [exclusionSequenceFrom, dite_eq_left h]

theorem exclusionSequenceFrom_cons_of_old {M τ σ : Finset α} (h : ¬ σ ⊆ τ) (hM : ¬ M ⊆ τ)
    (L : List (Finset α)) :
    exclusionSequenceFrom M (τ :: L) σ = exclusionSequenceFrom M L σ := by
  rw [exclusionSequenceFrom, dite_eq_right h, ite_eq_right hM]

theorem exclusionSequenceFrom_cons_of_new {M τ σ : Finset α} (h : ¬ σ ⊆ τ) (hM : M ⊆ τ)
    (L : List (Finset α)) :
    exclusionSequenceFrom M (τ :: L) σ = ((σ \ τ).min' (sdiff_nonempty.2 h), τ) ::
      exclusionSequenceFrom (insert ((σ \ τ).min' (sdiff_nonempty.2 h)) M) L σ := by
  rw [exclusionSequenceFrom, dite_eq_right h, ite_eq_left hM]

/-! ### Properties of the sequence -/

/-- The entries of the minimal exclusion sequence: `x` is the least vertex of `σ` outside `τ`, and
`τ` is a member of the list that contains the vertices chosen before. -/
theorem of_mem_exclusionSequenceFrom {M σ : Finset α} {L : List (Finset α)} {p : α × Finset α}
    (hp : p ∈ exclusionSequenceFrom M L σ) :
    p.2 ∈ L ∧ M ⊆ p.2 ∧ p.1 ∈ σ ∧ p.1 ∉ p.2 ∧ ∀ y ∈ σ, y ∉ p.2 → p.1 ≤ y := by
  induction L generalizing M with
  | nil => simp [exclusionSequenceFrom] at hp
  | cons τ L ih =>
    by_cases h : σ ⊆ τ
    · simp [exclusionSequenceFrom_cons_of_subset M h] at hp
    by_cases hM : M ⊆ τ
    · rw [exclusionSequenceFrom_cons_of_new h hM, List.mem_cons] at hp
      rcases hp with rfl | hp
      · have := min'_mem _ (sdiff_nonempty.2 h)
        exact ⟨List.mem_cons_self, hM, (mem_sdiff.1 this).1, (mem_sdiff.1 this).2,
          fun y hy hy' => min'_le _ _ (mem_sdiff.2 ⟨hy, hy'⟩)⟩
      · obtain ⟨h1, h2, h3⟩ := ih hp
        exact ⟨List.mem_cons_of_mem _ h1, (subset_insert _ _).trans h2, h3⟩
    · rw [exclusionSequenceFrom_cons_of_old h hM] at hp
      obtain ⟨h1, h2⟩ := ih hp
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- A chosen vertex lies in the sets of all later entries. -/
theorem pairwise_exclusionSequenceFrom (M : Finset α) (L : List (Finset α)) (σ : Finset α) :
    (exclusionSequenceFrom M L σ).Pairwise fun p q => p.1 ∈ q.2 := by
  induction L generalizing M with
  | nil => simp [exclusionSequenceFrom]
  | cons τ L ih =>
    by_cases h : σ ⊆ τ
    · simp [exclusionSequenceFrom_cons_of_subset M h]
    by_cases hM : M ⊆ τ
    · rw [exclusionSequenceFrom_cons_of_new h hM, List.pairwise_cons]
      exact ⟨fun q hq => (of_mem_exclusionSequenceFrom hq).2.1 (mem_insert_self _ _), ih _⟩
    · rw [exclusionSequenceFrom_cons_of_old h hM]
      exact ih M

/-- The sets of the minimal exclusion sequence occur in the order of the list, before the first
member that contains `σ`. -/
theorem sublist_exclusionSequenceFrom (M : Finset α) (L : List (Finset α)) (σ : Finset α) :
    ((exclusionSequenceFrom M L σ).map Prod.snd).Sublist (L.takeWhile fun τ => ¬ σ ⊆ τ) := by
  induction L generalizing M with
  | nil => simp [exclusionSequenceFrom]
  | cons τ L ih =>
    by_cases h : σ ⊆ τ
    · simp [exclusionSequenceFrom_cons_of_subset M h]
    rw [List.takeWhile_cons_of_pos (by simpa using h)]
    by_cases hM : M ⊆ τ
    · rw [exclusionSequenceFrom_cons_of_new h hM, List.map_cons]
      exact (ih _).cons_cons _
    · rw [exclusionSequenceFrom_cons_of_old h hM]
      exact (ih M).cons _

/-- Every member of the list before the first one that contains `σ` misses a chosen vertex. -/
theorem exists_notMem_of_mem_takeWhile {M σ : Finset α} {L : List (Finset α)} {τ : Finset α}
    (hτ : τ ∈ L.takeWhile fun τ => ¬ σ ⊆ τ) :
    (∃ x ∈ M, x ∉ τ) ∨ ∃ p ∈ exclusionSequenceFrom M L σ, p.1 ∉ τ := by
  induction L generalizing M with
  | nil => simp at hτ
  | cons ρ L ih =>
    by_cases h : σ ⊆ ρ
    · simp [h] at hτ
    rw [List.takeWhile_cons_of_pos (by simpa using h), List.mem_cons] at hτ
    by_cases hM : M ⊆ ρ
    · rw [exclusionSequenceFrom_cons_of_new h hM]
      have hmin := min'_mem _ (sdiff_nonempty.2 h)
      rcases hτ with rfl | hτ
      · exact .inr ⟨_, List.mem_cons_self, (mem_sdiff.1 hmin).2⟩
      · rcases ih (M := insert ((σ \ ρ).min' (sdiff_nonempty.2 h)) M) hτ with
          ⟨x, hx, hxτ⟩ | ⟨p, hp, hpτ⟩
        · rcases mem_insert.1 hx with rfl | hx
          · exact .inr ⟨_, List.mem_cons_self, hxτ⟩
          · exact .inl ⟨x, hx, hxτ⟩
        · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hpτ⟩
    · rw [exclusionSequenceFrom_cons_of_old h hM]
      rcases hτ with rfl | hτ
      · exact .inl (not_subset.1 hM)
      · exact ih hτ

/-- The chosen vertices are different. -/
theorem nodup_exclusionSequenceFrom (M : Finset α) (L : List (Finset α)) (σ : Finset α) :
    ((exclusionSequenceFrom M L σ).map Prod.fst).Nodup := by
  refine List.pairwise_map.2 ((pairwise_exclusionSequenceFrom M L σ).imp_of_mem ?_)
  intro p q _ hq hpq h
  exact (of_mem_exclusionSequenceFrom hq).2.2.2.1 (h ▸ hpq)

/-! ### Deletions and links -/

/-- Deleting a vertex outside `σ` from all sets does not change the length of the sequence. -/
theorem length_exclusionSequenceFrom_map_erase {v : α} {M σ : Finset α} (hM : v ∉ M) (hσ : v ∉ σ)
    (L : List (Finset α)) :
    (exclusionSequenceFrom M (L.map fun τ => τ.erase v) σ).length =
      (exclusionSequenceFrom M L σ).length := by
  induction L generalizing M with
  | nil => rfl
  | cons τ L ih =>
    have h1 : ∀ s : Finset α, v ∉ s → (s ⊆ τ.erase v ↔ s ⊆ τ) := fun s hs =>
      subset_erase.trans (and_iff_left hs)
    have h2 : σ \ τ.erase v = σ \ τ := by
      ext x
      simp only [mem_sdiff, mem_erase, not_and]
      exact and_congr_right fun hx => ⟨fun h => h fun h' => hσ (h' ▸ hx), fun h _ => h⟩
    rw [List.map_cons]
    by_cases h : σ ⊆ τ
    · rw [exclusionSequenceFrom_cons_of_subset M h,
        exclusionSequenceFrom_cons_of_subset M ((h1 σ hσ).2 h)]
    by_cases hMτ : M ⊆ τ
    · rw [exclusionSequenceFrom_cons_of_new h hMτ,
        exclusionSequenceFrom_cons_of_new (mt (h1 σ hσ).1 h) ((h1 M hM).2 hMτ),
        List.length_cons, List.length_cons]
      simp only [h2]
      rw [ih]
      rw [mem_insert, not_or]
      exact ⟨fun h' => hσ (h' ▸ (mem_sdiff.1 (min'_mem _ (sdiff_nonempty.2 h))).1), hM⟩
    · rw [exclusionSequenceFrom_cons_of_old h hMτ,
        exclusionSequenceFrom_cons_of_old (mt (h1 σ hσ).1 h) (mt (h1 M hM).1 hMτ), ih hM]

/-- Once the vertex `v` has been chosen, the sequence of `insert v σ` has the same length as the
sequence of `σ` in the link of `v`. -/
theorem length_exclusionSequenceFrom_insert {v : α} {M σ : Finset α} (hM : v ∉ M) (hσ : v ∉ σ)
    (L : List (Finset α)) :
    (exclusionSequenceFrom (insert v M) L (insert v σ)).length =
      (exclusionSequenceFrom M ((L.filter (v ∈ ·)).map fun τ => τ.erase v) σ).length := by
  induction L generalizing M with
  | nil => rfl
  | cons τ L ih =>
    by_cases hv : v ∈ τ
    · have h1 : ∀ s : Finset α, v ∉ s → (s ⊆ τ.erase v ↔ insert v s ⊆ τ) := fun s hs =>
        (subset_erase.trans (and_iff_left hs)).trans
          ((insert_subset_iff.trans (and_iff_right hv)).symm)
      have h2 : σ \ τ.erase v = insert v σ \ τ := by
        rw [insert_sdiff_of_mem _ hv]
        ext x
        simp only [mem_sdiff, mem_erase, not_and]
        exact and_congr_right fun hx => ⟨fun h => h fun h' => hσ (h' ▸ hx), fun h _ => h⟩
      rw [List.filter_cons_of_pos (by simpa using hv), List.map_cons]
      by_cases h : insert v σ ⊆ τ
      · rw [exclusionSequenceFrom_cons_of_subset _ h,
          exclusionSequenceFrom_cons_of_subset M ((h1 σ hσ).2 h)]
      by_cases hMτ : insert v M ⊆ τ
      · rw [exclusionSequenceFrom_cons_of_new h hMτ,
          exclusionSequenceFrom_cons_of_new (mt (h1 σ hσ).1 h) ((h1 M hM).2 hMτ),
          List.length_cons, List.length_cons]
        simp only [h2]
        rw [Finset.insert_comm, ih]
        rw [mem_insert, not_or]
        refine ⟨fun h' => ?_, hM⟩
        exact (mem_sdiff.1 (min'_mem _ (sdiff_nonempty.2 h))).2 (h' ▸ hv)
      · rw [exclusionSequenceFrom_cons_of_old h hMτ,
          exclusionSequenceFrom_cons_of_old (mt (h1 σ hσ).1 h) (mt (h1 M hM).1 hMτ), ih hM]
    · rw [List.filter_cons_of_neg (by simpa using hv),
        exclusionSequenceFrom_cons_of_old (fun h => hv (h (mem_insert_self _ _)))
          (fun h => hv (h (mem_insert_self _ _))), ih hM]

/-! ### The theorem on minimal exclusion sequences -/

/-- **The theorem on minimal exclusion sequences** (J. Matoušek, M. Tancer for nerves; A. Lew,
*Collapsibility of simplicial complexes of hypergraphs*, arXiv:1810.11802, Theorem 2.1). Let `X` be
the complex of all subsets of the members of a finite list `L` of sets. If the minimal exclusion
sequence of every face has at most `d` vertices, then `X` is `d`-collapsible. The list and the
linear order of the vertices are arbitrary. -/
theorem isCollapsible_of_exclusionSequence_length_le {d : ℕ} (L : List (Finset α))
    (h : ∀ σ, (∃ τ ∈ L, σ ⊆ τ) → (exclusionSequence L σ).length ≤ d) :
    IsCollapsible d {σ | ∃ τ ∈ L, σ ⊆ τ} := by
  classical
  induction hn : #(L.toFinset.biUnion id) using Nat.strong_induction_on generalizing L d with
  | _ n ih =>
  have hX : IsLowerSet {σ : Finset α | ∃ τ ∈ L, σ ⊆ τ} :=
    fun _ _ hba ⟨τ, h1, h2⟩ => ⟨τ, h1, hba.trans h2⟩
  cases L with
  | nil => simpa using isCollapsible_empty (α := α) d
  | cons τ₁ L =>
  set U := (τ₁ :: L).toFinset.biUnion id with hU
  have hsub : ∀ τ ∈ τ₁ :: L, τ ⊆ U := fun τ hτ =>
    subset_biUnion_of_mem id (List.mem_toFinset.2 hτ)
  by_cases hU1 : U ⊆ τ₁
  · convert isCollapsible_simplex d τ₁ using 1
    ext σ
    exact ⟨fun ⟨τ, h1, h2⟩ => h2.trans ((hsub τ h1).trans hU1),
      fun h => ⟨τ₁, List.mem_cons_self, h⟩⟩
  -- the least vertex outside the first set
  set v := (U \ τ₁).min' (sdiff_nonempty.2 hU1) with hv
  obtain ⟨hvU, hvτ₁⟩ := mem_sdiff.1 (min'_mem _ (sdiff_nonempty.2 hU1))
  rw [← hv] at hvU hvτ₁
  have hlt : ∀ L' : List (Finset α), (∀ τ ∈ L', ∃ ρ ∈ τ₁ :: L, τ = ρ.erase v) →
      #(L'.toFinset.biUnion id) < n := by
    intro L' hL'
    rw [← hn]
    refine card_lt_card ⟨biUnion_subset.2 fun τ hτ => ?_, fun hcon => ?_⟩
    · obtain ⟨ρ, hρ, rfl⟩ := hL' τ (List.mem_toFinset.1 hτ)
      exact (erase_subset _ _).trans (hsub ρ hρ)
    · obtain ⟨τ, hτ, hvτ⟩ := mem_biUnion.1 (hcon hvU)
      obtain ⟨ρ, hρ, rfl⟩ := hL' τ (List.mem_toFinset.1 hτ)
      exact notMem_erase v ρ hvτ
  -- the sequence of a face that contains `v` starts with `v`
  have hfirst : ∀ σ, v ∉ σ → insert v σ ⊆ U →
      (exclusionSequence (τ₁ :: L) (insert v σ)).length = (exclusionSequence
        (((τ₁ :: L).filter (v ∈ ·)).map fun τ => τ.erase v) σ).length + 1 := by
    intro σ hσ hσU
    have h1 : ¬ insert v σ ⊆ τ₁ := fun h => hvτ₁ (h (mem_insert_self _ _))
    have h2 : (insert v σ \ τ₁).min' (sdiff_nonempty.2 h1) = v := by
      refine le_antisymm (min'_le _ _ (mem_sdiff.2 ⟨mem_insert_self _ _, hvτ₁⟩)) ?_
      exact min'_le _ _ (sdiff_subset_sdiff hσU Subset.rfl (min'_mem _ _))
    rw [exclusionSequence, exclusionSequence, exclusionSequenceFrom_cons_of_new h1 (empty_subset _),
      List.length_cons, h2, length_exclusionSequenceFrom_insert (notMem_empty v) hσ,
      List.filter_cons_of_neg (by simpa using hvτ₁)]
  have hface : ∀ σ, v ∉ σ → (∃ τ ∈ ((τ₁ :: L).filter (v ∈ ·)).map fun τ => τ.erase v, σ ⊆ τ) →
      ∃ τ ∈ τ₁ :: L, insert v σ ⊆ τ := by
    rintro σ hσ ⟨τ, hτ, hστ⟩
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hτ
    obtain ⟨hρ, hvρ⟩ := List.mem_filter.1 hρ
    exact ⟨ρ, hρ, insert_subset (by simpa using hvρ) (hστ.trans (erase_subset _ _))⟩
  have hcard : ∀ σ, v ∉ σ → (∃ τ ∈ ((τ₁ :: L).filter (v ∈ ·)).map fun τ => τ.erase v, σ ⊆ τ) →
      (exclusionSequence (((τ₁ :: L).filter (v ∈ ·)).map fun τ => τ.erase v) σ).length + 1 ≤ d := by
    intro σ hσ hσ'
    obtain ⟨τ, hτ, hστ⟩ := hface σ hσ hσ'
    rw [← hfirst σ hσ (hστ.trans (hsub τ hτ))]
    exact h _ ⟨τ, hτ, hστ⟩
  have hd : 1 ≤ d := by
    obtain ⟨τ, hτ, hvτ⟩ := mem_biUnion.1 hvU
    refine le_trans (Nat.le_add_left 1 _) (hcard ∅ (notMem_empty v) ⟨τ.erase v, ?_, empty_subset _⟩)
    exact List.mem_map.2 ⟨τ, List.mem_filter.2 ⟨List.mem_toFinset.1 hτ, by simpa using hvτ⟩, rfl⟩
  refine IsCollapsible.of_vertexDeletion_of_link hX (v := v) (k := d - 1) (by omega) ?_ ?_
  · -- the deletion of `v`
    have h1 : vertexDeletion {σ : Finset α | ∃ τ ∈ τ₁ :: L, σ ⊆ τ} v =
        {σ | ∃ τ ∈ (τ₁ :: L).map fun τ => τ.erase v, σ ⊆ τ} := by
      ext σ
      simp only [mem_vertexDeletion, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and,
        subset_erase]
      exact ⟨fun ⟨⟨τ, h1, h2⟩, h3⟩ => ⟨τ, h1, h2, h3⟩, fun ⟨τ, h1, h2, h3⟩ => ⟨⟨τ, h1, h2⟩, h3⟩⟩
    rw [h1]
    refine ih _ (hlt _ fun τ hτ => ?_) _ (fun σ hσ => ?_) rfl
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hτ
      exact ⟨ρ, hρ, rfl⟩
    · obtain ⟨τ, hτ, hστ⟩ := hσ
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hτ
      have hvσ : v ∉ σ := fun h => notMem_erase v ρ (hστ h)
      rw [exclusionSequence, length_exclusionSequenceFrom_map_erase (notMem_empty v) hvσ]
      exact h σ ⟨ρ, hρ, hστ.trans (erase_subset _ _)⟩
  · -- the link of `v`
    have h1 : link {σ : Finset α | ∃ τ ∈ τ₁ :: L, σ ⊆ τ} {v} =
        {σ | ∃ τ ∈ ((τ₁ :: L).filter (v ∈ ·)).map fun τ => τ.erase v, σ ⊆ τ} := by
      ext σ
      rw [mem_link, disjoint_singleton_right, union_comm, ← insert_eq]
      refine ⟨fun ⟨h1, τ, h2, h3⟩ => ?_, fun hσ => ?_⟩
      · refine ⟨τ.erase v, List.mem_map.2 ⟨τ, List.mem_filter.2 ⟨h2, ?_⟩, rfl⟩,
          subset_erase.2 ⟨(subset_insert _ _).trans h3, h1⟩⟩
        simpa using h3 (mem_insert_self _ _)
      · have hvσ : v ∉ σ := by
          obtain ⟨τ, hτ, hστ⟩ := hσ
          obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hτ
          exact fun h => notMem_erase v ρ (hστ h)
        exact ⟨hvσ, hface σ hvσ hσ⟩
    rw [h1]
    refine ih _ (hlt _ fun τ hτ => ?_) _ (fun σ hσ => ?_) rfl
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hτ
      exact ⟨ρ, (List.mem_filter.1 hρ).1, rfl⟩
    · have hvσ : v ∉ σ := by
        obtain ⟨τ, hτ, hστ⟩ := hσ
        obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hτ
        exact fun h => notMem_erase v ρ (hστ h)
      have := hcard σ hvσ hσ
      omega

end LinearOrder

/-! ### Exclusion sequences of maximal faces -/

/-- Vertices `v₀, …, v_{k-1}` and maximal faces `τ₀, …, τₖ` of the complex `X` such that `vᵢ ∉ τᵢ`
for `i < k` and `vᵢ ∈ τⱼ` for `i < j ≤ k`. The sets `{v₀, …, v_{k-1}}` form the collection `S(X)`
of Theorem 1.4 of arXiv:1810.11802. -/
structure IsExclusionSequence (X : Set (Finset α)) {k : ℕ} (v : Fin k → α)
    (τ : Fin (k + 1) → Finset α) : Prop where
  /-- The sets are maximal faces. -/
  maximal : ∀ i, Maximal (· ∈ X) (τ i)
  /-- The vertex `vᵢ` is not in `τᵢ`. -/
  notMem : ∀ i, v i ∉ τ i.castSucc
  /-- The vertex `vᵢ` is in all later sets. -/
  mem : ∀ i j, i.castSucc < j → v i ∈ τ j

/-- The vertices of an exclusion sequence are different, so `k` is the size of
`{v₀, …, v_{k-1}}`. -/
theorem IsExclusionSequence.injective {X : Set (Finset α)} {k : ℕ} {v : Fin k → α}
    {τ : Fin (k + 1) → Finset α} (h : IsExclusionSequence X v τ) : Function.Injective v := by
  have key : ∀ i j, i < j → v i ≠ v j := fun i j hij heq =>
    h.notMem j (heq ▸ h.mem i j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij))
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (key i j hlt)
  · rfl
  · exact absurd hij.symm (key j i hgt)

/-- **Collapsibility from exclusion sequences of maximal faces** (Theorem 1.4 of A. Lew,
*Collapsibility of simplicial complexes of hypergraphs*, arXiv:1810.11802). Let `X` be a finite
simplicial complex. If every set `{v₀, …, v_{k-1}}`, for which there are maximal faces `τ₀, …, τₖ`
with `vᵢ ∉ τᵢ` and `vᵢ ∈ τⱼ` for `i < j`, has at most `d` elements, then `X` is `d`-collapsible. -/
theorem isCollapsible_of_isExclusionSequence_le {d : ℕ} {X : Set (Finset α)} (hfin : X.Finite)
    (hX : IsLowerSet X) (h : ∀ (k : ℕ) (v : Fin k → α) (τ : Fin (k + 1) → Finset α),
      IsExclusionSequence X v τ → k ≤ d) : IsCollapsible d X := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let L : List (Finset α) := (hfin.toFinset.filter fun τ => Maximal (· ∈ X) τ).toList
  have hL : ∀ τ, τ ∈ L ↔ Maximal (· ∈ X) τ := fun τ => by
    simp only [L, mem_toList, mem_filter, Set.Finite.mem_toFinset]
    exact and_iff_right_of_imp fun h => h.prop
  have hXL : X = {σ | ∃ τ ∈ L, σ ⊆ τ} := by
    ext σ
    refine ⟨fun hσ => ?_, fun ⟨τ, hτ, hστ⟩ => hX hστ ((hL τ).1 hτ).prop⟩
    obtain ⟨τ, hστ, hτ⟩ := hfin.exists_le_maximal hσ
    exact ⟨τ, (hL τ).2 hτ, hστ⟩
  rw [hXL]
  refine isCollapsible_of_exclusionSequence_length_le L fun σ ⟨τ, hτ, hστ⟩ => ?_
  set E := exclusionSequence L σ with hE
  refine h E.length (fun i => (E.get i).1)
    (Fin.snoc (α := fun _ => Finset α) (fun i => (E.get i).2) τ) ⟨fun i => ?_, fun i => ?_, ?_⟩
  · cases i using Fin.lastCases with
    | last => simpa using (hL τ).1 hτ
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact (hL _).1 (of_mem_exclusionSequenceFrom (List.get_mem E i)).1
  · rw [Fin.snoc_castSucc]
    exact (of_mem_exclusionSequenceFrom (List.get_mem E i)).2.2.2.1
  · intro i j hij
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact hστ (of_mem_exclusionSequenceFrom (List.get_mem E i)).2.2.1
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact List.pairwise_iff_get.1 (pairwise_exclusionSequenceFrom ∅ L σ) i j
        (Fin.castSucc_lt_castSucc_iff.1 hij)

end TopComb.Leray
