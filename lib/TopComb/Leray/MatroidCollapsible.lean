module

public import TopComb.Leray.FaceNumbers
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Matroids and `d`-collapsible complexes: a very colorful Helly theorem

Let `X` be a `d`-collapsible complex on a finite set `V` and let `M` be a matroid of rank `r` on `V`
with rank function `ρ`. Let `1 ≤ m ≤ k ≤ min (m + d, r)` and `|V| ≥ m + d`. Suppose that for all
disjoint sets `A` and `B` with `d` and `m` elements and `ρ(A ∪ B) ≥ k` there is some `v ∈ B` with
`A ∪ {v} ∈ X`. Then there is a face `τ` of `X` with `ρ(τ) ≥ r + 1 - m` and `ρ(V ∖ τ) ≤ k - 1`
(`TopComb.Leray.IsCollapsible.exists_mem_eRk_compl_le`). This is a theorem of M. Kim and A. Lew
(arXiv:2305.12360).

* `TopComb.Leray.IsCollapsible.exists_eRk_eq_and_eRk_compl_le`: the case `m = 1`, `k = d + 1`, due
  to G. Kalai and R. Meshulam. If all independent sets of `M` are faces of `X`, then some face `τ`
  of `X` spans `M`, and its complement has rank at most `d`.
* `TopComb.Leray.exists_insert_mem_of_card_filter_lt`: the hypothesis of the theorem holds if at
  most `m - 1` of the subsets with `d + 1` elements of every set `U` with `d + m` elements and
  `ρ(U) ≥ k` are not faces of `X`.
* `TopComb.Leray.exists_card_eq_and_min_le_eRk`: sets of given size and largest possible rank.

## Proof

Put `t = d + m - k`. Take a sequence of collapses that remove the faces between a face `σ` with
exactly `d` elements and the facet `τ` that contains it, or a facet with fewer than `d` elements.
Consider the last complex `X'` of the sequence that contains all faces `η` of `X` with
`|η| ≥ d + 1` and `|η| ≤ ρ(η) + t`. The next collapse has a pair `σ ⊆ τ` with `|σ| = d` and
`d ≤ ρ(σ) + t`. Let `η` be a maximal set with `|σ ∪ η| ≤ ρ(σ ∪ η) + t` and `σ ∪ {u} ∉ X'` for all
`u ∈ η`. By hypothesis `|η| ≤ m - 1`. If `v ∉ τ` does not lie in `η`, then `σ ∪ {v} ∉ X'`, so by
maximality `|σ ∪ η| = ρ(σ ∪ η) + t` and `v` lies in the span of `σ ∪ η`. This gives both rank
conditions for `τ`.

## References

* M. Kim, A. Lew, *Extensions of the colorful Helly theorem for `d`-collapsible and `d`-Leray
  complexes*, arXiv:2305.12360.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-- **Sets of given size and largest possible rank.** A matroid on a finite set with at least `n`
elements has a set with `n` elements whose rank is at least the minimum of `n` and the rank of the
matroid (Lemma 2.4 of arXiv:2305.12360). -/
theorem exists_card_eq_and_min_le_eRk [Fintype α] (M : Matroid α) {n : ℕ}
    (hn : n ≤ Fintype.card α) :
    ∃ U : Finset α, #U = n ∧ min (n : ℕ∞) M.eRank ≤ M.eRk (U : Set α) := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨B, rfl⟩ : ∃ B' : Finset α, (B' : Set α) = B := ⟨B.toFinite.toFinset, by simp⟩
  rcases le_total n #B with h | h
  · obtain ⟨U, hU, rfl⟩ := exists_subset_card_eq h
    refine ⟨U, rfl, (min_le_left _ _).trans ?_⟩
    rw [(hB.indep.subset (coe_subset.2 hU)).eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
  · obtain ⟨U, hU, rfl⟩ := exists_superset_card_eq h hn
    refine ⟨U, rfl, (min_le_right _ _).trans ?_⟩
    rw [← hB.eRk_eq_eRank]
    exact M.eRk_mono (coe_subset.2 hU)

/-- **The step of a collapsing sequence that leaves a family.** If the complex `X` is
`d`-collapsible and `R` is a nonempty set of faces of `X` with more than `d` elements, then there
are a complex `X'` with `R ⊆ X' ⊆ X` and a face `σ` of `X'` with exactly `d` elements that lies in a
unique maximal face `τ` of `X'` and in an element of `R`. -/
theorem IsCollapsible.exists_free_face {d : ℕ} {X : Set (Finset α)} (hX : IsLowerSet X)
    (h : IsCollapsible d X) {R : Set (Finset α)} (hR : R.Nonempty) (hRX : R ⊆ X)
    (hRd : ∀ s ∈ R, d < #s) :
    ∃ X' : Set (Finset α), IsLowerSet X' ∧ R ⊆ X' ∧ X' ⊆ X ∧
      ∃ σ τ, #σ = d ∧ σ ⊆ τ ∧ τ ∈ X' ∧ (∀ s ∈ X', σ ⊆ s → s ⊆ τ) ∧ ∃ s ∈ R, σ ⊆ s := by
  replace h := h.exists_steps hX
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (hRX hR.some_mem) (Set.notMem_empty _)
  | @head S S' hstep _ ih =>
    by_cases hRS : R ⊆ S'
    · obtain ⟨X', h1, h2, h3, h4⟩ := ih (hstep.isLowerSet hX) hRS
      obtain ⟨σ, τ, -, -, -, -, rfl⟩ := hstep
      exact ⟨X', h1, h2, h3.trans fun s hs => hs.1, h4⟩
    · obtain ⟨σ, τ, hστ, hτ, hc, hu, rfl⟩ := hstep
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.1 hRS
      have hσs : σ ⊆ s := by
        by_contra hcon
        exact hs' ⟨hRX hs, hcon⟩
      refine ⟨S, hX, hRX, subset_rfl, σ, τ, ?_, hστ, hτ, hu, s, hs, hσs⟩
      rcases hc with hc | ⟨rfl, hc⟩
      · exact hc
      · have h1 := card_le_card (hu s (hRX hs) hσs)
        have h2 := hRd s hs
        omega

/-- **The very colorful Helly theorem for matroids and `d`-collapsible complexes** (Theorem 1.6 of
arXiv:2305.12360). Let `X` be a `d`-collapsible complex on a finite set `V` and `M` a matroid of
rank `r` on `V`. Let `1 ≤ m ≤ k ≤ min (m + d, r)` and `|V| ≥ m + d`. Suppose that for all disjoint
sets `A` and `B` with `d` and `m` elements such that `A ∪ B` has rank at least `k` there is some
`v ∈ B` with `A ∪ {v} ∈ X`. Then there is a face `τ` of `X` of rank at least `r + 1 - m` whose
complement has rank at most `k - 1`.

The paper states the theorem for `d ≥ 1` and `r ≥ d + 1`; neither condition is needed. -/
theorem IsCollapsible.exists_mem_eRk_compl_le [Fintype α] [DecidableEq α] {d r m k : ℕ}
    {X : Set (Finset α)} (hX : IsLowerSet X) (h : IsCollapsible d X) (M : Matroid α)
    (hr : M.eRank = r) (hm : 1 ≤ m) (hmk : m ≤ k) (hkd : k ≤ m + d) (hkr : k ≤ r)
    (hcard : m + d ≤ Fintype.card α)
    (hU : ∀ A B : Finset α, #A = d → #B = m → Disjoint A B → (k : ℕ∞) ≤ M.eRk (↑(A ∪ B) : Set α) →
      ∃ v ∈ B, insert v A ∈ X) :
    ∃ τ ∈ X, ((r + 1 - m : ℕ) : ℕ∞) ≤ M.eRk (τ : Set α) ∧
      M.eRk ((τ : Set α)ᶜ) ≤ ((k - 1 : ℕ) : ℕ∞) := by
  -- the rank function with values in `ℕ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Finset α → ℕ, ∀ A : Finset α, (ρ A : ℕ∞) = M.eRk (A : Set α) :=
    ⟨fun A => (M.eRk (A : Set α)).toNat, fun A => ENat.natCast_toNat
      ((M.eRk_le_encard _).trans_lt A.finite_toSet.encard_lt_top).ne⟩
  have hmono : ∀ {A B : Finset α}, A ⊆ B → ρ A ≤ ρ B := fun {A B} hAB => by
    have := M.eRk_mono (coe_subset.2 hAB)
    rw [← hρ, ← hρ] at this
    exact_mod_cast this
  have hle : ∀ A : Finset α, ρ A ≤ #A := fun A => by
    have := M.eRk_le_encard (A : Set α)
    rw [← hρ, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have hsub : ∀ A B : Finset α, ρ (A ∩ B) + ρ (A ∪ B) ≤ ρ A + ρ B := fun A B => by
    have := M.eRk_inter_add_eRk_union_le (A : Set α) B
    rw [← coe_inter, ← coe_union, ← hρ, ← hρ, ← hρ, ← hρ] at this
    exact_mod_cast this
  have hunion : ∀ A B : Finset α, ρ (A ∪ B) ≤ ρ A + #B := fun A B => by
    have h1 := hsub A B
    have h2 := hle B
    omega
  have hclos : ∀ A B : Finset α, (∀ v ∈ B, ρ (insert v A) ≤ ρ A) → ρ (A ∪ B) = ρ A := by
    intro A B hAB
    induction B using Finset.induction_on with
    | empty => rw [union_empty]
    | insert v B _ ih =>
      have h1 := ih fun u hu => hAB u (mem_insert_of_mem hu)
      have h2 := hAB v (mem_insert_self v B)
      have h3 := hsub (A ∪ B) (insert v A)
      have h4 := hmono (A := A) (B := (A ∪ B) ∩ insert v A) fun x hx =>
        mem_inter.2 ⟨mem_union_left _ hx, mem_insert_of_mem hx⟩
      have h5 : A ∪ B ∪ insert v A = A ∪ insert v B := by
        ext x
        simp only [mem_union, mem_insert]
        tauto
      rw [h5] at h3
      have h6 := hmono (subset_union_left : A ⊆ A ∪ insert v B)
      omega
  have hruniv : ρ univ = r := by
    have := hρ univ
    rw [coe_univ, M.eRk_univ_eq, hr] at this
    exact_mod_cast this
  replace hU : ∀ A B : Finset α, #A = d → #B = m → Disjoint A B → k ≤ ρ (A ∪ B) →
      ∃ v ∈ B, insert v A ∈ X := fun A B hA hB hAB hk =>
    hU A B hA hB hAB (by rw [← hρ]; exact_mod_cast hk)
  classical
  suffices hmain : ∃ τ ∈ X, r + 1 - m ≤ ρ τ ∧ ρ τᶜ ≤ k - 1 by
    obtain ⟨τ, hτ, h1, h2⟩ := hmain
    refine ⟨τ, hτ, ?_, ?_⟩
    · rw [← hρ]
      exact_mod_cast h1
    · rw [← coe_compl, ← hρ]
      exact_mod_cast h2
  obtain ⟨t, ht⟩ : ∃ t, t + k = d + m := ⟨d + m - k, by omega⟩
  -- the last complex that contains all large faces with `|η| ≤ ρ(η) + t`
  let R : Set (Finset α) := {s | s ∈ X ∧ d < #s ∧ #s ≤ ρ s + t}
  have hR : R.Nonempty := by
    obtain ⟨U, hUc, hUr⟩ := exists_card_eq_and_min_le_eRk M hcard
    have hUk : k ≤ ρ U := by
      rw [hr, ← hρ] at hUr
      rcases min_le_iff.1 hUr with h1 | h1
      · have h2 : m + d ≤ ρ U := by exact_mod_cast h1
        omega
      · have h2 : r ≤ ρ U := by exact_mod_cast h1
        omega
    obtain ⟨A, hAU, hA⟩ := exists_subset_card_eq (show d ≤ #U by omega)
    have hB : #(U \ A) = m := by
      rw [card_sdiff_of_subset hAU]
      omega
    have hAB : A ∪ U \ A = U := union_sdiff_of_subset hAU
    obtain ⟨v, hv, hvX⟩ := hU A (U \ A) hA hB disjoint_sdiff (by rwa [hAB])
    have hvU : insert v A ⊆ U := insert_subset (mem_sdiff.1 hv).1 hAU
    have h1 := card_insert_of_notMem (mem_sdiff.1 hv).2
    refine ⟨insert v A, hvX, by omega, ?_⟩
    have h2 := hunion (insert v A) (U \ insert v A)
    rw [union_sdiff_of_subset hvU, card_sdiff_of_subset hvU] at h2
    have h3 := card_le_card hvU
    omega
  obtain ⟨X', hX', hRX', hX'X, σ, τ, hσ, hστ, hτ, hu, s, hs, hσs⟩ :=
    h.exists_free_face hX hR (fun s hs => hs.1) fun s hs => hs.2.1
  have hσt : #σ ≤ ρ σ + t := by
    have h1 := hunion σ (s \ σ)
    rw [union_sdiff_of_subset hσs, card_sdiff_of_subset hσs] at h1
    have h2 := card_le_card hσs
    have h3 := hs.2.2
    omega
  have hσX' : σ ∈ X' := hX' hστ hτ
  -- a maximal set `η`
  obtain ⟨η, hη, hmax⟩ := exists_max_image
    (univ.filter fun η : Finset α => #(σ ∪ η) ≤ ρ (σ ∪ η) + t ∧ ∀ u ∈ η, insert u σ ∉ X') card
    ⟨∅, by simpa using hσt⟩
  obtain ⟨hηt, hηX⟩ := (mem_filter.1 hη).2
  have hdisj : Disjoint σ η := disjoint_right.2 fun u hu huσ =>
    hηX u hu (by rwa [insert_eq_of_mem huσ])
  have hcardη : #(σ ∪ η) = d + #η := by rw [card_union_of_disjoint hdisj, hσ]
  have hηm : #η < m := by
    by_contra hcon
    obtain ⟨B, hBη, hB⟩ := exists_subset_card_eq (not_lt.1 hcon)
    have h1 := hunion (σ ∪ B) (η \ B)
    rw [union_assoc, union_sdiff_of_subset hBη, card_sdiff_of_subset hBη] at h1
    have h1' := card_le_card hBη
    have hdB : Disjoint σ B := disjoint_of_subset_right hBη hdisj
    obtain ⟨v, hv, hvX⟩ := hU σ B hσ hB hdB (by omega)
    have hvσ : v ∉ σ := disjoint_right.1 hdB hv
    have h2 : insert v σ ⊆ σ ∪ B := insert_subset (mem_union_right _ hv) subset_union_left
    have h3 := hunion (insert v σ) ((σ ∪ B) \ insert v σ)
    rw [union_sdiff_of_subset h2, card_sdiff_of_subset h2] at h3
    have h4 := card_le_card h2
    have h5 := card_insert_of_notMem hvσ
    have h6 := card_union_of_disjoint hdB
    exact hηX v (hBη hv) (hRX' ⟨hvX, by omega, by omega⟩)
  -- elements outside `τ` and `η`
  have hout : ∀ v ∉ τ, v ∉ η →
      ρ (insert v (σ ∪ η)) ≤ ρ (σ ∪ η) ∧ #(σ ∪ η) = ρ (σ ∪ η) + t := by
    intro v hvτ hvη
    have hvX : insert v σ ∉ X' := fun hcon =>
      hvτ (hu _ hcon (subset_insert v σ) (mem_insert_self v σ))
    have hvσ : v ∉ σ := fun hv => hvτ (hστ hv)
    have h1 := card_insert_of_notMem (show v ∉ σ ∪ η by simp [hvσ, hvη])
    have h2 := hmono (subset_insert v (σ ∪ η))
    have h3 : ¬ #(insert v (σ ∪ η)) ≤ ρ (insert v (σ ∪ η)) + t := fun hcon => by
      have h4 := hmax (insert v η) (mem_filter.2 ⟨mem_univ _, by rwa [union_insert], fun u hu' => by
        rcases mem_insert.1 hu' with rfl | hu'
        exacts [hvX, hηX u hu']⟩)
      rw [card_insert_of_notMem hvη] at h4
      omega
    omega
  have hspan : ρ (σ ∪ η ∪ τᶜ) = ρ (σ ∪ η) := hclos _ _ fun v hv => by
    by_cases hvη : v ∈ η
    · rw [insert_eq_of_mem (mem_union_right _ hvη)]
    · exact (hout v (mem_compl.1 hv) hvη).1
  refine ⟨τ, hX'X hτ, ?_, ?_⟩
  · -- `τ ∪ η` spans the matroid
    have h1 := hsub (τ ∪ η) (σ ∪ η ∪ τᶜ)
    have h2 : τ ∪ η ∪ (σ ∪ η ∪ τᶜ) = univ := by
      ext x
      simp only [mem_union, mem_compl, mem_univ, iff_true]
      tauto
    have h3 := hmono (A := σ ∪ η) (B := (τ ∪ η) ∩ (σ ∪ η ∪ τᶜ))
      (subset_inter (union_subset_union_left hστ) subset_union_left)
    have h4 := hunion τ η
    rw [h2, hruniv] at h1
    omega
  · by_cases hall : τᶜ ⊆ η
    · have h1 := (hle τᶜ).trans (card_le_card hall)
      omega
    · obtain ⟨v, hv, hvη⟩ := not_subset.1 hall
      have h1 := (hout v (mem_compl.1 hv) hvη).2
      have h2 := hmono (subset_union_right : τᶜ ⊆ σ ∪ η ∪ τᶜ)
      omega

/-- **The colorful Helly theorem for matroids and `d`-collapsible complexes** (G. Kalai, R.
Meshulam, *A topological colorful Helly theorem* (2005), Theorem 2.1; Theorem 1.2 of
arXiv:2305.12360). Let `X` be a `d`-collapsible complex on a finite set `V` and `M` a matroid on `V`
whose independent sets are faces of `X`. Then there is a face `τ` of `X` that spans `M` such that
the complement of `τ` has rank at most `d`. -/
theorem IsCollapsible.exists_eRk_eq_and_eRk_compl_le [Finite α] {d : ℕ}
    {X : Set (Finset α)} (hX : IsLowerSet X) (h : IsCollapsible d X) (M : Matroid α)
    (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ τ ∈ X, M.eRk (τ : Set α) = M.eRank ∧ M.eRk ((τ : Set α)ᶜ) ≤ d := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨B, rfl⟩ : ∃ B' : Finset α, (B' : Set α) = B := ⟨B.toFinite.toFinset, by simp⟩
  have hr : M.eRank = #B := by rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard]
  rcases le_or_gt #B d with hd | hd
  · exact ⟨B, hM B hB.indep, hB.eRk_eq_eRank,
      (M.eRk_le_eRank _).trans (by rw [hr]; exact_mod_cast hd)⟩
  · obtain ⟨τ, hτ, h1, h2⟩ := h.exists_mem_eRk_compl_le hX M hr le_rfl (show 1 ≤ d + 1 by omega)
      (by omega) hd (by have := card_le_univ B; omega) fun A C hA hC hAC hk => by
        obtain ⟨v, rfl⟩ := card_eq_one.1 hC
        refine ⟨v, mem_singleton_self v, ?_⟩
        rw [union_comm, ← insert_eq] at hk
        refine hM _ ((M.isRkFinite_set _).indep_of_encard_le_eRk ?_)
        rwa [Set.encard_coe_eq_coe_finsetCard,
          card_insert_of_notMem (disjoint_singleton_right.1 hAC), hA]
    refine ⟨τ, hτ, (M.eRk_le_eRank _).antisymm ?_, by simpa using h2⟩
    rw [hr]
    simpa using h1

/-- **Few missing faces.** Let `A` and `B` be disjoint sets with `d` and `m` elements such that
fewer than `m` of the subsets of `A ∪ B` with `d + 1` elements are not in `X`. Then there is some
`v ∈ B` with `A ∪ {v} ∈ X`. So the hypothesis of `IsCollapsible.exists_mem_eRk_compl_le` follows
from the condition that for every set `U` with `d + m` elements and rank at least `k` all but at
most `m - 1` of the subsets of `U` with `d + 1` elements are faces of `X` (remark after Theorem 1.7
of arXiv:2305.12360). -/
theorem exists_insert_mem_of_card_filter_lt [DecidableEq α] {d m : ℕ} {X : Set (Finset α)}
    [DecidablePred (· ∈ X)] {A B : Finset α} (hA : #A = d) (hB : #B = m) (hAB : Disjoint A B)
    (h : #{s ∈ powersetCard (d + 1) (A ∪ B) | s ∉ X} < m) : ∃ v ∈ B, insert v A ∈ X := by
  by_contra! hcon
  refine absurd h (not_lt.2 ?_)
  rw [← hB]
  refine card_le_card_of_injOn (fun v => insert v A) (fun v hv => ?_) fun v hv w hw hvw => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset (mem_union_right _ hv)
      subset_union_left, ?_⟩, hcon v hv⟩)
    rw [card_insert_of_notMem (disjoint_right.1 hAB hv), hA]
  · have h1 : v ∈ insert w A := by
      rw [← show insert v A = insert w A from hvw]
      exact mem_insert_self v A
    exact (mem_insert.1 h1).resolve_right (disjoint_right.1 hAB hv)

end TopComb.Leray
