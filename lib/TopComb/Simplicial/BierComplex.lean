module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic

/-!
# Bier complexes and their facets

A simplicial complex on a finite ground set `α` is a hereditary set system `K` of finite subsets
of `α` (`IsLowerSet K`; the empty set is a face of every nonempty `K`). Its *Alexander dual*
`B(K)` consists of the complements of the nonfaces, and its *Bier complex* is the deleted join of
`K` and `B(K)`, a simplicial complex on two copies of `α`:
`Bier(K) = {F ⊎ G : F ∈ K, G ∈ B(K), F ∩ G = ∅} = {F ⊎ ([n] \ H) : F ∈ K, H ∉ K, F ⊆ H}`
(T. Bier, 1992; J. Matoušek, *Using the Borsuk–Ulam Theorem*, Definition 5.6.1). Here the two
copies of `α` are `α ⊕ α` and `F ⊎ G` is `F.disjSum G`.

The facets of `Bier(K)` are the `F ⊎ ([n] \ H)` with `F ∈ K`, `H ∉ K`, `F ⊆ H` and `|H \ F| = 1`,
and `Bier(K)` is pure of dimension `|α| - 2` (Lemma 5.6.4 of Matoušek's book). The proof walks
from `F` to `H` one element at a time and stops at the first set that is not a face of `K`; it
uses no property of `K`.

* `TopComb.Bier.alexanderDual`, `TopComb.Bier.bierComplex`, `TopComb.Bier.mem_bierComplex_iff`;
* `TopComb.Bier.isLowerSet_alexanderDual`, `TopComb.Bier.isLowerSet_bierComplex`: both are
  simplicial complexes when `K` is;
* `TopComb.Bier.maximal_bierComplex_iff`: the facets;
* `TopComb.Bier.exists_maximal_bierComplex_superset`, `TopComb.Bier.card_of_maximal_bierComplex`:
  every face lies in a facet, and every facet has `|α| - 1` vertices.
-/

@[expose] public section

namespace TopComb.Bier

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Alexander dual.** The complements of the nonfaces of `K`: `B(K) = {G : [n] \ G ∉ K}`. -/
def alexanderDual (K : Set (Finset α)) : Set (Finset α) :=
  {G | Gᶜ ∉ K}

/-- **Bier complex.** The deleted join of `K` and its Alexander dual, on the vertex set `α ⊕ α`:
the sets `F ⊎ G` (`F.disjSum G`) with `F ∈ K`, `G ∈ B(K)` and `F ∩ G = ∅`. -/
def bierComplex (K : Set (Finset α)) : Set (Finset (α ⊕ α)) :=
  {s | s.toLeft ∈ K ∧ s.toRight ∈ alexanderDual K ∧ Disjoint s.toLeft s.toRight}

theorem mem_alexanderDual {K : Set (Finset α)} {G : Finset α} :
    G ∈ alexanderDual K ↔ Gᶜ ∉ K := Iff.rfl

/-- **Faces of the Bier complex.** They are the `F ⊎ ([n] \ H)` with `F ∈ K`, `H ∉ K` and
`F ⊆ H`. -/
theorem mem_bierComplex_iff {K : Set (Finset α)} {s : Finset (α ⊕ α)} :
    s ∈ bierComplex K ↔ ∃ F H, F ∈ K ∧ H ∉ K ∧ F ⊆ H ∧ s = F.disjSum Hᶜ := by
  constructor
  · rintro ⟨hF, hG, hdisj⟩
    refine ⟨s.toLeft, s.toRightᶜ, hF, hG, ?_, ?_⟩
    · exact subset_compl_iff_disjoint_right.2 hdisj
    · rw [compl_compl, toLeft_disjSum_toRight]
  · rintro ⟨F, H, hF, hH, hFH, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rwa [toLeft_disjSum]
    · rwa [toRight_disjSum, mem_alexanderDual, compl_compl]
    · rw [toLeft_disjSum, toRight_disjSum]
      exact subset_compl_iff_disjoint_right.1 (by rwa [compl_compl])

theorem disjSum_compl_mem_bierComplex {K : Set (Finset α)} {F H : Finset α} (hF : F ∈ K)
    (hH : H ∉ K) (hFH : F ⊆ H) : F.disjSum Hᶜ ∈ bierComplex K :=
  mem_bierComplex_iff.2 ⟨F, H, hF, hH, hFH, rfl⟩

/-- **The Alexander dual of a complex is a complex.** -/
theorem isLowerSet_alexanderDual {K : Set (Finset α)} (hK : IsLowerSet K) :
    IsLowerSet (alexanderDual K) := fun _ _ hba ha hb =>
  ha (hK (compl_le_compl hba) hb)

/-- **The Bier complex of a complex is a complex.** -/
theorem isLowerSet_bierComplex {K : Set (Finset α)} (hK : IsLowerSet K) :
    IsLowerSet (bierComplex K) := fun _ _ hba ha =>
  ⟨hK (toLeft_subset_toLeft hba) ha.1,
    isLowerSet_alexanderDual hK (toRight_subset_toRight hba) ha.2.1,
    ha.2.2.mono (toLeft_subset_toLeft hba) (toRight_subset_toRight hba)⟩

/-- Between a face `F` and a nonface `H ⊇ F` there are a face `F'` and a nonface `H'` with
`F ⊆ F' ⊆ H' ⊆ H` and `|H' \ F'| = 1`. -/
theorem exists_step {K : Set (Finset α)} :
    ∀ (k : ℕ) (F H : Finset α), #(H \ F) = k → F ∈ K → H ∉ K → F ⊆ H →
      ∃ F' H', F' ∈ K ∧ H' ∉ K ∧ F ⊆ F' ∧ F' ⊆ H' ∧ H' ⊆ H ∧ #(H' \ F') = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F H hk hF hH hFH
    have hne : (H \ F).Nonempty := by
      rw [sdiff_nonempty]
      intro hHF
      exact hH (subset_antisymm hFH hHF ▸ hF)
    obtain ⟨x, hx⟩ := hne
    rw [mem_sdiff] at hx
    by_cases hxK : insert x F ∈ K
    · have hlt : #(H \ insert x F) < k := by
        rw [← hk, sdiff_insert]
        exact card_erase_lt_of_mem (mem_sdiff.2 hx)
      obtain ⟨F', H', hF', hH', h1, h2, h3, h4⟩ :=
        ih _ hlt (insert x F) H rfl hxK hH (insert_subset hx.1 hFH)
      exact ⟨F', H', hF', hH', (subset_insert _ _).trans h1, h2, h3, h4⟩
    · refine ⟨F, insert x F, hF, hxK, subset_rfl, subset_insert _ _, insert_subset hx.1 hFH, ?_⟩
      rw [insert_sdiff_of_notMem _ hx.2, sdiff_self]
      simp

/-- **Facets of the Bier complex** (J. Matoušek, *Using the Borsuk–Ulam Theorem*, Lemma 5.6.4).
The maximal faces of `Bier(K)` are the `F ⊎ ([n] \ H)` with `F ∈ K`, `H ∉ K`, `F ⊆ H` and
`|H \ F| = 1`. -/
theorem maximal_bierComplex_iff {K : Set (Finset α)} {s : Finset (α ⊕ α)} :
    Maximal (· ∈ bierComplex K) s ↔
      ∃ F H, F ∈ K ∧ H ∉ K ∧ F ⊆ H ∧ #(H \ F) = 1 ∧ s = F.disjSum Hᶜ := by
  constructor
  · rintro ⟨hs, hmax⟩
    obtain ⟨F, H, hF, hH, hFH, rfl⟩ := mem_bierComplex_iff.1 hs
    obtain ⟨F', H', hF', hH', h1, h2, h3, h4⟩ := exists_step _ F H rfl hF hH hFH
    have hle : F.disjSum Hᶜ ⊆ F'.disjSum H'ᶜ := disjSum_mono h1 (compl_subset_compl.2 h3)
    have heq := le_antisymm (hmax (disjSum_compl_mem_bierComplex hF' hH' h2) hle) hle
    rw [disjSum_inj, compl_inj_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨F', H', hF, hH, hFH, h4, rfl⟩
  · rintro ⟨F, H, hF, hH, hFH, h1, rfl⟩
    refine ⟨disjSum_compl_mem_bierComplex hF hH hFH, fun t ht hst => ?_⟩
    obtain ⟨F', H', hF', hH', hFH', rfl⟩ := mem_bierComplex_iff.1 ht
    rw [disjSum_subset, toLeft_disjSum, toRight_disjSum,
      compl_subset_compl] at hst
    obtain ⟨hFF', hH'H⟩ := hst
    have hcard := card_sdiff_of_subset hFH
    have hne : F' ≠ H' := fun h => hH' (h ▸ hF')
    have hlt : #F' < #H' := card_lt_card (ssubset_of_subset_of_ne hFH' hne)
    have h1' := card_le_card hFF'
    have h2' := card_le_card hH'H
    have hF'F : F' = F := (eq_of_subset_of_card_le hFF' (by omega)).symm
    have hHH' : H' = H := eq_of_subset_of_card_le hH'H (by omega)
    rw [hF'F, hHH']

/-- **Facets of the Bier complex have `|α| - 1` vertices.** -/
theorem card_of_maximal_bierComplex {K : Set (Finset α)} {s : Finset (α ⊕ α)}
    (hs : Maximal (· ∈ bierComplex K) s) : #s = Fintype.card α - 1 := by
  obtain ⟨F, H, -, -, hFH, h1, rfl⟩ := maximal_bierComplex_iff.1 hs
  have hcard := card_sdiff_of_subset hFH
  have hH := card_le_univ H
  rw [card_disjSum, card_compl]
  omega

/-- **Every face of the Bier complex lies in a facet.** -/
theorem exists_maximal_bierComplex_superset {K : Set (Finset α)} {s : Finset (α ⊕ α)}
    (hs : s ∈ bierComplex K) : ∃ t, Maximal (· ∈ bierComplex K) t ∧ s ⊆ t := by
  obtain ⟨F, H, hF, hH, hFH, rfl⟩ := mem_bierComplex_iff.1 hs
  obtain ⟨F', H', hF', hH', h1, h2, h3, h4⟩ := exists_step _ F H rfl hF hH hFH
  exact ⟨F'.disjSum H'ᶜ, maximal_bierComplex_iff.2 ⟨F', H', hF', hH', h2, h4, rfl⟩,
    disjSum_mono h1 (compl_subset_compl.2 h3)⟩

end TopComb.Bier
