module

public import TopComb.Leray.LinkLerayDimension
public import TopComb.Leray.RelativeFacewise

/-!
# Matroids and the link-Leray dimension

Let `M` be a matroid on the finite set `V` of vertices of a complex `X`, and let all independent
sets of `M` be faces of `X`. By the theorem of G. Kalai and R. Meshulam there is a face `τ` such
that the rank of `V ∖ τ` is at most the Leray number of `X`. The proof gives the better bound by
the link-Leray dimension of `τ`.

* `exists_eRk_compl_le_linkLerayDim`: this bound, over a domain.
* `exists_indep_notMem_of_homologyBound_lt`: the contraposition in terms of the homology of links.
* `IsLeray.exists_indep_card_eq_notMem`: the Helly property for the independent sets of a matroid.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

/-- The rank of a set in a matroid on a finite type is a natural number. -/
theorem exists_eRk_eq_natCast {α : Type*} [Finite α] (M : Matroid α) (A : Set α) :
    ∃ n : ℕ, M.eRk A = n :=
  (ENat.ne_top_iff_exists.1 (M.isRkFinite_set A).eRk_lt_top.ne).imp fun _ h => h.symm

variable {α : Type*} [LinearOrder α] [Finite α] (R : Type*) [CommRing R] [IsDomain R]
  {X : Set (Finset α)}

/-- **The Kalai–Meshulam theorem with the link-Leray dimension.** If the independent sets of a
matroid on the finite vertex set are faces of the complex `X`, then there is a face `τ` of `X` such
that the rank of the complement of `τ` is at most the link-Leray dimension of `τ`. -/
theorem exists_eRk_compl_le_linkLerayDim (hX : IsLowerSet X) (M : Matroid α)
    (hE : M.E = Set.univ) (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ τ ∈ X, ∃ n : ℕ, M.eRk (τ : Set α)ᶜ ≤ n ∧ (n : ℤ) ≤ linkLerayDim R X τ := by
  have hcompl (σ : Finset α) : M.E \ (σ : Set α) = (σ : Set α)ᶜ := by
    rw [hE, Set.compl_eq_univ_sdiff]
  by_cases h : ∃ s ∈ X, (s : Set α) = M.E
  · obtain ⟨s, hs, hsE⟩ := h
    exact ⟨s, hs, 0, by rw [hsE, hE, Set.compl_univ, Matroid.eRk_empty]; exact le_rfl,
      linkLerayDim_nonneg hs⟩
  · push Not at h
    obtain ⟨σ, hσ, -, n, hn, hac⟩ := exists_not_acyc_link_of_indep_mem (FractionRing R) hX M
      (fun s _ => by rw [hE]; exact Set.subset_univ _) h hM
    rw [hcompl] at hn
    exact ⟨σ, hσ, n, hn, (le_linkLerayDim_of_not_acyc hσ hac).trans
      (linkLerayDim_le_of_isFractionRing R (FractionRing R) X σ)⟩

variable {R}

/-- **Independent sets outside a complex** (G. Kalai, R. Meshulam). Let `X` be a complex that does
not contain the whole vertex set `V`. If for every face `σ` of `X` whose complement is dependent
the reduced homology of the link of `σ` vanishes in all degrees at least `r(V ∖ σ) - 1`, then some
independent set of the matroid is not a face of `X`. -/
theorem exists_indep_notMem_of_homologyBound_lt (hX : IsLowerSet X) (M : Matroid α)
    (hE : M.E = Set.univ) (hV : ∀ σ ∈ X, (σ : Set α) ≠ Set.univ)
    (h : ∀ σ ∈ X, ¬ M.Indep (σ : Set α)ᶜ → ∀ n : ℕ, M.eRk (σ : Set α)ᶜ = n →
      homologyBound R X σ + 1 ≤ n) :
    ∃ s : Finset α, M.Indep s ∧ s ∉ X := by
  refine exists_indep_notMem_of_acyc_link (FractionRing R) hX M
    (fun s _ => by rw [hE]; exact Set.subset_univ _) (fun s hs => by rw [hE]; exact hV s hs)
    fun σ hσ hdep n hn => ?_
  rw [hE, ← Set.compl_eq_univ_sdiff] at hdep hn
  obtain ⟨m, hm⟩ := exists_eRk_eq_natCast M (σ : Set α)ᶜ
  have h1 := h σ hσ hdep m hm
  rw [hm] at hn
  have h2 : m ≤ n := by exact_mod_cast hn
  have h3 := homologyBound_le_of_isFractionRing R (FractionRing R) X σ
  exact acyc_of_homologyBound_lt (by omega)

/-- If an independent set of a matroid of rank at least `d + 1` is not a face of the `d`-Leray
complex `X`, then there is an independent set with `d + 1` elements that is not a face. -/
theorem IsLeray.exists_indep_card_eq_notMem {d : ℕ} (hd : IsLeray R d X) (hX : IsLowerSet X)
    (M : Matroid α) (hr : ((d + 1 : ℕ) : ℕ∞) ≤ M.eRank) {s : Finset α} (hs : M.Indep s)
    (hsX : s ∉ X) : ∃ A : Finset α, M.Indep A ∧ #A = d + 1 ∧ A ∉ X := by
  classical
  by_contra! hcon
  refine hsX (hd.mem_of_forall_card_le fun u hu hcard => ?_)
  obtain ⟨B, hB, huB⟩ := (hs.subset (coe_subset.2 hu)).exists_isBase_superset
  obtain ⟨b, rfl⟩ : ∃ b : Finset α, (b : Set α) = B := ⟨B.toFinite.toFinset, by simp⟩
  have hb : d + 1 ≤ #b := by
    rw [← hB.encard_eq_eRank, Set.encard_coe_eq_coe_finsetCard] at hr
    exact_mod_cast hr
  obtain ⟨A, huA, hAb, hA⟩ := exists_subsuperset_card_eq (coe_subset.1 huB) hcard hb
  exact hX huA (hcon A (hB.indep.subset (coe_subset.2 hAb)) hA)

end TopComb.Leray
