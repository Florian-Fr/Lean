module

public import DimensionalHelly.Defs

/-!
# The matroidal and the colorful theorem for `d`-Leray complexes

* `theorem_2_4`: Theorem 2.4 of arXiv:2609.36242. Let `M` be a matroid of rank `r ≥ d + 1` whose
  independent sets are faces of a `d`-Leray complex `X` on the same set `V`. Then `M` has a basis
  `B` such that the sum of the link-Leray dimensions of the sets `V ∖ Span_M(B ∖ {v})`, `v ∈ B`, is
  not negative.
* `corollary_2_5`: Corollary 2.5, the case of a partition of `V` into `r` color classes.
* `theorem_2_2`: the theorem of Kalai and Meshulam, as a consequence.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace DimensionalHelly

variable {α : Type*} [LinearOrder α] [Fintype α] (R : Type*) [CommRing R] [IsDomain R]
  {X : Set (Finset α)} {d r : ℕ}

/-- **Theorem 2.4 of arXiv:2609.36242.** Let `r ≥ d + 1`, let `X` be a `d`-Leray complex on the
finite set `V`, and let `M` be a matroid of rank `r` on `V` whose independent sets are faces of
`X`. Then `M` has a basis `B` such that the sum over `v ∈ B` of the link-Leray dimensions of the
sets `V ∖ Span_M(B ∖ {v})` is not negative. The homology has coefficients in a domain `R`, for
instance `R = ℤ`. -/
theorem theorem_2_4 (hrd : d + 1 ≤ r) (hX : IsLowerSet X) (hd : IsLeray R d X) (M : Matroid α)
    (hE : M.E = Set.univ) (hr : M.eRank = r) (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ B : Finset α, M.IsBase B ∧ 0 ≤ ∑ v ∈ B, linkLerayDim R X (outside M (B.erase v)) := by
  obtain ⟨τ, hτ, n, hn, hnδ⟩ := exists_eRk_compl_le_linkLerayDim R hX M hE hM
  obtain ⟨ρ, hρ⟩ := exists_eRk_eq_natCast M (τ : Set α)ᶜ
  have hρδ : (ρ : ℤ) ≤ linkLerayDim R X τ := by
    rw [hρ] at hn
    have : ρ ≤ n := by exact_mod_cast hn
    omega
  have hρd : ρ ≤ d := by exact_mod_cast hρδ.trans (hd.linkLerayDim_le hX τ)
  obtain ⟨J, B, hJB, hB, hJ, -, hJτ⟩ := exists_isBase_of_eRk_compl hE hρ
  have hBr : #B = r := by
    have := hB.encard_eq_eRank
    rw [hr, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  refine ⟨B, hB, ?_⟩
  rw [← sum_sdiff hJB]
  have h1 : (#(B \ J) : ℤ) * ρ ≤ ∑ v ∈ B \ J, linkLerayDim R X (outside M (B.erase v)) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun v hv => hρδ.trans (linkLerayDim_anti hX ?_ hτ)
    refine (outside_anti M fun x hx => mem_erase.2 ⟨?_, hJB hx⟩).trans hJτ
    rintro rfl
    exact (mem_sdiff.1 hv).2 hx
  have h2 : (#J : ℤ) * (-1) ≤ ∑ v ∈ J, linkLerayDim R X (outside M (B.erase v)) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v _ => neg_one_le_linkLerayDim
  rw [card_sdiff_of_subset hJB, hBr, hJ] at h1
  rw [hJ] at h2
  have h3 : ((r - ρ : ℕ) : ℤ) = 1 + (r - ρ - 1 : ℕ) := by omega
  rw [h3] at h1
  nlinarith [mul_nonneg (Int.natCast_nonneg (r - ρ - 1)) (Int.natCast_nonneg ρ)]

/-- **Corollary 2.5 of arXiv:2609.36242.** Let `X` be a `d`-Leray complex on a finite set `V` that
is divided into `r ≥ d + 1` classes `V_j`. If all sets with at most one element in each class are
faces of `X`, that is `V₁ * ⋯ * V_r ⊆ X`, then the sum of the link-Leray dimensions of the classes
is not negative. Classes may be empty. -/
theorem corollary_2_5 {κ : Type*} [Fintype κ] [DecidableEq κ] (hκ : d + 1 ≤ Fintype.card κ)
    (hX : IsLowerSet X) (hd : IsLeray R d X) (c : α → κ)
    (h : ∀ s : Finset α, Set.InjOn c s → s ∈ X) :
    0 ≤ ∑ j, linkLerayDim R X (univ.filter fun v => c v = j) := by
  -- the partition matroid
  let M : Matroid α := (Matroid.freeOn Set.univ).comapOn Set.univ c
  have hM (s : Set α) : M.Indep s ↔ Set.InjOn c s := by
    simp only [M, Matroid.comapOn_indep_iff, Matroid.freeOn_indep_iff, Set.subset_univ, true_and,
      and_true]
  obtain ⟨τ, hτ, n, hn, hnδ⟩ := exists_eRk_compl_le_linkLerayDim R hX M rfl
    fun s hs => h s ((hM _).1 hs)
  have hnd : n ≤ d := by exact_mod_cast hnδ.trans (hd.linkLerayDim_le hX τ)
  -- the colors outside `τ`; there are at most `n` of them
  let T : Finset κ := τᶜ.image c
  have hT : #T ≤ n := by
    obtain ⟨s, hsτ, hinj, hsT⟩ := (Set.surjOn_image c (τᶜ : Finset α)).exists_subset_injOn_image_eq
    have hs : ((Set.toFinite s).toFinset : Set α) = s := Set.Finite.coe_toFinset _
    have hind : M.Indep s := (hM s).2 hinj
    have h1 := hind.encard_le_eRk_of_subset (X := (τ : Set α)ᶜ) (by simpa using hsτ)
    rw [← hinj.encard_image, hsT, ← coe_image, Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1.trans hn
  rw [← sum_sdiff (subset_univ T)]
  have h1 : (#(univ \ T) : ℤ) * n ≤
      ∑ j ∈ univ \ T, linkLerayDim R X (univ.filter fun v => c v = j) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun j hj => hnδ.trans (linkLerayDim_anti hX (fun v hv => ?_) hτ)
    by_contra hvτ
    exact (mem_sdiff.1 hj).2 (mem_image.2 ⟨v, mem_compl.2 hvτ, (mem_filter.1 hv).2⟩)
  have h2 : (#T : ℤ) * (-1) ≤ ∑ j ∈ T, linkLerayDim R X (univ.filter fun v => c v = j) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v _ => neg_one_le_linkLerayDim
  rw [card_sdiff_of_subset (subset_univ T), card_univ] at h1
  have h3 : ((Fintype.card κ - #T : ℕ) : ℤ) = 1 + (Fintype.card κ - #T - 1 : ℕ) := by omega
  rw [h3] at h1
  have h4 : (#T : ℤ) ≤ n := by exact_mod_cast hT
  nlinarith [mul_nonneg (Int.natCast_nonneg (Fintype.card κ - #T - 1)) (Int.natCast_nonneg n)]

/-- **Theorem 2.2 of arXiv:2609.36242** (G. Kalai, R. Meshulam). Let `X` be a `d`-Leray complex on a
finite set `V`, and let `M` be a matroid on `V` whose independent sets are faces of `X`. Then there
is a face `τ` of `X` such that the rank of `V ∖ τ` is at most `d`. -/
theorem theorem_2_2 (hX : IsLowerSet X) (hd : IsLeray R d X) (M : Matroid α)
    (hE : M.E = Set.univ) (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ τ ∈ X, M.eRk (τ : Set α)ᶜ ≤ d := by
  obtain ⟨τ, hτ, n, hn, hnδ⟩ := exists_eRk_compl_le_linkLerayDim R hX M hE hM
  have hnd : n ≤ d := by exact_mod_cast hnδ.trans (hd.linkLerayDim_le hX τ)
  exact ⟨τ, hτ, hn.trans (by exact_mod_cast hnd)⟩

end DimensionalHelly
