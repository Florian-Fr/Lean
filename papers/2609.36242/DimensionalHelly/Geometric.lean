module

public import DimensionalHelly.GoodColors
public import DimensionalHelly.Combinatorics

/-!
# The induction on the dimension

* `exists_sets_of_retains`: Theorem 1.7 of arXiv:2609.36242 for compact convex sets and a compact
  convex set `Q` of dimension at most `d` that retains the condition. The induction on `d` takes
  place in a fixed space.
* `exists_mem_nonempty`: the resulting nonempty intersection.
-/

@[expose] public section

noncomputable section

open Module Finset TopComb

namespace DimensionalHelly

variable {E ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : ι → Set E} {c : ι → κ}

omit [FiniteDimensional ℝ E] in
/-- A nonempty family of sets with a nonnegative sum of dimensions has a nonempty member. -/
theorem exists_mem_nonempty {α : Type*} {𝓘 : Finset α} {K : α → Set E} (hne : 𝓘.Nonempty)
    (h : 0 ≤ ∑ I ∈ 𝓘, setDim (K I)) : ∃ I ∈ 𝓘, (K I).Nonempty := by
  obtain ⟨I, hI, h'⟩ := exists_le_of_sum_le (f := fun _ : α => (0 : ℤ))
    (g := fun I => setDim (K I)) hne (by rwa [sum_const_zero])
  exact ⟨I, hI, setDim_nonneg_iff.1 h'⟩

/-- **Theorem 1.7 of arXiv:2609.36242 for a retaining set.** Let the sets `U i` be compact and
convex, and let the compact convex set `Q₀` of dimension at most `d` retain the condition for the
colors in `R`. Put `s = |R| - k + 1`. Then there are `d + 1` different `s`-subsets `I` of `R` (only
one, if `k = 1`) such that the sum of the dimensions of the sets `Q₀ ∩ K_I(𝒞)` is not negative. -/
theorem exists_sets_of_retains (hU : ∀ i, IsCompact (U i)) (hU' : ∀ i, Convex ℝ (U i))
    (hc : Function.Surjective c) (d : ℕ) : ∀ (m k : ℕ) (R : Finset κ) (Q₀ : Set E), d + 1 ≤ #R →
      1 ≤ m → m ≤ k → k ≤ m + d → k ≤ #R → IsCompact Q₀ → Convex ℝ Q₀ →
      finrank ℝ (vectorSpan ℝ Q₀) ≤ d → Retains U c d m k R Q₀ →
      ∃ 𝓘 ⊆ powersetCard (#R - k + 1) R, #𝓘 = (if k = 1 then 1 else d + 1) ∧
        0 ≤ ∑ I ∈ 𝓘, setDim (Q₀ ∩ commonInter U c I) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro m k R Q₀ hdR hm hmk hkm hkR hQ₀ hQ₀' hd hret₀
  obtain ⟨Q, hQQ₀, hQmin, hQne, -⟩ :=
    lemma_4_2 (fun i => (hU i).isClosed) hc hdR hm hkm hkR hQ₀ hQ₀' hret₀
  obtain ⟨hQ, hQ', hret⟩ := hQmin.prop
  have hdQ : finrank ℝ (vectorSpan ℝ Q) ≤ d :=
    (Submodule.finrank_mono (vectorSpan_mono ℝ hQQ₀)).trans hd
  have hgood : ∀ v ∈ Q.extremePoints ℝ, ∃ I ∈ powersetCard (#R - k + 1) R,
      v ∈ commonInter U c I := fun v hv => by
    obtain ⟨I, hI, hIc, hvI⟩ := lemma_4_3 hU' hm hmk hkR hQmin hdQ hv
    exact ⟨I, mem_powersetCard.2 ⟨hI, hIc⟩, hvI⟩
  -- it suffices to consider the smaller set `Q`
  suffices h : ∃ 𝓘 ⊆ powersetCard (#R - k + 1) R, #𝓘 = (if k = 1 then 1 else d + 1) ∧
      0 ≤ ∑ I ∈ 𝓘, setDim (Q ∩ commonInter U c I) by
    obtain ⟨𝓘, h1, h2, h3⟩ := h
    exact ⟨𝓘, h1, h2, h3.trans (sum_le_sum fun I _ => setDim_mono
      (Set.inter_subset_inter_left _ hQQ₀))⟩
  rcases eq_or_ne k 1 with rfl | hk1
  · obtain ⟨v, hv⟩ := hQ.extremePoints_nonempty hQne
    obtain ⟨I, hI, hvI⟩ := hgood v hv
    refine ⟨{I}, singleton_subset_iff.2 hI, by simp, ?_⟩
    rw [sum_singleton]
    exact setDim_nonneg ⟨v, extremePoints_subset hv, hvI⟩
  rw [ite_eq_right hk1]
  have hcard : d + 1 ≤ #(powersetCard (#R - k + 1) R) :=
    hdR.trans (le_card_powersetCard (by omega) (by omega))
  rcases hdQ.eq_or_lt with hdQ | hlt
  · exact exists_sets_of_extremePoints hQ hQ' hQne hdQ hcard hgood
  set d' := finrank ℝ (vectorSpan ℝ Q) with hd'
  rcases le_or_gt (k - 1) (d - d') with hcase | hcase
  · -- all `s`-subsets have nonempty intersections
    obtain ⟨𝓘, h𝓘, h𝓘c⟩ := exists_subset_card_eq hcard
    refine ⟨𝓘, h𝓘, h𝓘c, sum_nonneg fun I hI => setDim_nonneg ?_⟩
    obtain ⟨hIR, hIc⟩ := mem_powersetCard.1 (h𝓘 hI)
    have hred := lemma_4_5 (j := k - 1) hc hIR hdR hm hlt (by omega) hcase le_rfl hkR hret
    obtain ⟨𝓙, h1, h2, h3⟩ := ih d' hlt _ _ I Q (by omega) (by omega) (min_le_right _ _)
      (by omega) (by omega) hQ hQ' le_rfl hred
    rw [ite_eq_left (by omega)] at h2
    obtain ⟨J, hJ, hJne⟩ := exists_mem_nonempty (card_pos.1 (by omega)) h3
    obtain ⟨hJI, hJc⟩ := mem_powersetCard.1 (h1 hJ)
    rwa [eq_of_subset_of_card_le hJI (by omega)] at hJne
  · -- omit `h = d - d'` colors
    have hred {R' : Finset κ} (hR' : R' ⊆ R) (hR'c : #R' + (d - d') = #R) :
        ∃ 𝓙 ⊆ powersetCard (#R - k + 1) R', #𝓙 = d' + 1 ∧
          0 ≤ ∑ I ∈ 𝓙, setDim (Q ∩ commonInter U c I) := by
      have hred := lemma_4_5 (j := d - d') hc hR' hdR hm hlt hR'c le_rfl (by omega) hkR hret
      obtain ⟨𝓙, h1, h2, h3⟩ := ih d' hlt _ _ R' Q (by omega) (by omega) (min_le_right _ _)
        (by omega) (by omega) hQ hQ' le_rfl hred
      rw [ite_eq_right (by omega)] at h2
      rw [show #R' - (k - (d - d')) + 1 = #R - k + 1 by omega] at h1
      exact ⟨𝓙, h1, h2, h3⟩
    classical
    -- the good `s`-subsets
    let 𝓖 := (powersetCard (#R - k + 1) R).filter fun I => (Q ∩ commonInter U c I).Nonempty
    have h𝓖 : ∀ I ∈ 𝓖, I ⊆ R ∧ I.Nonempty := fun I hI => by
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 (mem_filter.1 hI).1
      exact ⟨h1, card_pos.1 (by omega)⟩
    have h𝓖c : d - d' + 1 ≤ #𝓖 := by
      by_contra! hlt'
      obtain ⟨H, hHR, hHc, hH⟩ := exists_hitting_set h𝓖 (Nat.lt_succ_iff.1 hlt') (by omega)
      obtain ⟨𝓙, h1, h2, h3⟩ := hred (sdiff_subset (s := R) (t := H))
        (by rw [card_sdiff_of_subset hHR]; omega)
      obtain ⟨J, hJ, hJne⟩ := exists_mem_nonempty (card_pos.1 (by omega)) h3
      obtain ⟨hJR, hJc⟩ := mem_powersetCard.1 (h1 hJ)
      obtain ⟨x, hxJ, hxH⟩ := hH J (mem_filter.2
        ⟨mem_powersetCard.2 ⟨hJR.trans sdiff_subset, hJc⟩, hJne⟩)
      exact (mem_sdiff.1 (hJR hxJ)).2 hxH
    obtain ⟨𝓘, h𝓘, h𝓘c⟩ := exists_subset_card_eq (show d - d' ≤ #𝓖 by omega)
    obtain ⟨H, hHR, hHc, hH⟩ := exists_hitting_set (fun I hI => h𝓖 I (h𝓘 hI)) h𝓘c.le
      (show d - d' ≤ #R by omega)
    obtain ⟨𝓙, h1, h2, h3⟩ := hred (sdiff_subset (s := R) (t := H))
      (by rw [card_sdiff_of_subset hHR]; omega)
    have hdisj : Disjoint 𝓘 𝓙 := disjoint_left.2 fun I hI hJ => by
      obtain ⟨x, hxI, hxH⟩ := hH I hI
      exact (mem_sdiff.1 ((mem_powersetCard.1 (h1 hJ)).1 hxI)).2 hxH
    refine ⟨𝓘 ∪ 𝓙, union_subset (h𝓘.trans (filter_subset _ _))
      (h1.trans (powersetCard_mono sdiff_subset)),
      by rw [card_union_of_disjoint hdisj]; omega, ?_⟩
    rw [sum_union hdisj]
    exact add_nonneg (sum_nonneg fun I hI => setDim_nonneg (mem_filter.1 (h𝓘 hI)).2) h3

end DimensionalHelly
