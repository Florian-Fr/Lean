module

public import DimensionalHelly.Defs
public import DimensionalHelly.Combinatorics
public import TopComb.Leray.ToleranceLeray

/-!
# Faces with a large link-Leray dimension

Lemmas of Section 6 of arXiv:2609.36242. Let `M` be a matroid of rank `r` on the vertex set `V` of a
complex `X`. A *certificate* for the parameters `k`, `q` is a face `τ` of `X` such that
`ρ₀ = r(V ∖ τ) ≤ k - 1` and `(δ_X(τ) + 1) · C(r - ρ₀, q) ≥ d + 1`.

* `HasCertificate`: the existence of a certificate.
* `HasSets`: a basis `B` and `p` different `q`-subsets `I` of `B` such that the sum of the
  link-Leray dimensions of the sets `V ∖ Span_M(B ∖ I)` is not negative.
* `lemma_6_1`: a certificate gives `d + 1` such sets, Lemma 6.1.
* `lemma_6_2`: a certificate for `m = 1`, Lemma 6.2.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace DimensionalHelly

variable {α : Type*} [LinearOrder α] [Fintype α] (R : Type*) [CommRing R]

/-- There is a face `τ` with `ρ₀ = r(V ∖ τ) ≤ k - 1` and `(δ_X(τ) + 1) · C(r - ρ₀, q) ≥ d + 1`. -/
def HasCertificate (X : Set (Finset α)) (M : Matroid α) (d r k q : ℕ) : Prop :=
  ∃ τ ∈ X, ∃ ρ₀ : ℕ, M.eRk (τ : Set α)ᶜ = ρ₀ ∧ ρ₀ ≤ k - 1 ∧
    (d + 1 : ℤ) ≤ (linkLerayDim R X τ + 1) * (r - ρ₀).choose q

/-- There are a basis `B` of `M` and `p` different `q`-subsets `I` of `B` such that the sum of the
link-Leray dimensions of the sets `V ∖ Span_M(B ∖ I)` is not negative. -/
def HasSets (X : Set (Finset α)) (M : Matroid α) (q p : ℕ) : Prop :=
  ∃ B : Finset α, M.IsBase B ∧ ∃ 𝓘 ⊆ powersetCard q B, #𝓘 = p ∧
    0 ≤ ∑ I ∈ 𝓘, linkLerayDim R X (outside M (B \ I))

variable {R} {X : Set (Finset α)} {M : Matroid α} {d r k q : ℕ}

omit [LinearOrder α] [Fintype α] in
theorem card_eq_of_isBase (hr : M.eRank = r) {B : Finset α} (hB : M.IsBase B) : #B = r := by
  have := hB.encard_eq_eRank
  rw [hr, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

/-- **Lemma 6.1 of arXiv:2609.36242.** Let `r ≥ d + 1`, `k ≥ 2` and `1 ≤ q ≤ r - k + 1`. If there
is a face `τ` of `X` with `ρ₀ = r(V ∖ τ) ≤ k - 1` and `(δ_X(τ) + 1) · C(r - ρ₀, q) ≥ d + 1`, then
there are a basis `B` of `M` and `d + 1` different `q`-subsets `I` of `B` such that the sum of the
link-Leray dimensions of the sets `V ∖ Span_M(B ∖ I)` is not negative. -/
theorem lemma_6_1 (hrd : d + 1 ≤ r) (hk : 2 ≤ k) (hkr : k ≤ r) (hq : 1 ≤ q) (hqr : q ≤ r - k + 1)
    (hX : IsLowerSet X) (hE : M.E = Set.univ) (hr : M.eRank = r)
    (h : HasCertificate R X M d r k q) : HasSets R X M q (d + 1) := by
  obtain ⟨τ, hτ, ρ₀, hρ, hρk, hcert⟩ := h
  obtain ⟨J, B, hJB, hB, hJ, -, hJτ⟩ := exists_isBase_of_eRk_compl hE hρ
  have hBr := card_eq_of_isBase hr hB
  have hIc : #(B \ J) = r - ρ₀ := by rw [card_sdiff_of_subset hJB, hBr, hJ]
  have hδ : 0 ≤ linkLerayDim R X τ := linkLerayDim_nonneg hτ
  -- the subsets of `B ∖ J`
  have hgood : ∀ I ∈ powersetCard q (B \ J),
      linkLerayDim R X τ ≤ linkLerayDim R X (outside M (B \ I)) := fun I hI => by
    refine linkLerayDim_anti hX
      ((outside_anti M fun x hx => mem_sdiff.2 ⟨hJB hx, fun h => ?_⟩).trans hJτ) hτ
    exact (mem_sdiff.1 ((mem_powersetCard.1 hI).1 h)).2 hx
  have hN : #(powersetCard q (B \ J)) = (r - ρ₀).choose q := by rw [card_powersetCard, hIc]
  refine ⟨B, hB, ?_⟩
  rcases le_total (d + 1) ((r - ρ₀).choose q) with hle | hle
  · obtain ⟨𝓘, h1, h2⟩ := exists_subset_card_eq (hle.trans hN.ge)
    exact ⟨𝓘, h1.trans (powersetCard_mono sdiff_subset), h2,
      sum_nonneg fun I hI => hδ.trans (hgood I (h1 hI))⟩
  · obtain ⟨𝓘, h1, h2, h3⟩ := exists_subsuperset_card_eq (s := powersetCard q (B \ J))
      (t := powersetCard q B) (powersetCard_mono sdiff_subset) (hN.le.trans hle)
      ((hrd.trans hBr.ge).trans (le_card_powersetCard hq (by omega)))
    refine ⟨𝓘, h2, h3, ?_⟩
    rw [← sum_sdiff h1]
    have h4 := card_nsmul_le_sum _ _ _ hgood
    have h5 := card_nsmul_le_sum (𝓘 \ powersetCard q (B \ J))
      (fun I => linkLerayDim R X (outside M (B \ I))) (-1) fun I _ => neg_one_le_linkLerayDim
    rw [card_sdiff_of_subset h1, h3, nsmul_eq_mul, Nat.cast_sub (by omega)] at h5
    rw [nsmul_eq_mul] at h4
    rw [hN] at h4 h5
    push_cast at h5
    linarith

theorem add_one_le_mul_choose {d a n q : ℕ} (had : a ≤ d) (hq : 1 ≤ q) (hqa : q + a ≤ n) {δ : ℤ}
    (hδ : (d : ℤ) - a ≤ δ) : (d + 1 : ℤ) ≤ (δ + 1) * n.choose q := by
  have h1 : a + 1 ≤ n.choose q := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.choose_pos (by omega)
    · exact (by omega : a + 1 ≤ n).trans (le_choose hq (by omega))
  have h1' : (a : ℤ) + 1 ≤ n.choose q := by exact_mod_cast h1
  have had' : (a : ℤ) ≤ d := by exact_mod_cast had
  nlinarith [mul_nonneg (Int.natCast_nonneg a) (sub_nonneg.2 had'),
    mul_le_mul (by linarith : (d : ℤ) - a + 1 ≤ δ + 1) h1' (by positivity) (by linarith)]

/-- **Lemma 6.2 of arXiv:2609.36242.** Let `r ≥ d + 1` and `2 ≤ k ≤ d + 1`, let `X` be a `d`-Leray
complex on `V`, and let `M` be a matroid of rank `r` on `V`. If every set of `d + 1` elements and
rank at least `k` is a face of `X`, then for all `q` with `1 ≤ q ≤ r - k + 1` there is a face `τ`
with `ρ₀ = r(V ∖ τ) ≤ k - 1` and `(δ_X(τ) + 1) · C(r - ρ₀, q) ≥ d + 1`. -/
theorem lemma_6_2 [IsDomain R] (hrd : d + 1 ≤ r) (hk : 2 ≤ k) (hkd : k ≤ d + 1) (hX : IsLowerSet X)
    (hd : IsLeray R d X) (hE : M.E = Set.univ) (hr : M.eRank = r)
    (h : ∀ U : Finset α, #U = d + 1 → k ≤ M.eRk U → U ∈ X) (hq : 1 ≤ q) (hqr : q ≤ r - k + 1) :
    HasCertificate R X M d r k q := by
  by_contra hcon
  have : M.Finite := ⟨Set.toFinite _⟩
  obtain ⟨t, ht⟩ : ∃ t, k + t = d + 1 := ⟨d + 1 - k, by omega⟩
  have hrk (A : Set α) : (toleranceMatroid M t).eRk A = min A.encard (M.eRk A + t) :=
    toleranceMatroid_eRk M t (by rw [hE]; exact Set.subset_univ A)
  have key : ∃ s : Finset α, (toleranceMatroid M t).Indep s ∧ s ∉ X := by
    refine exists_indep_notMem_of_homologyBound_lt (R := R) hX (toleranceMatroid M t)
      (by rw [toleranceMatroid_ground, hE]) (fun σ hσ hσu => hcon ?_) fun σ hσ hdep n hn => ?_
    · -- the whole vertex set is a certificate if it is a face
      refine ⟨σ, hσ, 0, by rw [hσu, Set.compl_univ, Matroid.eRk_empty]; rfl, by omega, ?_⟩
      have h1 : (r : ℤ) ≤ (r - 0).choose q := by exact_mod_cast le_choose hq (by omega)
      nlinarith [linkLerayDim_nonneg (R := R) hσ]
    · obtain ⟨ρ, hρ⟩ := exists_eRk_eq_natCast M (σ : Set α)ᶜ
      have hlt : M.eRk (σ : Set α)ᶜ + t < (σ : Set α)ᶜ.encard := by
        by_contra hlt
        exact hdep ⟨by rw [hE]; exact Set.subset_univ _, not_lt.1 hlt⟩
      rw [hrk, min_eq_right hlt.le, hρ] at hn
      obtain rfl : n = ρ + t := by exact_mod_cast hn.symm
      have h1 := homologyBound_le_linkLerayDim (R := R) hσ
      have h2 := hd.linkLerayDim_le hX σ
      by_contra! hlt'
      push_cast at hlt'
      have h3 : ρ ≤ k - 1 := by omega
      exact hcon ⟨σ, hσ, ρ, hρ, h3, add_one_le_mul_choose (a := k - 1 - ρ) (by omega) hq (by omega)
        (by omega)⟩
  obtain ⟨s, hs, hsX⟩ := key
  obtain ⟨A, hA, hAc, hAX⟩ := hd.exists_indep_card_eq_notMem hX (toleranceMatroid M t) (by
    rw [← Matroid.eRk_ground, toleranceMatroid_ground, hrk, M.eRk_ground, hr]
    refine le_min ?_ ?_
    · rw [← M.eRk_ground] at hr
      exact le_trans (by exact_mod_cast hrd) (hr.ge.trans (M.eRk_le_encard _))
    · exact_mod_cast hrd.trans (Nat.le_add_right r t)) hs hsX
  refine hAX (h A hAc ?_)
  have h1 := hA.2
  rw [Set.encard_coe_eq_coe_finsetCard, hAc, ← ht] at h1
  push_cast at h1
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top t)).1 h1

end DimensionalHelly
