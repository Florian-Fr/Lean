module

public import IntersectionPatterns.Core
public import IntersectionPatterns.CyclicGaps
public import TopComb.Kneser.AFL
public import TopComb.Convex.MomentCurve

/-!
# Points in cyclic position and colorings of Kneser hypergraphs

Section 6 of arXiv:1607.01003: Lemma 6.3 (alternating subsets on the moment curve), Lemma 6.4
(an affine map without `r`-fold intersections for the complex avoiding the sets that are
`t`-stable on average) and Theorem 6.5 (the chromatic number of `KG^r(k, n; t)`).

Lemma 6.4 is proved with the vertices on the stretched moment curve (`stretchedPts`) instead of
in strong general position on the moment curve, for `k ≥ 2` and
`t ≤ r(k - 3)/(2(k - 1)) + 1`; this range contains the parameter `t` of Theorem 6.5. The printed
range `t < (r - 1)⌊d/2⌋/(k - 1) + 1` is not covered (see the package README).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

/-- **Lemma 6.3 of arXiv:1607.01003**: if the convex hulls of two disjoint finite sets of points
on the moment curve in `ℝ^d` meet (the points given by their parameters `A`, `B`), there are
subsets of sizes `⌊d/2 + 1⌋` and `⌈d/2 + 1⌉`, in some order, whose convex hulls meet and whose
points alternate along the curve. -/
theorem lemma_6_3 {d : ℕ} {A B : Finset ℝ} (hAB : Disjoint A B)
    (h : (convexHull ℝ (MomentCurve.point d '' ↑A) ∩
      convexHull ℝ (MomentCurve.point d '' ↑B)).Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      ((A'.card = d / 2 + 1 ∧ B'.card = (d + 1) / 2 + 1) ∨
        (A'.card = (d + 1) / 2 + 1 ∧ B'.card = d / 2 + 1)) ∧
      (convexHull ℝ (MomentCurve.point d '' ↑A') ∩
        convexHull ℝ (MomentCurve.point d '' ↑B')).Nonempty ∧
      (∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ < a₂ → ∃ b ∈ B', a₁ < b ∧ b < a₂) ∧
      (∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ < b₂ → ∃ a ∈ A', b₁ < a ∧ a < b₂) :=
  MomentCurve.exists_alternating hAB h

/-- For `k ≤ 3` and `t ≤ r(k - 3)/(2(k - 1)) + 1 ≤ 1`, every `k`-set is `t`-stable on
average. -/
theorem avgStable_of_le_three {n k r : ℕ} {t : ℚ} (hk : k ≤ 3)
    (ht : ((k : ℚ) - 1) * (t - 1) ≤ (r : ℚ) * (k - 3) / 2) {τ : Finset (Fin n)}
    (hτ : τ.card = k) : AvgStable t τ := by
  have h1 := maxGap_add_card_le τ
  have h2 : ((maxGap τ : ℕ) : ℚ) + τ.card ≤ n := by exact_mod_cast h1
  have hk3 : (k : ℚ) ≤ 3 := by exact_mod_cast hk
  have h3 : (r : ℚ) * ((k : ℚ) - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (by linarith)
  unfold AvgStable
  rw [hτ] at h2 ⊢
  linarith

/-- **Lemma 6.4 of arXiv:1607.01003, on the stretched moment curve**: for `r ≥ 2`, `k ≥ 2`,
`(r - 1)d > r(k - 2)` and `t ≤ r(k - 3)/(2(k - 1)) + 1`, the affine map sending the vertices to
the stretched moment curve in `ℝ^d` maps no `r` pairwise disjoint faces of the complex `K`
avoiding the `k`-sets that are `t`-stable on average to sets with a common point. -/
theorem lemma_6_4_stretched {r k d N : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hd : r * (k - 2) < (r - 1) * d) {t : ℚ}
    (ht : t ≤ (r : ℚ) * (k - 3) / (2 * (k - 1)) + 1) (σ : Fin r → Finset (Fin (N + 1)))
    (hσ : ∀ i, σ i ∈ (Cx.ofMissing (avgStableSets (N + 1) k t)).faces)
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j)) :
    ¬ ImagesMeet (affMap (stretchedPts d (N + 1))) σ := by
  intro hmeet
  obtain ⟨S, hsub, hS⟩ := exists_isColorfulTuple_of_imagesMeet_affMap_stretched (by omega) hdisj
    hmeet
  have hkt : ((k : ℚ) - 1) * (t - 1) ≤ (r : ℚ) * (k - 3) / 2 := by
    have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 : t - 1 ≤ (r : ℚ) * (k - 3) / (2 * (k - 1)) := by linarith
    calc ((k : ℚ) - 1) * (t - 1) ≤ ((k : ℚ) - 1) * ((r : ℚ) * (k - 3) / (2 * (k - 1))) :=
          mul_le_mul_of_nonneg_left h1 hk1.le
      _ = (r : ℚ) * (k - 3) / 2 := by field_simp
  have key : ∃ j, ∃ τ ⊆ S j, τ.card = k ∧ AvgStable t τ := by
    rcases le_or_gt 4 k with hk4 | hk4
    · exact exists_avgStable_of_isColorfulTuple hr hk4 hd hS hkt
    · have hsum := (isTverbergTuple_of_isColorfulTuple (by omega) hS).2
      obtain ⟨j, hj⟩ : ∃ j, k ≤ (S j).card := by
        by_contra hall
        push Not at hall
        have hle : ∑ j, (S j).card ≤ ∑ _j : Fin r, (k - 1) :=
          sum_le_sum fun j _ => by have := hall j; omega
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
        have h1 : r * (k - 1) = r * (k - 2) + r := by
          rw [show k - 1 = (k - 2) + 1 by omega, Nat.mul_succ]
        have h2 : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := by ring
        omega
      obtain ⟨τ, hτ, hτc⟩ := exists_subset_card_eq hj
      exact ⟨j, τ, hτ, hτc, avgStable_of_le_three (by omega) hkt hτc⟩
  obtain ⟨j, τ, hτS, hτc, hτA⟩ := key
  exact (hσ j).2 τ ⟨hτc, hτA⟩ (hτS.trans (hsub j))

/-- **Lemma 6.4 of arXiv:1607.01003**, in the range `k ≥ 2`, `t ≤ r(k - 3)/(2(k - 1)) + 1`: for
`r ≥ 2` and `(r - 1)d > r(k - 2)`, let `K` be the complex of the subsets of `{1, …, n}`
containing no `k`-set that is `t`-stable on average. There is an affine map `K → ℝ^d` (given by
the images of the vertices) such that the images of any `r` pairwise disjoint faces of `K` have
no common point. -/
theorem lemma_6_4 {r k d N : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hd : r * (k - 2) < (r - 1) * d)
    {t : ℚ} (ht : t ≤ (r : ℚ) * (k - 3) / (2 * (k - 1)) + 1) :
    ∃ p : Fin (N + 1) → Fin d → ℝ, ∀ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.ofMissing (avgStableSets (N + 1) k t)).faces) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ¬ ImagesMeet (affMap p) σ :=
  ⟨stretchedPts d (N + 1), lemma_6_4_stretched hr hk hd ht⟩

/-- **Theorem 6.5 of arXiv:1607.01003**: for a prime power `r`, `r - 1 ∣ n - 1`, `k ≥ 4`,
`t = r(k - 3)/(2(k - 1)) + 1` and `r k ≤ n + 1`, the hypergraph `KG^r(k, n; t)` of the `k`-subsets
of `{1, …, n}` that are `t`-stable on average has chromatic number
`⌈(n - r(k - 1))/(r - 1)⌉`. -/
theorem theorem_6_5 {r k n : ℕ} (hpp : IsPrimePow r) (hdiv : r - 1 ∣ n - 1) (hk : 4 ≤ k)
    (hn : r * k ≤ n + 1) :
    familyChromatic r (avgStableSets n k ((r : ℚ) * (k - 3) / (2 * (k - 1)) + 1)) =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hr := hpp.two_le
  have hrk : 2 * k ≤ r * k := Nat.mul_le_mul_right _ hr
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set t : ℚ := (r : ℚ) * (k - 3) / (2 * (k - 1)) + 1 with ht
  set X := avgStableSets (N + 1) k t with hX
  -- the dimension `d` of the proof: `r(k - 1) - 1 ≥ (r - 1)d > r(k - 2)`
  set d := (r * (k - 1) - 1) / (r - 1) with hd
  have hr1 : 0 < r - 1 := by omega
  have hd1 : (r - 1) * d ≤ r * (k - 1) - 1 := by
    rw [hd, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hdd : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := by ring
  have hd2 : r * (k - 1) - 1 < (r - 1) * (d + 1) := by
    have h1 := Nat.div_add_mod (r * (k - 1) - 1) (r - 1)
    have h2 := Nat.mod_lt (r * (k - 1) - 1) hr1
    rw [← hd] at h1
    omega
  have hk1 : r * (k - 1) = r * (k - 2) + r := by
    rw [show k - 1 = (k - 2) + 1 by omega, Nat.mul_succ]
  have hk0 : r * k = r * (k - 1) + r := by
    rw [show k = (k - 1) + 1 by omega, Nat.mul_succ]; simp
  have hdlow : r * (k - 2) < (r - 1) * d := by omega
  -- the forbidden family is an antichain of nonempty sets
  have hXk : X ⊆ kSets (N + 1) k := fun σ hσ => hσ.1
  have hne : ∀ σ ∈ X, σ.Nonempty := fun σ hσ => card_pos.mp (by rw [hσ.1]; omega)
  have hanti : IsAntichain (· ⊆ ·) X := by
    intro σ hσ τ hτ hστ hsub
    exact hστ (eq_of_subset_of_card_le hsub (by rw [hσ.1, hτ.1]))
  have hmin : (Cx.ofMissing X).minNonfaces (Cx.full N) = X := lemma_4_2 X hne hanti
  -- Lemma 6.4 and Corollary 4.7
  obtain ⟨p, hp⟩ := lemma_6_4 (N := N) hr (by omega) hdlow (le_refl t)
  have hlow := corollary_4_7 hpp (d := d) (by omega) (Cx.ofMissing X) (affMap p)
    (continuous_affMap p).continuousOn hp
  rw [hmin] at hlow
  obtain ⟨q, hq⟩ := hdiv
  have hNq : N = (r - 1) * q := by simpa using hq
  have hNdiv : N / (r - 1) = q := by rw [hNq, Nat.mul_div_cancel_left _ hr1]
  rw [hNdiv] at hlow
  apply familyChromatic_eq_of_bounds hr
  · rcases Nat.lt_or_ge (N + 1) (r * k) with h | h
    · -- `r k = n + 1`: no `r` pairwise disjoint `k`-sets, one color
      have hval : (N + 1 - r * (k - 1) + r - 2) / (r - 1) = 1 := by
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hval]
      refine familyColorable_one_iff.mpr fun σ hσ hd' => ?_
      have hcard : (univ.biUnion σ).card = r * k := by
        rw [card_biUnion fun i _ j _ hij => hd' i j hij]
        simp [fun i => (hσ i).1]
      have := card_le_univ (univ.biUnion σ)
      simp only [Fintype.card_fin] at this
      omega
    · exact (familyColorable_kSets hr (by omega) h).mono hXk
  · intro c hc hcol
    have hle := (familyChromatic_le hcol).trans' hlow
    have h1 : (r - 1) * (q - d) ≤ (r - 1) * c := Nat.mul_le_mul_left _ hle
    rw [Nat.mul_sub] at h1
    omega

end IntersectionPatterns
