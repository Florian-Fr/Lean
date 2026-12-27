module

public import Mathlib.GroupTheory.Perm.Fin
public import TopComb.MeasureConcentration.HammingDistance
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Moments.Azuma

/-!
# Concentration for permutations

The distance of two permutations `σ` and `τ` of `n` elements is the number of the elements `i` with
`σ i ≠ τ i`. Let `f` be a function on the permutations with Lipschitz constant `1` for this
distance. For a random permutation, `f` is sub-Gaussian around its mean with the constant `n`. The
proof is by induction on `n`: the means of `f` over the permutations with `σ 0 = p` and over those
with `σ 0 = q` differ by at most `2`, because `σ ↦ (p q) σ` is a bijection between the two sets that
changes two values. If a set `A` contains at least half of the permutations, then the proportion of
the permutations at distance more than `t` from `A` is at most `exp (-t² / (8 n))`.

* `TopComb.sum_exp_mul_perm_le`: the bound for the exponential sums.
* `TopComb.hasSubgaussianMGF_uniformOn_perm`: the same for the uniform probability measure.
* `TopComb.card_perm_add_le`: the upper tail around the mean.
* `TopComb.card_perm_hammingDist_le`: concentration for sets of permutations.

## References

* B. Maurey, *Construction de suites symétriques*, C. R. Acad. Sci. Paris 288 (1979), 679–681.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

@[expose] public section

open Equiv MeasureTheory ProbabilityTheory

open scoped NNReal Nat

namespace TopComb

/-- **Hoeffding's lemma for finite sums.** If the values of `g` on a finite nonempty set of `N`
elements differ by at most `C`, then the sum of `exp (l g)` is at most `N exp (l m + C² l² / 8)`,
where `m` is the mean of `g`. -/
theorem sum_exp_mul_le_of_abs_sub_le {S : Type*} [Fintype S] [Nonempty S] {g : S → ℝ} {C : ℝ}
    (hC : ∀ a b, |g a - g b| ≤ C) (l : ℝ) :
    ∑ a, Real.exp (l * g a) ≤
      Fintype.card S * Real.exp (l * ((∑ a, g a) / Fintype.card S) + C ^ 2 * l ^ 2 / 8) := by
  let _ : MeasurableSpace S := ⊤
  have hN : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hint : ∀ h : S → ℝ, ∫ a, h a ∂uniformOn (Set.univ : Set S) =
      (∑ a, h a) / Fintype.card S := fun h => by
    rw [← Finset.coe_univ, Finset.integral_uniformOn_finset, Finset.card_univ, smul_eq_mul,
      div_eq_inv_mul]
  have h := (uniformOn (Set.univ : Set S)).integral_exp_mul_sub_integral_le_of_abs_sub_le
    (measurable_of_countable g).aemeasurable hC l
  simp only [hint] at h
  rw [div_le_iff₀ hN] at h
  have h1 : ∀ a, Real.exp (l * g a) = Real.exp (l * ((∑ a, g a) / Fintype.card S)) *
      Real.exp (l * (g a - (∑ a, g a) / Fintype.card S)) := fun a => by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans (le_of_eq ?_)
  rw [show (C / 2) ^ 2 * l ^ 2 / 2 = C ^ 2 * l ^ 2 / 8 by ring]
  ring

/-- Two values of a permutation change if it is composed with a transposition. -/
theorem hammingDist_swap_mul_le {n : ℕ} (p q : Fin n) (σ : Perm (Fin n)) :
    hammingDist σ ⇑(swap p q * σ) ≤ 2 := by
  refine (Finset.card_le_card (t := {σ⁻¹ p, σ⁻¹ q}) fun i hi => ?_).trans Finset.card_le_two
  have h1 : σ i ≠ swap p q (σ i) := (Finset.mem_filter.1 hi).2
  by_contra h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Perm.eq_inv_iff_eq] at h2
  exact h1 (swap_apply_of_ne_of_ne h2.1 h2.2).symm

/-- Multiplication by the transposition of `p` and `q` maps the permutations with the first value
`p` bijectively to those with the first value `q`. -/
private theorem exists_bijective_swap_mul {n : ℕ} (p q : Fin (n + 1)) :
    ∃ B : Perm (Fin n) → Perm (Fin n), Function.Bijective B ∧
      ∀ e, Perm.decomposeFin.symm (q, B e) = swap p q * Perm.decomposeFin.symm (p, e) := by
  let B : Perm (Fin n) → Perm (Fin n) := fun e =>
    (Perm.decomposeFin (swap p q * Perm.decomposeFin.symm (p, e))).2
  have hB : ∀ e, Perm.decomposeFin.symm (q, B e) = swap p q * Perm.decomposeFin.symm (p, e) := by
    intro e
    have h1 : (Perm.decomposeFin (swap p q * Perm.decomposeFin.symm (p, e))).1 = q := by
      have h2 := Perm.decomposeFin_symm_apply_zero
        (Perm.decomposeFin (swap p q * Perm.decomposeFin.symm (p, e))).1
        (Perm.decomposeFin (swap p q * Perm.decomposeFin.symm (p, e))).2
      rw [Prod.mk.eta, symm_apply_apply, Perm.mul_apply, Perm.decomposeFin_symm_apply_zero,
        swap_apply_left] at h2
      exact h2.symm
    rw [Equiv.symm_apply_eq]
    exact Prod.ext h1.symm rfl
  refine ⟨B, Finite.injective_iff_bijective.1 fun e e' h => ?_, hB⟩
  have h1 : swap p q * Perm.decomposeFin.symm (p, e) =
      swap p q * Perm.decomposeFin.symm (p, e') := by rw [← hB e, h, hB e']
  exact (Prod.ext_iff.1 (Perm.decomposeFin.symm.injective (mul_left_cancel h1))).2

/-- **Exponential sums over permutations.** If `|f σ - f τ|` is at most the number of the elements
on which the permutations `σ` and `τ` differ, then `∑ exp (l f σ) ≤ n! exp (l m + n l² / 2)`, where
`m` is the mean of `f`. -/
theorem sum_exp_mul_perm_le {n : ℕ} {f : Perm (Fin n) → ℝ}
    (hf : ∀ σ τ, |f σ - f τ| ≤ hammingDist σ τ) (l : ℝ) :
    ∑ σ, Real.exp (l * f σ) ≤ n ! * Real.exp (l * ((∑ σ, f σ) / n !) + n * l ^ 2 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    set F : Fin (n + 1) → Perm (Fin n) → ℝ := fun p e => f (Perm.decomposeFin.symm (p, e)) with hF
    have hsum : ∀ h : Perm (Fin (n + 1)) → ℝ,
        ∑ σ, h σ = ∑ p, ∑ e, h (Perm.decomposeFin.symm (p, e)) := fun h => by
      rw [← Fintype.sum_prod_type']
      exact (Equiv.sum_comp Perm.decomposeFin.symm h).symm
    -- the functions for a fixed first value
    have hFL : ∀ p e e', |F p e - F p e'| ≤ hammingDist e e' := fun p e e' => by
      refine (hf _ _).trans ?_
      have h1 : hammingDist (Perm.decomposeFin.symm (p, e)) (Perm.decomposeFin.symm (p, e')) ≤
          hammingDist e e' := by
        rw [hammingDist, hammingDist, ← Finset.card_map (Fin.succEmb n)]
        refine Finset.card_le_card fun i hi => ?_
        have h2 := (Finset.mem_filter.1 hi).2
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp at h2
        · refine Finset.mem_map.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h3 => h2 ?_⟩, rfl⟩
          rw [Perm.decomposeFin_symm_apply_succ, Perm.decomposeFin_symm_apply_succ, h3]
      exact_mod_cast h1
    set g : Fin (n + 1) → ℝ := fun p => (∑ e, F p e) / n ! with hg
    -- the means for two first values
    have hgC : ∀ p q, |g p - g q| ≤ 2 := by
      intro p q
      obtain ⟨B, hbij, hB⟩ := exists_bijective_swap_mul p q
      have h1 : ∑ e, F q e = ∑ e, F q (B e) :=
        (hbij.sum_comp (F q)).symm
      have h2 : |∑ e, F p e - ∑ e, F q e| ≤ n ! * 2 := by
        rw [h1, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun e _ => ?_).trans (le_of_eq ?_)
        · refine (hf _ _).trans ?_
          have h3 := hammingDist_swap_mul_le p q (Perm.decomposeFin.symm (p, e))
          rw [← hB e] at h3
          exact_mod_cast h3
        · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [hg, ← sub_div, abs_div, abs_of_pos hfac, div_le_iff₀ hfac]
      linarith
    rw [hsum]
    refine (Finset.sum_le_sum fun p _ => ih (hFL p)).trans ?_
    have h1 : ∀ p, (n ! : ℝ) * Real.exp (l * ((∑ e, F p e) / n !) + n * l ^ 2 / 2) =
        n ! * Real.exp (n * l ^ 2 / 2) * Real.exp (l * g p) := fun p => by
      rw [Real.exp_add]
      ring
    rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_exp_mul_le_of_abs_sub_le hgC l)
      (by positivity)).trans (le_of_eq ?_)
    have h2 : (∑ p, g p) / (n + 1 : ℕ) = (∑ σ, f σ) / (n + 1)! := by
      rw [hsum, hg, ← Finset.sum_div, div_div, Nat.factorial_succ]
      push_cast
      rw [mul_comm (n ! : ℝ)]
    rw [Fintype.card_fin, h2]
    calc _ = ((n + 1 : ℕ) * n ! : ℝ) * (Real.exp (n * l ^ 2 / 2) *
          Real.exp (l * ((∑ σ, f σ) / (n + 1)!) + 2 ^ 2 * l ^ 2 / 8)) := by ring
      _ = _ := by
          rw [← Real.exp_add, Nat.factorial_succ]
          push_cast
          congr 2
          ring

/-- **Lipschitz functions of a random permutation.** If `|f σ - f τ|` is at most the number of the
elements on which `σ` and `τ` differ, then `f` is sub-Gaussian around its mean with the constant `n`
for the uniform probability measure on the permutations of `n` elements. -/
theorem hasSubgaussianMGF_uniformOn_perm {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] {f : Perm (Fin n) → ℝ}
    (hf : ∀ σ τ, |f σ - f τ| ≤ hammingDist σ τ) :
    HasSubgaussianMGF (fun σ => f σ - (∑ τ, f τ) / n !) n (uniformOn Set.univ) := by
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  refine ⟨fun l => .of_finite, fun l => ?_⟩
  rw [mgf, ← Finset.coe_univ, Finset.integral_uniformOn_finset, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul, inv_mul_le_iff₀ hfac]
  have h1 : ∀ σ, Real.exp (l * (f σ - (∑ τ, f τ) / n !)) =
      Real.exp (-(l * ((∑ τ, f τ) / n !))) * Real.exp (l * f σ) := fun σ => by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_mul_perm_le hf l) (Real.exp_nonneg _)).trans
    (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_neg]
  push_cast
  field_simp

/-- The uniform measure of a set of permutations. -/
private theorem uniformOn_real_perm {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (S : Finset (Perm (Fin n))) :
    (uniformOn (Set.univ : Set (Perm (Fin n)))).real S = S.card / n ! := by
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_perm, Fintype.card_fin]

/-- **The upper tail around the mean.** If `|f σ - f τ|` is at most the number of the elements on
which `σ` and `τ` differ, then `f σ ≥ m + t` for at most `exp (-t² / (2 n)) n!` permutations, where
`m` is the mean of `f`. -/
theorem card_perm_add_le {n : ℕ} {f : Perm (Fin n) → ℝ}
    (hf : ∀ σ τ, |f σ - f τ| ≤ hammingDist σ τ) {t : ℝ} (ht : 0 ≤ t) :
    (({σ | (∑ τ, f τ) / n ! + t ≤ f σ} : Finset (Perm (Fin n))).card : ℝ) ≤
      Real.exp (-t ^ 2 / (2 * n)) * n ! := by
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have h := (hasSubgaussianMGF_uniformOn_perm hf).measure_ge_le ht
  have h1 : {σ : Perm (Fin n) | t ≤ f σ - (∑ τ, f τ) / n !} =
      (({σ | (∑ τ, f τ) / n ! + t ≤ f σ} : Finset (Perm (Fin n))) : Set (Perm (Fin n))) := by
    ext σ
    simp [le_sub_iff_add_le']
  rwa [h1, uniformOn_real_perm, div_le_iff₀ hfac] at h

/-- **Concentration for permutations** (J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2).
Let `A` contain at least half of the permutations of `n` elements. The number of the permutations
that differ from every member of `A` in more than `t ≥ 0` places is at most
`exp (-t² / (8 n)) n!`. -/
theorem card_perm_hammingDist_le {n : ℕ} {A : Finset (Perm (Fin n))} (hA : n ! ≤ 2 * A.card) {t : ℝ}
    (ht : 0 ≤ t) :
    (({σ | ∀ a ∈ A, t < hammingDist σ a} : Finset (Perm (Fin n))).card : ℝ) ≤
      Real.exp (-t ^ 2 / (8 * n)) * n ! := by
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hne : (A : Set (Perm (Fin n))).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos]
    have := n.factorial_pos
    omega
  obtain ⟨s, hs0, hsL, hst⟩ := exists_distance_function
    (fun σ τ : Perm (Fin n) => hammingDist σ τ) (fun σ => hammingDist_self _)
    (fun σ τ => hammingDist_comm _ _) (fun σ τ ρ => hammingDist_triangle _ _ _) hne
  have h1 := measureReal_pos_le_of_hasSubgaussianMGF (hasSubgaussianMGF_uniformOn_perm hsL) (by
    refine le_trans ?_ (measureReal_mono (s₁ := (A : Set (Perm (Fin n)))) fun a ha => (hs0 a ha).le)
    rw [uniformOn_real_perm, div_le_div_iff₀ two_pos hfac, one_mul, mul_comm]
    exact_mod_cast hA) ht
  have h2 : (({σ | ∀ a ∈ A, t < hammingDist σ a} : Finset (Perm (Fin n))) :
      Set (Perm (Fin n))) ⊆ {σ | t < s σ} := fun σ hσ =>
    hst σ t (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2
  have h3 := (measureReal_mono h2).trans h1
  rwa [uniformOn_real_perm, div_le_iff₀ hfac] at h3

end TopComb
