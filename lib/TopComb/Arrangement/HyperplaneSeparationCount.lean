module

public import TopComb.Arrangement.HyperplaneRealization
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The number of separations of a point configuration by hyperplanes

A configuration of `n` points in `ℝ ^ d` has at most `2 ∑_{i ≤ d} C(n - 1, i)` partitions into two
parts by hyperplanes that contain none of the points. No general position is needed. The proof is
the Sauer–Shelah lemma for the separations with a fixed point on the negative side; these do not
shatter `d + 1` points, by Radon's theorem.

## Main results

* `separations x`: the separations of the configuration `x`, as Boolean words.
* `card_separations_le`: the bound for their number.
* `sum_choose_le_exp_binEntropy`: the sum of the first binomial coefficients is at most
  `exp (n H (p))` with the entropy function `H`.

## References

* L. Schläfli, *Theorie der vielfachen Kontinuität*, Denkschr. Schweiz. naturf. Ges. 38 (1901).
* T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
  applications in pattern recognition*, IEEE Trans. Electronic Computers 14 (1965), 326–334.
-/

@[expose] public section

open Finset Real

namespace TopComb

variable {n d : ℕ}

/-- The word `u` is the partition of the configuration `x` by a hyperplane that contains none of the
points. -/
def IsSeparation (x : Fin n → Fin d → ℝ) (u : Fin n → Bool) : Prop :=
  ∃ (a : Fin d → ℝ) (b : ℝ), ∀ j,
    (u j = true → 0 < a ⬝ᵥ x j + b) ∧ (u j = false → a ⬝ᵥ x j + b < 0)

/-- The separations of a configuration by hyperplanes. -/
noncomputable def separations (x : Fin n → Fin d → ℝ) : Finset (Fin n → Bool) :=
  haveI := Classical.decPred (IsSeparation x)
  univ.filter (IsSeparation x)

theorem mem_separations {x : Fin n → Fin d → ℝ} {u : Fin n → Bool} :
    u ∈ separations x ↔ IsSeparation x u := by
  simp [separations]

theorem IsSeparation.not {x : Fin n → Fin d → ℝ} {u : Fin n → Bool} (h : IsSeparation x u) :
    IsSeparation x fun j => !u j := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨-a, -b, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have := (h j).2 (by simpa using hj)
    rw [neg_dotProduct]
    linarith
  · have := (h j).1 (by simpa using hj)
    rw [neg_dotProduct]
    linarith

/-- An affine dependence of `d + 2` points, one of them fixed. -/
theorem exists_affine_dependence (y : Fin d → ℝ) {κ : Type*} [Fintype κ] (x : κ → Fin d → ℝ)
    (hκ : Fintype.card κ = d + 1) :
    ∃ (c₀ : ℝ) (c : κ → ℝ), c₀ ≤ 0 ∧ (c₀ ≠ 0 ∨ ∃ i, c i ≠ 0) ∧ c₀ + ∑ i, c i = 0 ∧
      c₀ • y + ∑ i, c i • x i = 0 := by
  let v : Option κ → ℝ × (Fin d → ℝ) := fun o => o.elim (1, y) fun i => (1, x i)
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_option, hκ, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hv
  -- a dependence with nonpositive coefficient of the fixed point
  obtain ⟨g', hg0, hg', i', hi'⟩ : ∃ g' : Option κ → ℝ, g' none ≤ 0 ∧ ∑ o, g' o • v o = 0 ∧
      ∃ i, g' i ≠ 0 := by
    rcases le_total (g none) 0 with h | h
    · exact ⟨g, h, hg, i, hi⟩
    · refine ⟨-g, by simpa using h, ?_, i, neg_ne_zero.2 hi⟩
      simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, hg, neg_zero]
  rw [Fintype.sum_option] at hg'
  have h1 := congrArg Prod.fst hg'
  have h2 := congrArg Prod.snd hg'
  simp only [v, Option.elim, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨g' none, fun i => g' (some i), hg0, ?_, h1, h2⟩
  cases i' with
  | none => exact Or.inl hi'
  | some i' => exact Or.inr ⟨i', hi'⟩

/-- **The number of separations by hyperplanes**: at most `2 ∑_{i ≤ d} C(n - 1, i)` partitions of
`n` points in `ℝ ^ d` are given by hyperplanes that contain none of the points. -/
theorem card_separations_le (x : Fin n → Fin d → ℝ) (hn : 0 < n) :
    (separations x).card ≤ 2 * ∑ i ∈ range (d + 1), (n - 1).choose i := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- the separations with the point `0` on the negative side
  let Q := (separations x).filter fun u => u 0 = false
  let φ : (Fin (k + 1) → Bool) → Finset (Fin k) := fun u => univ.filter fun i => u i.succ = true
  have hφ : Set.InjOn φ Q := fun u hu u' hu' h => by
    have h0 := (mem_filter.1 hu).2
    have h0' := (mem_filter.1 hu').2
    funext j
    refine Fin.cases (h0.trans h0'.symm) (fun i => ?_) j
    have h1 : i ∈ φ u ↔ i ∈ φ u' := by rw [h]
    simp only [φ, mem_filter, mem_univ, true_and] at h1
    exact Bool.eq_iff_iff.2 h1
  have hvc : (Q.image φ).vcDim ≤ d := by
    refine Finset.sup_le fun s hs => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨s', hs's, hs'⟩ := exists_subset_card_eq (show d + 1 ≤ s.card from hcon)
    have hsh : (Q.image φ).Shatters s' := (mem_shatterer.1 hs).mono_right hs's
    obtain ⟨c₀, c, hc₀, hc, hsum, hdep⟩ := exists_affine_dependence (x 0)
      (fun i : s' => x i.1.succ) (by rw [Fintype.card_coe, hs'])
    obtain ⟨u, hu, hut⟩ := hsh (t := s'.filter fun i => ∃ h : i ∈ s', 0 < c ⟨i, h⟩)
      (filter_subset _ _)
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    obtain ⟨a, b, hab⟩ := mem_separations.1 (mem_filter.1 hw).1
    have h0 : a ⬝ᵥ x 0 + b < 0 := (hab 0).2 (mem_filter.1 hw).2
    have hi : ∀ i : s', 0 ≤ c i * (a ⬝ᵥ x i.1.succ + b) ∧
        (c i ≠ 0 → 0 < c i * (a ⬝ᵥ x i.1.succ + b)) := fun i => by
      have h1 : i.1 ∈ s' ∩ φ w ↔ i.1 ∈ s'.filter fun i => ∃ h : i ∈ s', 0 < c ⟨i, h⟩ := by rw [hut]
      have h2 : w i.1.succ = true ↔ 0 < c i := by
        simpa [φ, i.2] using h1
      rcases lt_trichotomy (c i) 0 with h3 | h3 | h3
      · have h4 := mul_pos_of_neg_of_neg h3 ((hab i.1.succ).2 (by
          rw [Bool.eq_false_iff]
          exact fun h5 => lt_asymm h3 (h2.1 h5)))
        exact ⟨h4.le, fun _ => h4⟩
      · simp [h3]
      · have h4 := mul_pos h3 ((hab i.1.succ).1 (h2.2 h3))
        exact ⟨h4.le, fun _ => h4⟩
    have hzero : c₀ * (a ⬝ᵥ x 0 + b) + ∑ i, c i * (a ⬝ᵥ x i.1.succ + b) = 0 := by
      have h1 := congrArg (fun z => a ⬝ᵥ z) hdep
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, dotProduct_zero,
        smul_eq_mul] at h1
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      linear_combination h1 + b * hsum
    have h2 : 0 ≤ c₀ * (a ⬝ᵥ x 0 + b) := mul_nonneg_of_nonpos_of_nonpos hc₀ h0.le
    have h3 : 0 ≤ ∑ i, c i * (a ⬝ᵥ x i.1.succ + b) := sum_nonneg fun i _ => (hi i).1
    rcases hc with hc | ⟨i, hc⟩
    · have := mul_pos_of_neg_of_neg (lt_of_le_of_ne hc₀ hc) h0
      linarith
    · have := sum_pos' (fun i _ => (hi i).1) ⟨i, mem_univ i, (hi i).2 hc⟩
      linarith
  have hQ : Q.card ≤ ∑ i ∈ range (d + 1), k.choose i := by
    rw [← card_image_of_injOn hφ]
    refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
    rw [Fintype.card_fin]
    exact sum_le_sum_of_subset fun i hi =>
      mem_range.2 (Nat.lt_succ_of_le ((mem_Iic.1 hi).trans hvc))
  -- the other separations are the complements
  have hQ' : ((separations x).filter fun u => ¬ u 0 = false).card ≤ Q.card := by
    refine card_le_card_of_injOn (fun u j => !u j) (fun u hu => ?_) fun u _ u' _ h => ?_
    · have h1 := mem_filter.1 hu
      refine mem_filter.2 ⟨mem_separations.2 (mem_separations.1 h1.1).not, ?_⟩
      simpa using h1.2
    · funext j
      simpa using congrFun h j
  have h1 := card_filter_add_card_filter_not (s := separations x) (fun u => u 0 = false)
  change Q.card + _ = _ at h1
  rw [Nat.add_sub_cancel]
  omega

/-- **The entropy bound** for the sum of the binomial coefficients `C(n, i)` with `i ≤ p n`, where
`p ≤ 1 / 2`. -/
theorem sum_choose_le_exp_binEntropy {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hd : (d : ℝ) ≤ p * n) :
    (∑ i ∈ range (d + 1), (n.choose i : ℝ)) ≤ exp (n * binEntropy p) := by
  have hdn : d ≤ n := by
    have h1 : (d : ℝ) ≤ n := hd.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith))
    exact_mod_cast h1
  have hq0 : 0 < 1 - p := by linarith
  have h1 : ∀ i ∈ range (d + 1), exp (-(n * binEntropy p)) ≤ p ^ i * (1 - p) ^ (n - i) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hi' : (i : ℝ) ≤ p * n := (Nat.cast_le.2 hid).trans hd
    have h3 : p ^ i = exp (i * log p) := by rw [exp_nat_mul, exp_log hp0]
    have h4 : (1 - p) ^ (n - i) = exp ((n - i : ℕ) * log (1 - p)) := by
      rw [exp_nat_mul, exp_log hq0]
    rw [h3, h4, ← exp_add]
    refine exp_le_exp.2 ?_
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog,
      Nat.cast_sub (hid.trans hdn)]
    have h2 : log p ≤ log (1 - p) := log_le_log hp0 (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hi') (sub_nonneg.2 h2)]
  have h2 : (∑ i ∈ range (d + 1), (n.choose i : ℝ)) * exp (-(n * binEntropy p)) ≤ 1 := by
    rw [sum_mul]
    calc _ ≤ ∑ i ∈ range (d + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h1 i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _))
      _ = (p + (1 - p)) ^ n := by
          rw [add_pow]
          exact sum_congr rfl fun i _ => by ring
      _ = 1 := by norm_num
  rwa [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h2

end TopComb
