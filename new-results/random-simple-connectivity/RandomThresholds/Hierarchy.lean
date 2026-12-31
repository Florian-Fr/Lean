import RandomThresholds.Probability

/-!
# Positive-surplus rooted hierarchy majorant

The recurrence used for adaptively constructed merger classes is a finite weighted count
of ordered child tuples. This file proves the generating-product and uniform majorant
steps. The combinatorial injection encoding an actual near-surface witness by a marked
planar map remains a separate input.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology
open scoped BigOperators
namespace RandomThresholds

/-- Truncated rooted weighted candidate series, with sizes 1 through J. -/
def rootSeries (a : ℕ → ℝ) (z : ℝ) (J : ℕ) : ℝ :=
  ∑ i : Fin J, a (i.val+1) * z^(i.val+1)

/-- Size of an ordered tuple of q nonempty children, all of size at most J. -/
def childrenSize {J q : ℕ} (t : Fin q → Fin J) : ℕ :=
  ∑ i, ((t i).val+1)

/-- The coefficient counting ordered child tuples of exactly s labels. -/
def childrenCoeff (a : ℕ → ℝ) (J q s : ℕ) : ℝ :=
  ∑ t : Fin q → Fin J, if childrenSize t = s then ∏ i, a ((t i).val+1) else 0

theorem rootSeries_zero (a : ℕ → ℝ) (z : ℝ) : rootSeries a z 0 = 0 := by
  simp [rootSeries]

/-- Exact finite generating-product identity, with no independent factor ordering labels. -/
theorem child_tuple_generating_product (a : ℕ → ℝ) (z : ℝ) (J q : ℕ) :
    rootSeries a z J ^ q =
      ∑ t : Fin q → Fin J, (∏ i, a ((t i).val+1)) * z^(childrenSize t) := by
  rw [rootSeries, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [childrenSize, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]

/-- The sum over any truncated list of parent sizes is bounded by the full generating
product. Dropping invalid or intersecting tuples can only lower the nonnegative count. -/
theorem child_coeff_weighted_bound (a : ℕ → ℝ) {z : ℝ}
    (ha : ∀ s, 0 ≤ a s) (hz : 0 ≤ z) (J q L : ℕ) :
    ∑ s ∈ range L, childrenCoeff a J q s * z^s ≤ rootSeries a z J ^ q := by
  classical
  rw [child_tuple_generating_product]
  simp only [childrenCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  let w := ∏ i, a ((t i).val+1)
  have hw : 0 ≤ w := Finset.prod_nonneg fun _ _ => ha _
  calc
    (∑ s ∈ range L, (if childrenSize t = s then w else 0) * z^s)
        = ∑ s ∈ range L, if childrenSize t = s then w*z^s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    _ ≤ _ := by
      simp only [Finset.sum_ite_eq]
      split_ifs
      · rfl
      · exact mul_nonneg hw (pow_nonneg hz _)

/-- Recursive upper bound for a truncated generating sum. This is the induction
step appearing after summing the nonnegative coefficient recurrence over sizes. -/
theorem rooted_series_majorant {A : ℕ → ℝ} {z τ δ lam : ℝ} (M : ℕ)
    (hA0 : A 0 = 0) (hA : ∀ J, 0 ≤ A J)
    (hz : 0 ≤ z) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hlam1 : lam*(z+τ) < 1)
    (hsmall : δ/(1-lam*(z+τ)) ≤ τ)
    (hrec : ∀ J, A (J+1) ≤ z + δ * ∑ i ∈ range M, (lam*A J)^(2+i)) :
    ∀ J, A J ≤ z+τ := by
  intro J
  induction J with
  | zero => rw [hA0]; linarith
  | succ J ih =>
    have hl0 : 0 ≤ lam*A J := mul_nonneg hlam (hA J)
    have hl : lam*A J ≤ lam*(z+τ) := mul_le_mul_of_nonneg_left ih hlam
    have hl1 : lam*A J < 1 := hl.trans_lt hlam1
    have hbound : ∑ i ∈ range M, (lam*A J)^(2+i) ≤ 1/(1-lam*(z+τ)) := by
      refine (geom_tail_bound hl0 hl1 M 2).trans ?_
      calc
        _ ≤ 1/(1-lam*A J) := div_le_div_of_nonneg_right (pow_le_one₀ hl0 hl1.le) (by linarith)
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left zero_le_one (by linarith)
          linarith
    refine (hrec J).trans ?_
    calc
      _ ≤ z + δ * (1/(1-lam*(z+τ))) := add_le_add (le_refl z) (mul_le_mul_of_nonneg_left hbound hδ)
      _ = z + δ/(1-lam*(z+τ)) := by ring
      _ ≤ _ := add_le_add (le_refl z) hsmall

/-- Quantitative version: after induction supplies the fixed bound, every nonzero
truncation is within O(δ) of the singleton contribution. -/
theorem rooted_series_majorant_error {A : ℕ → ℝ} {z τ δ lam : ℝ} (M : ℕ)
    (hA : ∀ J, 0 ≤ A J) (hbound : ∀ J, A J ≤ z+τ)
    (hδ : 0 ≤ δ) (hlam : 0 ≤ lam) (hlam1 : lam*(z+τ) < 1)
    (hrec : ∀ J, A (J+1) ≤ z + δ * ∑ i ∈ range M, (lam*A J)^(2+i))
    (J : ℕ) :
    A (J+1) ≤ z + δ/(1-lam*(z+τ)) := by
  have hl0 : 0 ≤ lam*A J := mul_nonneg hlam (hA J)
  have hl : lam*A J ≤ lam*(z+τ) := mul_le_mul_of_nonneg_left (hbound J) hlam
  have hl1 : lam*A J < 1 := hl.trans_lt hlam1
  have hbound' : ∑ i ∈ range M, (lam*A J)^(2+i) ≤ 1/(1-lam*(z+τ)) := by
    refine (geom_tail_bound hl0 hl1 M 2).trans ?_
    calc
      _ ≤ 1/(1-lam*A J) := div_le_div_of_nonneg_right (pow_le_one₀ hl0 hl1.le) (by linarith)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left zero_le_one (by linarith)
        linarith
  calc
    _ ≤ z + δ * ∑ i ∈ range M, (lam*A J)^(2+i) := hrec J
    _ ≤ z + δ*(1/(1-lam*(z+τ))) := add_le_add (le_refl z) (mul_le_mul_of_nonneg_left hbound' hδ)
    _ = _ := by ring


theorem childrenCoeff_nonneg (a : ℕ → ℝ) (ha : ∀ s, 0 ≤ a s) (J q s : ℕ) :
    0 ≤ childrenCoeff a J q s := by
  unfold childrenCoeff
  refine Finset.sum_nonneg fun t _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => ha _
  · exact le_refl 0

theorem rootSeries_nonneg (a : ℕ → ℝ) {z : ℝ} (ha : ∀ s, 0 ≤ a s) (hz : 0 ≤ z) (J : ℕ) :
    0 ≤ rootSeries a z J := by
  unfold rootSeries
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha _) (pow_nonneg hz _)

/-- The per-size hierarchy recurrence implies the aggregate generating recurrence,
including the coefficient convolution and truncation (sizes 1 through J+1).
The multiplier δ is the uniform bound on C*s times the positive-surplus penalty. -/
theorem coefficient_rec_implies_series_rec (a : ℕ → ℝ)
    {z δ lam : ℝ} (J M : ℕ)
    (ha : ∀ s, 0 ≤ a s) (h1 : a 1 = 1) (hz : 0 ≤ z)
    (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hrec : ∀ i < J, a (i+2) ≤
      δ * ∑ q ∈ range M, lam^(2+q) * childrenCoeff a J (2+q) (i+2)) :
    rootSeries a z (J+1) ≤ z + δ * ∑ q ∈ range M, (lam*rootSeries a z J)^(2+q) := by
  have htail : ∀ q : ℕ, (∑ i ∈ range J, childrenCoeff a J q (i+2) * z^(i+2)) ≤
      rootSeries a z J ^ q := by
    intro q
    refine le_trans ?_ (child_coeff_weighted_bound a ha hz J q (2+J))
    rw [Finset.sum_range_add]
    simp_rw [Nat.add_comm 2]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun s _ =>
      mul_nonneg (childrenCoeff_nonneg a ha J q s) (pow_nonneg hz s))
  rw [rootSeries, Fin.sum_univ_eq_sum_range (fun i : ℕ => a (i+1)*z^(i+1)), Finset.sum_range_succ']
  simp only [zero_add, h1, pow_one, one_mul]
  have hi : ∀ i ∈ range J, a (i+1+1)*z^(i+1+1) ≤
      (δ * ∑ q ∈ range M, lam^(2+q)*childrenCoeff a J (2+q) (i+2))*z^(i+2) := by
    intro i hi
    simpa only [Nat.add_assoc] using mul_le_mul_of_nonneg_right (hrec i (mem_range.mp hi))
      (pow_nonneg hz (i+2))
  have hh := Finset.sum_le_sum hi
  calc
    _ ≤ (∑ i ∈ range J, (δ * ∑ q ∈ range M, lam^(2+q)*childrenCoeff a J (2+q) (i+2))*z^(i+2)) + z :=
      add_le_add hh (le_refl z)
    _ = z + δ * ∑ q ∈ range M, lam^(2+q) *
        ∑ i ∈ range J, childrenCoeff a J (2+q) (i+2)*z^(i+2) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [add_comm]
      congr 1
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine add_le_add (le_refl z) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) hδ)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (htail (2+q)) (pow_nonneg hlam _)

/-- Finite (rather than global) majorant: only the smaller-than-cutoff candidate
coefficients are needed, and the recurrence is never invoked for an oversized parent. -/
theorem rooted_series_majorant_upto {A : ℕ → ℝ} {z τ δ lam : ℝ} (M L : ℕ)
    (hA0 : A 0 = 0) (hA : ∀ J, 0 ≤ A J)
    (hz : 0 ≤ z) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hlam1 : lam*(z+τ) < 1)
    (hsmall : δ/(1-lam*(z+τ)) ≤ τ)
    (hrec : ∀ J < L, A (J+1) ≤ z + δ * ∑ i ∈ range M, (lam*A J)^(2+i)) :
    ∀ J ≤ L, A J ≤ z+τ := by
  intro J
  induction J with
  | zero =>
    intro _
    rw [hA0]
    linarith
  | succ J ih =>
    intro hJL
    have hprev := ih (by omega)
    have hl0 : 0 ≤ lam*A J := mul_nonneg hlam (hA J)
    have hl : lam*A J ≤ lam*(z+τ) := mul_le_mul_of_nonneg_left hprev hlam
    have hl1 : lam*A J < 1 := hl.trans_lt hlam1
    have hbound : ∑ i ∈ range M, (lam*A J)^(2+i) ≤ 1/(1-lam*(z+τ)) := by
      refine (geom_tail_bound hl0 hl1 M 2).trans ?_
      calc
        _ ≤ 1/(1-lam*A J) := div_le_div_of_nonneg_right (pow_le_one₀ hl0 hl1.le) (by linarith)
        _ ≤ _ := by
          apply div_le_div_of_nonneg_left zero_le_one (by linarith)
          linarith
    calc
      _ ≤ z + δ * ∑ i ∈ range M, (lam*A J)^(2+i) := hrec J (by omega)
      _ ≤ z + δ*(1/(1-lam*(z+τ))) :=
        add_le_add (le_refl z) (mul_le_mul_of_nonneg_left hbound hδ)
      _ = z + δ/(1-lam*(z+τ)) := by ring
      _ ≤ _ := add_le_add (le_refl z) hsmall

/-- Finite upper bound on the first oversized parent count, before passing to
the large-n limit. Parent size is weighted by z^s, with z>1. -/
theorem first_oversized_tail_bound {w : ℕ → ℝ} {z C : ℝ} (L K : ℕ)
    (hz : 1 ≤ z) (hw : ∀ s, 0 ≤ w s)
    (hweighted : ∑ j ∈ range K, w (L+j)*z^(L+j) ≤ C) :
    ∑ j ∈ range K, w (L+j) ≤ C / z^L := by
  apply (le_div_iff₀ (by positivity : 0 < z^L)).2
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (by omega)) (hw _)).trans hweighted


/-- A subcritical base permits evaluation at z>1 with fixed positive slack. -/
theorem exists_majorant_radius {lam : ℝ} (_h0 : 0 ≤ lam) (h1 : lam < 1) :
    ∃ z τ : ℝ, 1 < z ∧ 0 < τ ∧ lam*(z+τ) < 1 := by
  refine ⟨1+(1-lam)/4, (1-lam)/4, by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ 1-lam by linarith) (show 0 ≤ 1-lam by linarith)]

/-- The non-singleton unweighted mass is bounded by the excess of the rooted
generating series above its singleton term. -/
theorem nonsingleton_mass_le_series (a : ℕ → ℝ) {z : ℝ} (J : ℕ)
    (ha : ∀ s, 0 ≤ a s) (h1 : a 1 = 1) (hz : 1 ≤ z) :
    ∑ i ∈ range J, a (i+2) ≤ rootSeries a z (J+1)-z := by
  rw [rootSeries, Fin.sum_univ_eq_sum_range (fun i : ℕ => a (i+1)*z^(i+1)),
    Finset.sum_range_succ']
  simp only [zero_add, h1, pow_one, one_mul, add_sub_cancel_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show i+1+1 = i+2 by omega]
  exact le_mul_of_one_le_right (ha _) (one_le_pow₀ hz)

/-- Full finite rooted-hierarchy recurrence bound: valid for all smaller parents,
with the quantitative error independent of the size cutoff. -/
theorem rooted_coeff_mass_bound (a : ℕ → ℝ)
    {z τ δ lam : ℝ} (L M : ℕ)
    (ha : ∀ s, 0 ≤ a s) (h1 : a 1 = 1) (hz : 1 ≤ z)
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hlam1 : lam*(z+τ) < 1)
    (hsmall : δ/(1-lam*(z+τ)) ≤ τ)
    (hrec : ∀ J ≤ L, ∀ i < J, a (i+2) ≤
      δ * ∑ q ∈ range M, lam^(2+q)*childrenCoeff a J (2+q) (i+2)) :
    ∑ i ∈ range L, a (i+2) ≤ δ/(1-lam*(z+τ)) := by
  let A (J : ℕ) := rootSeries a z J
  have hA : ∀ J ≤ L, A (J+1) ≤ z+δ*∑ q ∈ range M, (lam*A J)^(2+q) :=
    fun J hJ => coefficient_rec_implies_series_rec a J M ha h1 (by linarith) hδ hlam (hrec J hJ)
  have hb : A L ≤ z+τ :=
    rooted_series_majorant_upto M L (rootSeries_zero a z)
      (rootSeries_nonneg a ha (by linarith)) (by linarith) hτ hδ hlam hlam1 hsmall
      (fun J hJ => hA J hJ.le) L le_rfl
  have hl0 : 0 ≤ lam*A L := mul_nonneg hlam (rootSeries_nonneg a ha (by linarith) L)
  have hl : lam*A L ≤ lam*(z+τ) := mul_le_mul_of_nonneg_left hb hlam
  have hl1 : lam*A L < 1 := hl.trans_lt hlam1
  have hg : ∑ i ∈ range M, (lam*A L)^(2+i) ≤ 1/(1-lam*(z+τ)) := by
    refine (geom_tail_bound hl0 hl1 M 2).trans ?_
    calc
      _ ≤ 1/(1-lam*A L) := div_le_div_of_nonneg_right (pow_le_one₀ hl0 hl1.le) (by linarith)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left zero_le_one (by linarith)
        linarith
  have hfin : A (L+1) ≤ z + δ/(1-lam*(z+τ)) := by
    calc
      _ ≤ z+δ*∑ q ∈ range M, (lam*A L)^(2+q) := hA L le_rfl
      _ ≤ z+δ*(1/(1-lam*(z+τ))) :=
        add_le_add (le_refl z) (mul_le_mul_of_nonneg_left hg hδ)
      _ = _ := by ring
  have hm := nonsingleton_mass_le_series a L ha h1 hz
  dsimp [A] at hfin
  linarith

/-- The expected fraction of labels belonging to any non-singleton small
candidate tends to zero, from the finite positive-surplus recurrence.
The cutoff functions can be arbitrary and no recurrence for an oversized
parent is assumed. -/
theorem rooted_coeff_mass_vanish {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam < 1)
    (a : ℕ → ℕ → ℝ) (δ : ℕ → ℝ) (L M : ℕ → ℕ)
    (ha : ∀ n s, 0 ≤ a n s) (h1 : ∀ n, a n 1 = 1)
    (hδ0 : ∀ᶠ n in atTop, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ᶠ n in atTop, ∀ J ≤ L n, ∀ i < J, a n (i+2) ≤
      δ n * ∑ q ∈ range (M n), lam^(2+q)*childrenCoeff (a n) J (2+q) (i+2)) :
    Tendsto (fun n => ∑ i ∈ range (L n), a n (i+2)) atTop (𝓝 0) := by
  obtain ⟨z,τ,hz,hτ,hl⟩ := exists_majorant_radius hlam hlam1
  have hp : 0 < 1-lam*(z+τ) := by linarith
  have herr : Tendsto (fun n => δ n/(1-lam*(z+τ))) atTop (𝓝 0) := by
    simpa using hδ.div_const (1-lam*(z+τ))
  have hsmall : ∀ᶠ n in atTop, δ n/(1-lam*(z+τ)) ≤ τ := herr.eventually (ge_mem_nhds hτ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => ha n _) ?_
  filter_upwards [hδ0,hrec,hsmall] with n hd hr hs
  exact rooted_coeff_mass_bound (a n) (L n) (M n) (ha n) (h1 n) hz.le hτ.le hd hlam hl hs hr

end RandomThresholds
