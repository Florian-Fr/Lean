import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The Fusy separator-chain factor: algebra, calculus, and finite-chain counts.
The enumerative identification of the classical generating function with rooted
triangulations remains a separate literature input. -/
open scoped BigOperators Topology
open Filter

namespace RandomThresholds.Pruning

noncomputable def fuseZ (a : ℝ) : ℝ := a / (1+a)^3

noncomputable def fuseC (a : ℝ) : ℝ :=
  fuseZ a * (1+a-a^2) / (1+fuseZ a * (1+a-a^2))

noncomputable def chainD (a : ℝ) : ℝ :=
  a * (3+9*a+7*a^2) / (1+2*a)^3

theorem fuseZ_relation (a : ℝ) (ha : 0 ≤ a) :
    a = fuseZ a * (1+a)^3 := by
  unfold fuseZ
  have h : (1+a)^3 ≠ 0 := by positivity
  field_simp

theorem fuseC_simplify (a : ℝ) (ha : 0 ≤ a) :
    fuseC a = a*(1+a-a^2)/(1+2*a)^2 := by
  have h₁ : (1+a) ≠ 0 := by positivity
  have h₂ : (1+2*a) ≠ 0 := by positivity
  have h₃ : 1+fuseZ a*(1+a-a^2) = (1+2*a)^2/(1+a)^3 := by
    unfold fuseZ
    field_simp
    ring
  unfold fuseC
  rw [h₃]
  unfold fuseZ
  field_simp

theorem fuseZ_hasDerivAt (a : ℝ) (ha : 0 ≤ a) :
    HasDerivAt fuseZ ((1-2*a)/(1+a)^4) a := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id a
  have hlin : HasDerivAt (fun x : ℝ => 1+x) 1 a := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const a (1:ℝ)) hi
  have hp : HasDerivAt (fun x : ℝ => (1+x)^3) (3*(1+a)^2) a := by
    simpa using hlin.fun_pow 3
  have h := hi.div hp (by positivity : (1+a)^3 ≠ 0)
  unfold fuseZ
  convert h using 1
  field_simp
  ring

theorem fuseCSimple_hasDerivAt (a : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun x : ℝ => x*(1+x-x^2)/(1+2*x)^2)
      ((1-2*a)*(1+a)^2/(1+2*a)^3) a := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id a
  have hlin : HasDerivAt (fun x : ℝ => 1+x) 1 a := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const a (1:ℝ)) hi
  have hpoly : HasDerivAt (fun x : ℝ => 1+x-x^2) (1-2*a) a := by
    simpa using HasDerivAt.fun_sub hlin (hi.fun_pow 2)
  have hnum := hi.mul hpoly
  have hlin₂ : HasDerivAt (fun x : ℝ => 1+2*x) 2 a := by
    simpa using HasDerivAt.fun_add (hasDerivAt_const a (1:ℝ)) (hi.const_mul 2)
  have hden : HasDerivAt (fun x : ℝ => (1+2*x)^2) (4*(1+2*a)) a := by
    convert hlin₂.fun_pow 2 using 1; ring
  have h := hnum.div hden (by positivity : (1+2*a)^2 ≠ 0)
  convert h using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- This is the exact C + 2 z C' factor, using parameter derivatives. -/
theorem chainD_from_parameter_derivatives (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1/2) :
    fuseC a + 2 * fuseZ a *
      (((1-2*a)*(1+a)^2/(1+2*a)^3) / ((1-2*a)/(1+a)^4)) = chainD a := by
  have h₁ : (1+a) ≠ 0 := by positivity
  have h₂ : (1+2*a) ≠ 0 := by positivity
  have h₃ : (1-2*a) ≠ 0 := by linarith
  rw [fuseC_simplify a ha]
  have h₃' : (1-a*2) ≠ 0 := by linarith
  unfold fuseZ chainD
  field_simp [h₁, h₂, h₃, h₃']
  ring

theorem fuseZ_critical : fuseZ (1/2) = 4/27 := by norm_num [fuseZ]
theorem fuseC_critical : fuseC (1/2) = 5/32 := by norm_num [fuseC, fuseZ]
theorem chainD_critical : chainD (1/2) = 37/64 := by norm_num [chainD]

/-- The factor is uniformly subcritical throughout the positive branch. -/
theorem chainD_le_critical {a : ℝ} (ha : 0 ≤ a) (hmax : a ≤ 1/2) :
    chainD a ≤ 37/64 := by
  have hden : 0 < (1+2*a)^3 := by positivity
  unfold chainD
  apply (div_le_iff₀ hden).2
  have hpoly : 0 ≤ (1-2*a)*(37+104*a+76*a^2) := by
    apply mul_nonneg
    · linarith
    · positivity
  nlinarith

theorem chainD_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ chainD a := by
  unfold chainD
  positivity

theorem fuseZ_gap (a : ℝ) (ha : 0 ≤ a) :
    4/27 - fuseZ a = (1-2*a)^2*(a+4)/(27*(1+a)^3) := by
  have h₁ : (1+a) ≠ 0 := by positivity
  unfold fuseZ
  field_simp
  ring

/-- Every activity below the critical value has a larger interior parameter
with uniformly subcritical chain factor. -/
theorem exists_subcritical_parameter {x : ℝ} (hx : x < 4/27) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ x < fuseZ a ∧ chainD a ≤ 37/64 := by
  let δ : ℝ := min (1/4) ((4/27-x)/2)
  have hp : 0 < δ := by dsimp [δ]; apply lt_min <;> linarith
  have hd : δ ≤ 1/4 := min_le_left _ _
  have hgap : δ ≤ (4/27-x)/2 := min_le_right _ _
  let a : ℝ := 1/2 - δ
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hamax : a ≤ 1/2 := by dsimp [a]; linarith
  have hapos : 0 < a := by dsimp [a]; linarith
  have halt : a < 1/2 := by dsimp [a]; linarith
  have hex : (1-2*a)^2 ≤ δ := by
    dsimp [a]
    have hh := mul_nonneg hp.le (show 0 ≤ 1-4*δ by linarith)
    nlinarith
  have hnum : (1-2*a)^2*(a+4) ≤ δ* (9/2) := by
    apply le_trans (mul_le_mul_of_nonneg_right hex (by positivity : 0 ≤ a+4))
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hden : 0 < 27*(1+a)^3 := by positivity
  have hn : 27 ≤ 27*(1+a)^3 := by
    have hh : 1 ≤ (1+a)^3 := one_le_pow₀ (by linarith : 1 ≤ 1+a)
    linarith
  have hdiff : 4/27 - fuseZ a ≤ δ := by
    rw [fuseZ_gap a ha]
    apply (div_le_iff₀ hden).2
    have hh := mul_le_mul_of_nonneg_left hn hp.le
    linarith
  exact ⟨a,hapos,halt,by linarith,chainD_le_critical ha hamax⟩

/-- Product weight of a block chain of length n. -/
noncomputable def chainMass {B : Type*} [Fintype B] (w : B → ℝ) (n : ℕ) : ℝ :=
  ∑ p : Fin n → B, ∏ i, w (p i)

/-- Exact multiplicative chain enumeration. -/
theorem chainMass_eq_pow {B : Type*} [Fintype B] (w : B → ℝ) (n : ℕ) :
    chainMass w n = (∑ b, w b)^n := by
  classical
  exact (Fintype.sum_pow w n).symm

/-- Uniform finite-chain mass bound from the exact 37/64 single-block factor. -/
theorem chainMass_sum_le {B : Type*} [Fintype B] (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hsum : ∑ b, w b ≤ 37/64) (N : ℕ) :
    ∑ n ∈ Finset.range N, chainMass w n ≤ 64/27 := by
  classical
  have hnonneg : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => hw b
  have hgeom : ∑ n ∈ Finset.range N, ((37:ℝ)/64)^n ≤ 64/27 := by
    have hs := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (37:ℝ)/64)
      (by norm_num : (37:ℝ)/64 < 1)).summable
    have h := hs.sum_le_tsum (Finset.range N)
      (fun n _ => pow_nonneg (by norm_num : 0 ≤ (37:ℝ)/64) n)
    have hval : (∑' n : ℕ, ((37:ℝ)/64)^n) = 64/27 := by
      rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (37:ℝ)/64)
        (by norm_num : (37:ℝ)/64 < 1)]
      norm_num
    rwa [hval] at h
  calc
    _ ≤ ∑ n ∈ Finset.range N, ((37:ℝ)/64)^n := by
      apply Finset.sum_le_sum
      intro n _
      rw [chainMass_eq_pow]
      exact pow_le_pow_left₀ hnonneg hsum _
    _ ≤ _ := hgeom

#print axioms fuseZ_hasDerivAt
#print axioms fuseCSimple_hasDerivAt
#print axioms chainD_from_parameter_derivatives
#print axioms chainD_critical
#print axioms chainD_le_critical
#print axioms exists_subcritical_parameter
#print axioms chainMass_eq_pow
#print axioms chainMass_sum_le


section Coefficient

variable {B : Type*} [Fintype B]

/-- All block chains of specified length and additive size. -/
noncomputable def sizeChains (size : B → ℕ) (n N : ℕ) : Finset (Fin n → B) := by
  classical
  exact Finset.univ.filter fun p => (∑ i, size (p i)) = N

theorem sizeChains_length_le (size : B → ℕ) (hpos : ∀ b, 1 ≤ size b)
    {n N : ℕ} {p : Fin n → B} (hp : p ∈ sizeChains size n N) : n ≤ N := by
  classical
  have he : ∑ i, size (p i) = N := by simpa [sizeChains] using hp
  rw [← he]
  calc
    n = ∑ _i : Fin n, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hpos (p i)

/-- For exact size N, the count multiplied by the activity z^N is
bounded by the total product mass of all chains of that length. -/
theorem sizeChains_weight_le (size : B → ℕ) (z : ℝ) (hz : 0 ≤ z)
    (n N : ℕ) :
    ((sizeChains size n N).card : ℝ) * z^N ≤
      chainMass (fun b => z^(size b)) n := by
  classical
  calc
    _ = ∑ _p ∈ sizeChains size n N, z^N := by simp
    _ = ∑ p ∈ sizeChains size n N, ∏ i, z^(size (p i)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have he : ∑ i, size (p i) = N := by simpa [sizeChains] using hp
      rw [Finset.prod_pow_eq_pow_sum, he]
    _ ≤ ∑ p : Fin n → B, ∏ i, z^(size (p i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _
      exact Finset.prod_nonneg fun i _ => pow_nonneg hz _
    _ = chainMass (fun b => z^(size b)) n := rfl

/-- Exact finite-size coefficient bound. If every block has positive size,
all chains of total size N occur among the lengths 0,...,N. The factor
64/27 is independent of N and of the finite truncation of the blocks. -/
theorem sizeChains_total_bound (size : B → ℕ) (z : ℝ) (hz : 0 < z)
    (hblocks : ∑ b, z^(size b) ≤ 37/64) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), ((sizeChains size n N).card : ℝ) ≤
      (64/27) / z^N := by
  apply (le_div_iff₀ (pow_pos hz N)).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), chainMass (fun b => z^(size b)) n :=
      Finset.sum_le_sum fun n _ => sizeChains_weight_le size z hz.le n N
    _ ≤ 64/27 := chainMass_sum_le _ (fun b => pow_nonneg hz.le _) hblocks _

end Coefficient

#print axioms sizeChains_length_le
#print axioms sizeChains_total_bound


section AnalyticSeries

/-- The generating series indexed by positive interior-vertex counts, with
coefficient a n representing size n+1. -/
noncomputable def rootSeries (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, a n * z^(n+1)

noncomputable def rootDerivTerm (a : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  (n+1 : ℝ) * a n * z^n

/-- A convergent nonnegative series at a larger positive radius also converges
at any smaller nonnegative argument. -/
theorem rootSeries_summable_mono (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {z r : ℝ} (hz : 0 ≤ z) (hzr : z ≤ r)
    (hr : Summable (fun n : ℕ => a n * r^(n+1))) :
    Summable (fun n : ℕ => a n * z^(n+1)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n) (pow_nonneg hz _)) _ hr
  intro n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzr _) (ha n)

set_option maxHeartbeats 1000000 in
/-- Derivative series converges at an interior positive argument, and
differentiation is termwise. -/
theorem rootSeries_derivative (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {z r : ℝ} (hz : 0 < z) (hzr : z < r)
    (hr : Summable (fun n : ℕ => a n * r^(n+1))) :
    Summable (rootDerivTerm a z) ∧
      HasDerivAt (rootSeries a) (∑' n, rootDerivTerm a z n) z := by
  let b := (z+r)/2
  have hb : 0 < b := by dsimp [b]; linarith
  have hzb : z < b := by dsimp [b]; linarith
  have hbr : b < r := by dsimp [b]; linarith
  have hrpos : 0 < r := hz.trans hzr
  let K := ∑' n : ℕ, a n * r^(n+1)
  have hK : 0 ≤ K := tsum_nonneg fun n => mul_nonneg (ha n) (pow_nonneg hrpos.le _)
  have hterm (n : ℕ) : a n * r^(n+1) ≤ K := by
    have hh := hr.sum_le_tsum ({n}:Finset ℕ)
      (fun i _ => mul_nonneg (ha i) (pow_nonneg hrpos.le _))
    simpa [K] using hh
  let u := fun n : ℕ => (K/r) * ((n+1 : ℝ) * (b/r)^n)
  have hratio : ‖b/r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.le hrpos.le)]
    exact (div_lt_one hrpos).mpr hbr
  have hu₁ : Summable (fun n : ℕ => (n:ℝ) * (b/r)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hratio
  have hu₂ := summable_geometric_of_norm_lt_one hratio
  have hu : Summable u := by
    have hh := (hu₁.add hu₂).mul_left (K/r)
    convert hh using 1
    funext n
    dsimp [u]
    ring
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo 0 b) :
      ‖rootDerivTerm a y n‖ ≤ u n := by
    have hy0 : 0 ≤ y := hy.1.le
    have hyb : y ≤ b := hy.2.le
    have hn : 0 ≤ (n+1:ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold rootDerivTerm; exact mul_nonneg (mul_nonneg hn (ha n)) (pow_nonneg hy0 _))]
    unfold rootDerivTerm u
    calc
      (n+1:ℝ) * a n * y^n ≤ (n+1:ℝ) * a n * b^n := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyb n) (mul_nonneg hn (ha n))
      _ = (a n*r^(n+1)/r) * ((n+1:ℝ)*(b/r)^n) := by
        have hr0 : r ≠ 0 := ne_of_gt hrpos
        have hR : a n*r^(n+1)/r = a n*r^n := by rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr0]
        have hB : r^n*(b/r)^n = b^n := by rw [← mul_pow, mul_comm r, div_mul_cancel₀ _ hr0]
        rw [hR, ← hB]
        ring
      _ ≤ K/r * ((n+1:ℝ)*(b/r)^n) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hterm n) hrpos.le)
          (by positivity)
  have hzi : z ∈ Set.Ioo 0 b := ⟨hz,hzb⟩
  have hsumz := rootSeries_summable_mono a ha hz.le hzr.le hr
  have hdersum : Summable (rootDerivTerm a z) :=
    Summable.of_norm_bounded (f := rootDerivTerm a z) (g := u) hu (fun n => hbound n z hzi)
  have hdiff (n : ℕ) (y : ℝ) (_hy : y ∈ Set.Ioo 0 b) :
      HasDerivAt (fun x => a n * x^(n+1)) (rootDerivTerm a y n) y := by
    have h := ((hasDerivAt_id y).fun_pow (n+1)).const_mul (a n)
    convert h using 1 <;> simp [rootDerivTerm]; ring
  refine ⟨hdersum, ?_⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun n x => a n * x^(n+1)) (g' := fun n x => rootDerivTerm a x n)
    hdiff hbound hzi hsumz hzi

/-- Exact derivative ratio from the Fusy formula on an open interval.
The formula itself is the classical enumerative input. -/
theorem chainD_from_series_formula (C : ℝ → ℝ) {a d : ℝ}
    (ha : 0 < a) (hlt : a < 1/2)
    (hC : HasDerivAt C d (fuseZ a))
    (hf : ∀ t : ℝ, 0 < t → t < 1/2 → C (fuseZ t) = fuseC t) :
    C (fuseZ a) + 2 * fuseZ a * d = chainD a := by
  have h₁ := fuseZ_hasDerivAt a ha.le
  have h₂ : HasDerivAt fuseC ((1-2*a)*(1+a)^2/(1+2*a)^3) a :=
    (fuseCSimple_hasDerivAt a ha.le).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds ha] with t ht
      exact fuseC_simplify t ht.le)
  have hcomp := hC.comp a h₁
  have he : fuseC =ᶠ[𝓝 a] C ∘ fuseZ := by
    filter_upwards [eventually_gt_nhds ha, eventually_lt_nhds hlt] with t ht htm
    exact (hf t ht htm).symm
  have hder := (hcomp.congr_of_eventuallyEq he).unique h₂
  have hnonzero : (1-2*a)/(1+a)^4 ≠ 0 := by
    apply div_ne_zero
    · linarith
    · positivity
  have hd : d = ((1-2*a)*(1+a)^2/(1+2*a)^3)/((1-2*a)/(1+a)^4) :=
    (eq_div_iff hnonzero).mpr hder
  rw [hf a ha hlt, hd]
  exact chainD_from_parameter_derivatives a ha.le hlt

/-- The weighted series for choosing one exit among the internal triangular
faces of a rooted disk: a size n+1 disk has 2(n+1)+1 exits. -/
theorem exitSeries_eq (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {z r : ℝ} (hz : 0 < z) (hzr : z < r)
    (hr : Summable (fun n : ℕ => a n * r^(n+1))) :
    Summable (fun n : ℕ => (2*(n+1)+1:ℝ)*a n*z^(n+1)) ∧
    (∑' n : ℕ, (2*(n+1)+1:ℝ)*a n*z^(n+1)) =
      rootSeries a z+2*z*(∑' n, rootDerivTerm a z n) := by
  have hsum := rootSeries_summable_mono a ha hz.le hzr.le hr
  have hdsum := (rootSeries_derivative a ha hz hzr hr).1
  have hmul := hdsum.mul_left (2*z)
  have heq : (fun n : ℕ => (2*(n+1)+1:ℝ)*a n*z^(n+1)) =
      (fun n : ℕ => a n*z^(n+1) + (2*z)*rootDerivTerm a z n) := by
    funext n
    unfold rootDerivTerm
    rw [pow_succ]
    ring
  rw [heq]
  exact ⟨hsum.add hmul, by rw [hsum.tsum_add hmul, tsum_mul_left]; rfl⟩

/-- Combining the classical Fusy identity with termwise differentiation
and the exact algebraic estimate bounds the actual exit series. -/
theorem exitSeries_bound_from_Fusy (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {t r : ℝ} (ht : 0 < t) (ht' : t < 1/2) (hr' : fuseZ t < r)
    (hr : Summable (fun n : ℕ => a n * r^(n+1)))
    (hformula : ∀ u : ℝ, 0 < u → u < 1/2 →
      rootSeries a (fuseZ u) = fuseC u) :
    (∑' n : ℕ, (2*(n+1)+1:ℝ)*a n*(fuseZ t)^(n+1)) ≤ 37/64 := by
  have hz : 0 < fuseZ t := by unfold fuseZ; positivity
  rw [(exitSeries_eq a ha hz hr' hr).2]
  rw [chainD_from_series_formula (rootSeries a) ht ht'
    (rootSeries_derivative a ha hz hr' hr).2 hformula]
  exact chainD_le_critical ht.le ht'.le

end AnalyticSeries

#print axioms rootSeries_derivative
#print axioms chainD_from_series_formula
#print axioms exitSeries_eq
#print axioms exitSeries_bound_from_Fusy

end RandomThresholds.Pruning
