module

public import TopComb.BorsukUlam
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TopComb.MassPartition.Masses
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card

/-!
# The Stone–Tukey theorem: bisection by families of functions

A. H. Stone and J. W. Tukey, *Generalized "sandwich" theorems* (1942). A real function `f` on a
space `X` bisects a finite measure if the sets `{f > 0}` and `{f < 0}` both have half of the
measure.

* `exists_sphere_bisecting`: a family of measurable functions `f s`, `s ∈ S^n`, with
  `f (-s) = - f s`, which is continuous in `s` at almost every point and whose zero sets are null,
  contains a function that bisects `n` given finite measures.
* `exists_sphere_bisecting_sets`: the same for `n` arbitrary sets of finite outer measure, for an
  outer measure on `X` in the sense of Carathéodory.
* `exists_linearCombination_bisecting`: the linear case. If the zero sets of the nontrivial linear
  combinations of `f 0, …, f n` are null, then a nontrivial linear combination bisects `n` measures.
* `exists_mvPolynomial_bisecting`: `n < (d + k).choose k` finite measures on `ℝ^d` that are
  absolutely continuous with respect to Lebesgue measure are bisected by a nonzero polynomial of
  degree at most `k`.
* `exists_sphere_or_hyperplane_bisecting`: `d + 1` such measures on `ℝ^d` are bisected by a sphere
  or a hyperplane, given by an equation `a |x|² + ⟪u, x⟫ = b`.

The linear case for the functions `1, x₁, …, x_d` on `ℝ^d` is the ham sandwich theorem
(`exists_hyperplane_bisecting`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open TopComb.Examples

namespace TopComb.MassPartition

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

private theorem continuous_measureReal_pos {μ : Measure X} [IsFiniteMeasure μ]
    {f : Sphere n → X → ℝ} (hf : ∀ s, Measurable (f s)) (hc : ∀ᵐ x ∂μ, Continuous fun s => f s x)
    (h0 : ∀ s, μ {x | f s x = 0} = 0) : Continuous fun s => μ.real {x | 0 < f s x} := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  refine (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 s)
      (measurableSet_lt measurable_const (hf s))
      (fun t => measurableSet_lt measurable_const (hf t)) ?_)
  have h0' : ∀ᵐ x ∂μ, f s x ≠ 0 := by simpa [ae_iff] using h0 s
  filter_upwards [hc, h0'] with x hx hne
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hx.continuousAt.eventually_lt_const h] with t ht
    exact iff_of_false (not_lt.2 ht.le) (not_lt.2 h.le)
  · filter_upwards [hx.continuousAt.eventually_const_lt h] with t ht
    exact iff_of_true ht h

/-- **The Stone–Tukey theorem** (A. H. Stone and J. W. Tukey, *Generalized "sandwich" theorems*
(1942)). Let `f s`, for `s ∈ S^n`, be measurable functions on `X` with `f (-s) = - f s`, and let
`μ₁, …, μ_n` be finite measures on `X`, for which every zero set `{f s = 0}` is null and for which
`s ↦ f s x` is continuous for almost every `x`. Then some function `f s` bisects all measures: the
sets `{f s > 0}` and `{f s < 0}` both have half of each measure. -/
theorem exists_sphere_bisecting (f : Sphere n → X → ℝ) (hf : ∀ s, Measurable (f s))
    (hodd : ∀ s x, f (-s) x = -f s x) (μ : Fin n → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (hc : ∀ i, ∀ᵐ x ∂μ i, Continuous fun s => f s x)
    (h0 : ∀ i s, μ i {x | f s x = 0} = 0) :
    ∃ s, ∀ i, μ i {x | 0 < f s x} = μ i univ / 2 ∧ μ i {x | f s x < 0} = μ i univ / 2 := by
  let F (s : Sphere n) (i : Fin n) : ℝ := (μ i).real {x | 0 < f s x} - (μ i).real {x | 0 < f (-s) x}
  have hF : Continuous F := continuous_pi fun i =>
    have h := continuous_measureReal_pos hf (hc i) (h0 i)
    h.sub (h.comp continuous_neg)
  obtain ⟨s, hs⟩ := BorsukUlam.exists_zero_of_odd le_rfl hF fun s => by
    funext i
    simp [F]
  refine ⟨s, fun i => ?_⟩
  have heq : μ i {x | 0 < f s x} = μ i {x | f s x < 0} := by
    have h := sub_eq_zero.1 (congrFun hs i)
    simp only [hodd, Left.neg_pos_iff] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  have hsum : μ i {x | 0 < f s x} + μ i {x | f s x < 0} = μ i univ := by
    rw [← measure_union (disjoint_left.2 fun x h1 h2 => lt_asymm h1 h2)
      (measurableSet_lt (hf s) measurable_const)]
    refine measure_congr (Filter.eventuallyEqSet_univ.2
      (measure_mono_null (fun x hx => ?_) (h0 i s)))
    by_contra hne
    exact hx (lt_or_gt_of_ne hne).symm
  rw [← heq] at hsum ⊢
  rw [← hsum, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  exact ⟨rfl, rfl⟩

/-- **The Stone–Tukey theorem for arbitrary sets.** Let `m` be an outer measure on `X` such that the
measurable sets are measurable in the sense of Carathéodory, let `A₁, …, A_n ⊆ X` be sets with
`m (A i) < ∞`, and let `f s`, `s ∈ S^n`, be measurable functions with `f (-s) = - f s`, continuous
in `s`, whose zero sets are null in each `A i`. Then some function `f s` bisects every `A i`. -/
theorem exists_sphere_bisecting_sets (m : OuterMeasure X)
    (hm : ‹MeasurableSpace X› ≤ m.caratheodory)
    (f : Sphere n → X → ℝ) (hf : ∀ s, Measurable (f s)) (hodd : ∀ s x, f (-s) x = -f s x)
    (hc : ∀ x, Continuous fun s => f s x) (A : Fin n → Set X) (hA : ∀ i, m (A i) < ⊤)
    (h0 : ∀ i s, m ({x | f s x = 0} ∩ A i) = 0) :
    ∃ s, ∀ i, m ({x | 0 < f s x} ∩ A i) = m (A i) / 2 ∧
      m ({x | f s x < 0} ∩ A i) = m (A i) / 2 := by
  have hle (i) : ‹MeasurableSpace X› ≤ (OuterMeasure.restrict (A i) m).caratheodory :=
    hm.trans fun B hB => by
      rw [OuterMeasure.isCaratheodory_iff] at hB ⊢
      intro t
      simp only [OuterMeasure.restrict_apply]
      rw [hB (t ∩ A i), inter_right_comm, inter_sdiff_right_comm]
  let μ (i : Fin n) : Measure X := (OuterMeasure.restrict (A i) m).toMeasure (hle i)
  have hμ (i) {B : Set X} (hB : MeasurableSet B) : μ i B = m (B ∩ A i) := by
    rw [toMeasure_apply _ _ hB, OuterMeasure.restrict_apply]
  have hfin (i) : IsFiniteMeasure (μ i) := ⟨by rw [hμ i MeasurableSet.univ, univ_inter]; exact hA i⟩
  obtain ⟨s, hs⟩ := exists_sphere_bisecting f hf hodd μ (fun i => Eventually.of_forall hc)
    fun i s => (hμ i (hf s (measurableSet_singleton 0))).trans (h0 i s)
  refine ⟨s, fun i => ?_⟩
  have h := hs i
  rwa [hμ i (measurableSet_lt measurable_const (hf s)),
    hμ i (measurableSet_lt (hf s) measurable_const), hμ i MeasurableSet.univ, univ_inter] at h

/-- **The Stone–Tukey theorem for linear families.** Let `f₀, …, f_n` be measurable functions on `X`
and `μ₁, …, μ_n` finite measures on `X` for which the zero set of every nontrivial linear
combination of the functions is null. Then a nontrivial linear combination bisects all measures. -/
theorem exists_linearCombination_bisecting (f : Fin (n + 1) → X → ℝ) (hf : ∀ j, Measurable (f j))
    (μ : Fin n → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (h0 : ∀ i, ∀ c : Fin (n + 1) → ℝ, c ≠ 0 → μ i {x | ∑ j, c j * f j x = 0} = 0) :
    ∃ c : Fin (n + 1) → ℝ, c ≠ 0 ∧ ∀ i, μ i {x | 0 < ∑ j, c j * f j x} = μ i univ / 2 ∧
      μ i {x | ∑ j, c j * f j x < 0} = μ i univ / 2 := by
  have hne (s : Sphere n) : s.val.ofLp ≠ 0 := fun h =>
    Metric.ne_of_mem_sphere s.property one_ne_zero (PiLp.ext fun i => congrFun h i)
  obtain ⟨s, hs⟩ := exists_sphere_bisecting (fun s : Sphere n => fun x => ∑ j, s.val.ofLp j * f j x)
    (fun s => by fun_prop) (fun s x => by simp) μ
    (fun i => Eventually.of_forall fun x => by fun_prop) fun i s => h0 i _ (hne s)
  exact ⟨_, hne s, hs⟩

/-- **Bisection by polynomials.** Let `μ₁, …, μ_n` be finite measures on `ℝ^d`, absolutely
continuous with respect to Lebesgue measure, and let `n < (d + k).choose k`, the number of monomials
of degree at most `k` in `d` variables. Then there is a nonzero polynomial `p` of degree at most `k`
such that the sets `{p > 0}` and `{p < 0}` both have half of each measure. -/
theorem exists_mvPolynomial_bisecting {d k : ℕ} (hn : n < (d + k).choose k)
    (μ : Fin n → Measure (Fin d → ℝ)) [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, μ i ≪ volume) :
    ∃ p : MvPolynomial (Fin d) ℝ, p ≠ 0 ∧ p.totalDegree ≤ k ∧ ∀ i,
      μ i {x | 0 < MvPolynomial.eval x p} = μ i univ / 2 ∧
      μ i {x | MvPolynomial.eval x p < 0} = μ i univ / 2 := by
  classical
  -- `n + 1` different exponents of degree at most `k`
  have hcard : Fintype.card (Fin (n + 1)) ≤ Fintype.card (Sym (Fin (d + 1)) k) := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin,
      show d + 1 + k - 1 = d + k by omega]
    exact hn
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e (j : Fin (n + 1)) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun a => ((g j : Sym (Fin (d + 1)) k) : Multiset _).count a.succ
  have hsum (S : Sym (Fin (d + 1)) k) : ∑ a, (S : Multiset (Fin (d + 1))).count a = k := by
    rw [Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a, Sym.card_coe]
  have he : Function.Injective e := fun j l h => by
    refine g.injective (Sym.coe_injective (Multiset.ext.2 fun a => ?_))
    have hs (a : Fin d) := DFunLike.congr_fun h a
    simp only [e, Finsupp.equivFunOnFinite_symm_apply_apply] at hs
    refine Fin.cases ?_ hs a
    have h1 := hsum (g j)
    have h2 := hsum (g l)
    rw [Fin.sum_univ_succ] at h1 h2
    rw [Finset.sum_congr rfl fun a _ => hs a] at h1
    omega
  have hdeg (j) : (MvPolynomial.monomial (e j) (1 : ℝ)).totalDegree ≤ k := by
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl]
    have h1 := hsum (g j)
    rw [Fin.sum_univ_succ] at h1
    simp only [e, Finsupp.equivFunOnFinite_symm_apply_apply]
    omega
  let P (c : Fin (n + 1) → ℝ) : MvPolynomial (Fin d) ℝ :=
    ∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (e j) 1
  have hP (c) (x : Fin d → ℝ) : MvPolynomial.eval x (P c) =
      ∑ j, c j * MvPolynomial.eval x (MvPolynomial.monomial (e j) 1) := by
    simp [P]
  have hP0 (c) (hc : c ≠ 0) : P c ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    refine fun h => hj ?_
    have := congrArg (fun q : MvPolynomial (Fin d) ℝ => q.coeff (e j)) h
    simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      he.eq_iff] using this
  obtain ⟨c, hc, h⟩ := exists_linearCombination_bisecting
    (fun j x => MvPolynomial.eval x (MvPolynomial.monomial (e j) (1 : ℝ)))
    (fun j => MvPolynomial.measurable_eval _) μ fun i c hc => by
      simp only [← hP]
      exact hμ i (MvPolynomial.volume_setOfPred_eval_eq_zero _ (hP0 c hc))
  simp only [← hP] at h
  refine ⟨P c, hP0 c hc, MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_, h⟩
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hdeg j)

/-- **Bisection by spheres.** Let `μ₀, …, μ_d` be `d + 1` finite measures on `ℝ^d`, `d ≥ 1`,
absolutely continuous with respect to Lebesgue measure. Then there are `a`, `u` and `b` with `a ≠ 0`
or `u ≠ 0` such that the two sides of `{x | a |x|² + ⟪u, x⟫ = b}`, a sphere if `a ≠ 0` and a
hyperplane if `a = 0`, both have half of each measure. -/
theorem exists_sphere_or_hyperplane_bisecting {d : ℕ} (hd : d ≠ 0)
    (μ : Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i, μ i ≪ volume) :
    ∃ (a : ℝ) (u : EuclideanSpace ℝ (Fin d)) (b : ℝ), (a ≠ 0 ∨ u ≠ 0) ∧ ∀ i,
      μ i {x | b < a * ‖x‖ ^ 2 + inner ℝ u x} = μ i univ / 2 ∧
      μ i {x | a * ‖x‖ ^ 2 + inner ℝ u x < b} = μ i univ / 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  by_cases hall : ∀ i, μ i = 0
  · exact ⟨1, 0, 0, .inl one_ne_zero, fun i => by simp [hall i]⟩
  push Not at hall
  obtain ⟨i₀, hi₀⟩ := hall
  -- the functions `1`, `|x|²` and the coordinates
  let f : Fin (d + 1 + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
    Fin.cons (fun _ => -1) (Fin.cons (fun x => ‖x‖ ^ 2) fun j x => x j)
  let u (c : Fin (d + 1 + 1) → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => c j.succ.succ
  have hf (c : Fin (d + 1 + 1) → ℝ) (x) :
      ∑ j, c j * f j x = c 1 * ‖x‖ ^ 2 + inner ℝ (u c) x - c 0 := by
    simp only [Fin.sum_univ_succ, f, Fin.cons_zero, Fin.cons_succ, u, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.succ_zero_eq_one, mul_comm (x _)]
    ring
  have hnull (c : Fin (d + 1 + 1) → ℝ) (hc : c ≠ 0) :
      volume {x : EuclideanSpace ℝ (Fin d) | ∑ j, c j * f j x = 0} = 0 := by
    simp only [hf]
    by_cases ha : c 1 = 0
    · by_cases hu : u c = 0
      · have hc0 : c 0 ≠ 0 := fun h => hc (funext fun j => by
          refine Fin.cases h (fun j => Fin.cases ha (fun j => ?_) j) j
          simpa [u] using congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) hu)
        simp [ha, hu, hc0]
      · simpa [ha, sub_eq_zero] using volume_setOf_inner_eq hu (c 0)
    · let v : EuclideanSpace ℝ (Fin d) := (2 * c 1)⁻¹ • u c
      refine measure_mono_null (fun x hx => ?_)
        (Measure.addHaar_sphere volume (-v) (√(c 0 / c 1 + ‖v‖ ^ 2)))
      have h1 : ‖x + v‖ ^ 2 = c 0 / c 1 + ‖v‖ ^ 2 := by
        have h2 : inner ℝ x v = (2 * c 1)⁻¹ * inner ℝ (u c) x := by
          rw [real_inner_smul_right, real_inner_comm]
        rw [norm_add_sq_real, h2]
        have hx' : c 1 * ‖x‖ ^ 2 + inner ℝ (u c) x - c 0 = 0 := hx
        field_simp
        linear_combination hx'
      rw [mem_sphere_iff_norm, sub_neg_eq_add, ← h1, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨c, hc, h⟩ := exists_linearCombination_bisecting f (fun j => by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;> simp [f] <;> fun_prop) μ
    fun i c hc => hμ i (hnull c hc)
  refine ⟨c 1, u c, c 0, ?_, fun i => by simpa [hf, sub_pos, sub_neg] using h i⟩
  by_contra! hau
  have h1 := h i₀
  simp only [hf, hau.1, hau.2, inner_zero_left, zero_mul, zero_add, zero_sub, Left.neg_pos_iff,
    Left.neg_neg_iff] at h1
  have h2 : μ i₀ univ / 2 = 0 := by
    rcases le_total (c 0) 0 with h0 | h0
    · simpa [not_lt.2 h0] using h1.2.symm
    · simpa [not_lt.2 h0] using h1.1.symm
  simp [ENNReal.div_eq_zero_iff, hi₀] at h2

end TopComb.MassPartition
