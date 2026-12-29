module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The inequality of Szegő for real trigonometric polynomials

`TopComb.Circle.trigPoly m a b` is the real trigonometric polynomial
`u ↦ ∑_{j ≤ m} (a j cos (j u) + b j sin (j u))` of degree at most `m`.

* `TopComb.Circle.trigPoly_eq_zero_of_card`: a trigonometric polynomial of degree at most `m` with
  more than `2m` zeros in a half-open interval of length `2π` vanishes identically.
* `TopComb.Circle.abs_trigPolyDeriv_le`: if `|T| ≤ 1`, then `|T'| ≤ m √(1 - T²)`.
* `TopComb.Circle.cos_le_trigPoly`: if `|T| ≤ 1` and `T(s) = 1`, then `T(u) ≥ cos (m |u - s|)` for
  `|u - s| ≤ π / m`.

The first inequality is due to G. Szegő (1928) and to J. G. van der Corput and G. Schaake (1935).
Both are Lemma 1 of H. Adams, *Tight upper bound on d_GH(S¹, S^{2k+1}): GPT's short proof*,
arXiv:2608.21587. The proof compares `T`, after multiplication by a factor `r < 1`, with a cosine
of frequency `m` that has the same value at a given point: if the derivative of `T` were larger
there, the difference would change its sign `2m + 2` times within one period.
-/

noncomputable section

open Real Set Finset Polynomial

namespace TopComb.Circle

/-- The real trigonometric polynomial `∑_{j ≤ m} (a j cos (j u) + b j sin (j u))`. -/
def trigPoly (m : ℕ) (a b : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), (a j * cos (j * u) + b j * sin (j * u))

/-- The derivative of `trigPoly m a b`. -/
def trigPolyDeriv (m : ℕ) (a b : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), (j * b j * cos (j * u) - j * a j * sin (j * u))

variable {m : ℕ} {a b : ℕ → ℝ}

theorem hasDerivAt_trigPoly (u : ℝ) :
    HasDerivAt (trigPoly m a b) (trigPolyDeriv m a b u) u := by
  unfold trigPoly trigPolyDeriv
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h : HasDerivAt (fun u : ℝ => (j : ℝ) * u) j u := by
    simpa using (hasDerivAt_id u).const_mul (j : ℝ)
  refine ((h.cos.const_mul (a j)).add (h.sin.const_mul (b j))).congr_deriv ?_
  ring

theorem continuous_trigPoly : Continuous (trigPoly m a b) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_trigPoly u).continuousAt

theorem trigPoly_smul (r u : ℝ) :
    trigPoly m (fun j => r * a j) (fun j => r * b j) u = r * trigPoly m a b u := by
  rw [trigPoly, trigPoly, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem trigPolyDeriv_smul (r u : ℝ) :
    trigPolyDeriv m (fun j => r * a j) (fun j => r * b j) u = r * trigPolyDeriv m a b u := by
  rw [trigPolyDeriv, trigPolyDeriv, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The complex polynomial of degree at most `2m` with `P(e^{iu}) = 2 e^{imu} T(u)`. -/
def trigToPolynomial (m : ℕ) (a b : ℕ → ℝ) : ℂ[X] :=
  ∑ j ∈ range (m + 1), (C ((a j : ℂ) - b j * Complex.I) * X ^ (m + j) +
    C ((a j : ℂ) + b j * Complex.I) * X ^ (m - j))

theorem eval_trigToPolynomial (u : ℝ) :
    (trigToPolynomial m a b).eval (Complex.exp (u * Complex.I)) =
      2 * Complex.exp (u * Complex.I) ^ m * (trigPoly m a b u : ℂ) := by
  rw [trigToPolynomial, Polynomial.eval_finsetSum, trigPoly, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  have hne : Complex.exp (u * Complex.I) ^ j ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h1 : Complex.exp (u * Complex.I) ^ j = Complex.cos (j * u) + Complex.sin (j * u) *
      Complex.I := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I]
  have hsq := Complex.sin_sq_add_cos_sq ((j : ℂ) * u)
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  refine mul_right_cancel₀ hne ?_
  have h2 : Complex.exp (u * Complex.I) ^ (m - j) * Complex.exp (u * Complex.I) ^ j =
      Complex.exp (u * Complex.I) ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [add_mul, mul_assoc _ (_ ^ (m - j)), h2, pow_add, h1]
  push_cast
  linear_combination (-(Complex.exp (u * Complex.I) ^ m) * (a j + b j * Complex.I)) * hsq +
    (Complex.exp (u * Complex.I) ^ m * (a j - b j * Complex.I) * Complex.sin (j * u) ^ 2 -
      2 * b j * Complex.exp (u * Complex.I) ^ m * Complex.cos (j * u) * Complex.sin (j * u)) *
        Complex.I_sq

theorem natDegree_trigToPolynomial_le : (trigToPolynomial m a b).natDegree ≤ 2 * m := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjm : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- A trigonometric polynomial of degree at most `m` with more than `2m` zeros in a half-open
interval of length `2π` vanishes identically. -/
theorem trigPoly_eq_zero_of_card {c : ℝ} (Z : Finset ℝ) (hZ : ∀ u ∈ Z, u ∈ Ico c (c + 2 * π))
    (h0 : ∀ u ∈ Z, trigPoly m a b u = 0) (hcard : 2 * m < Z.card) (u : ℝ) :
    trigPoly m a b u = 0 := by
  classical
  have hinj : Set.InjOn (fun u : ℝ => Complex.exp (u * Complex.I)) (Z : Set ℝ) := by
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
    have hn' : x = y + n * (2 * π) := by
      have h : ((x : ℂ)) * Complex.I = ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I := by
        rw [hn]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h
    have hx' := hZ x hx
    have hy' := hZ y hy
    have hpi := pi_pos
    have h1 : (n : ℝ) < 1 := by
      by_contra! h
      nlinarith [hx'.1, hx'.2, hy'.1, hy'.2]
    have h2 : (-1 : ℝ) < n := by
      by_contra! h
      nlinarith [hx'.1, hx'.2, hy'.1, hy'.2]
    have h3 : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    simpa [h3] using hn'
  have hP : trigToPolynomial m a b = 0 := by
    by_contra hne
    have hsub : (Z.image fun u : ℝ => Complex.exp (u * Complex.I)).val ⊆
        (trigToPolynomial m a b).roots := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      rw [mem_roots hne, IsRoot.def, eval_trigToPolynomial, h0 u hu]
      simp
    have h := (Multiset.card_le_card
      ((Multiset.le_iff_subset (Z.image _).nodup).2 hsub)).trans (card_roots' _)
    rw [Finset.card_val, Finset.card_image_of_injOn hinj] at h
    have := natDegree_trigToPolynomial_le (m := m) (a := a) (b := b)
    omega
  have h := eval_trigToPolynomial (m := m) (a := a) (b := b) u
  rw [hP, eval_zero] at h
  have hne : (2 : ℂ) * Complex.exp (u * Complex.I) ^ m ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
  exact_mod_cast (mul_eq_zero.1 h.symm).resolve_left hne

/-- A continuous function that changes its sign from each of the points `s 0 < s 1 < … < s n` to
the next one has at least `n` zeros between `s 0` and `s n`. -/
theorem exists_zeros_of_alternating {Q : ℝ → ℝ} (hQ : Continuous Q) (s : ℕ → ℝ) (n : ℕ)
    (hs : ∀ j < n, s j < s (j + 1)) (hsign : ∀ j ≤ n, 0 < (-1) ^ j * Q (s j)) :
    ∃ Z : Finset ℝ, Z.card = n ∧ ∀ u ∈ Z, u ∈ Set.Ioo (s 0) (s n) ∧ Q u = 0 := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨Z, hcard, hZ⟩ := ih (fun j hj => hs j (by omega)) fun j hj => hsign j (by omega)
    have hlt := hs n (by omega)
    have h1 := hsign n (by omega)
    have h2 := hsign (n + 1) le_rfl
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Set.Ioo (s n) (s (n + 1)), Q z = 0 := by
      have hc : ContinuousOn (fun u => (-1) ^ n * Q u) (Icc (s n) (s (n + 1))) := by fun_prop
      obtain ⟨z, hz, h⟩ := intermediate_value_Ioo' hlt.le hc
        (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [pow_succ] at h2; linarith, h1⟩)
      exact ⟨z, hz, (mul_eq_zero.1 h).resolve_left (by positivity)⟩
    have h0n : s 0 ≤ s n := by
      clear ih hcard hZ hsign h1 h2 hz hlt
      have key : ∀ i ≤ n, s 0 ≤ s i := by
        intro i hi
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (ih (by omega)).trans (hs i (by omega)).le
      exact key n le_rfl
    refine ⟨insert z Z, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, hcard]
      exact fun h => (hZ z h).1.2.not_gt hz.1
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨⟨h0n.trans_lt hz.1, hz.2⟩, hz0⟩
      · exact ⟨⟨(hZ u hu).1.1, (hZ u hu).1.2.trans hlt⟩, (hZ u hu).2⟩

private theorem deriv_le_of_abs_lt_one (hm : 0 < m) (h : ∀ u, |trigPoly m a b u| < 1) (t : ℝ) :
    trigPolyDeriv m a b t ≤ m * √(1 - trigPoly m a b t ^ 2) := by
  classical
  by_contra! hlt
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set φ := arccos (trigPoly m a b t) with hφ
  have ht := abs_lt.1 (h t)
  have hφ0 : 0 < φ := arccos_pos.2 ht.2
  have hφπ : φ < π := by
    refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
    have := arccos_eq_pi.1 e
    linarith
  have hcosφ : cos φ = trigPoly m a b t := cos_arccos ht.1.le ht.2.le
  rw [← sin_arccos, ← hφ] at hlt
  set ψ := m * t + φ with hψ
  -- the comparison cosine as a trigonometric polynomial
  let a' : ℕ → ℝ := fun j => a j - if j = m then cos ψ else 0
  let b' : ℕ → ℝ := fun j => b j - if j = m then sin ψ else 0
  have hQ : ∀ u, trigPoly m a' b' u = trigPoly m a b u - cos (m * (u - t) - φ) := by
    intro u
    have h1 : cos (m * (u - t) - φ) = ∑ j ∈ range (m + 1),
        ((if j = m then cos ψ else 0) * cos (j * u) +
          (if j = m then sin ψ else 0) * sin (j * u)) := by
      rw [sum_range_succ, sum_eq_zero, zero_add, ite_eq_left rfl, ite_eq_left rfl,
        show (m : ℝ) * (u - t) - φ = m * u - ψ by rw [hψ]; ring, cos_sub]
      · ring
      · intro j hj
        have : j ≠ m := (Finset.mem_range.1 hj).ne
        simp [this]
    rw [h1, trigPoly, trigPoly, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [a', b']; ring
  have hQd : HasDerivAt (trigPoly m a' b') (trigPolyDeriv m a b t - m * sin φ) t := by
    have h1 : HasDerivAt (fun u : ℝ => (m : ℝ) * (u - t) - φ) m t := by
      simpa using (((hasDerivAt_id t).sub_const t).const_mul (m : ℝ)).sub_const φ
    have h2 := (hasDerivAt_trigPoly (m := m) (a := a) (b := b) t).sub h1.cos
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hQ)).congr_deriv ?_
    simp
    ring
  have hQt : trigPoly m a' b' t = 0 := by rw [hQ, ← hcosφ]; simp
  -- signs next to `t`
  obtain ⟨ε, hε, hneg, hpos⟩ : ∃ ε > 0, (∀ x ∈ Set.Ioo (t - ε) t, trigPoly m a' b' x < 0) ∧
      ∀ x ∈ Set.Ioo t (t + ε), 0 < trigPoly m a' b' x := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hQd).eventually
      (lt_mem_nhds (show (0 : ℝ) < _ by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hs
    obtain ⟨ε, hε, hs⟩ := hs
    refine ⟨ε, hε, fun x hx => ?_, fun x hx => ?_⟩
    · have := hs (y := x) (by rw [dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]) hx.2.ne
      rw [slope_def_field, hQt, sub_zero] at this
      by_contra! hge
      exact this.not_ge (div_nonpos_of_nonneg_of_nonpos hge (by linarith [hx.2]))
    · have := hs (y := x) (by rw [dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]) hx.1.ne'
      rw [slope_def_field, hQt, sub_zero] at this
      by_contra! hge
      exact this.not_ge (div_nonpos_of_nonpos_of_nonneg hge (by linarith [hx.1]))
  -- the extrema of the comparison cosine
  let w : ℕ → ℝ := fun j => t + (φ + (j - 1) * π) / m
  have hw : ∀ j, 0 < (-1) ^ j * trigPoly m a' b' (w j) := by
    intro j
    have h1 : cos (m * (w j - t) - φ) = -(-1) ^ j := by
      rw [show (m : ℝ) * (w j - t) - φ = j * π - π by simp only [w]; field_simp; ring,
        cos_sub_pi, cos_nat_mul_pi]
    have h2 := abs_lt.1 (h (w j))
    rw [hQ, h1]
    rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [e] <;> linarith
  have hw0 : w 0 < t := by
    have : (φ + ((0 : ℕ) - 1) * π) / m < 0 := div_neg_of_neg_of_pos (by push_cast; linarith) hm'
    simp only [w]
    linarith
  have hw1 : t < w 1 := by
    have : 0 < (φ + ((1 : ℕ) - 1) * π) / m := div_pos (by push_cast; linarith) hm'
    simp only [w]
    linarith
  have hwlt : ∀ j, w j < w (j + 1) := by
    intro j
    simp only [w]
    have := pi_pos
    gcongr
    linarith
  set δ := min (ε / 2) (min ((t - w 0) / 2) ((w 1 - t) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ (t - w 0) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (w 1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let s : ℕ → ℝ := fun j => match j with
    | 0 => w 0
    | 1 => t - δ
    | 2 => t + δ
    | j + 3 => w (j + 1)
  have hs1 : ∀ j < 2 * m + 2, s j < s (j + 1) := by
    intro j _
    match j with
    | 0 => change w 0 < t - δ; linarith
    | 1 => change t - δ < t + δ; linarith
    | 2 => change t + δ < w 1; linarith
    | j + 3 => exact hwlt (j + 1)
  have hs2 : ∀ j ≤ 2 * m + 2, 0 < (-1) ^ j * trigPoly m a' b' (s j) := by
    intro j _
    match j with
    | 0 => exact hw 0
    | 1 =>
      have := hneg (t - δ) ⟨by linarith, by linarith⟩
      change 0 < (-1) ^ 1 * trigPoly m a' b' (t - δ)
      linarith
    | 2 =>
      have := hpos (t + δ) ⟨by linarith, by linarith⟩
      change 0 < (-1) ^ 2 * trigPoly m a' b' (t + δ)
      linarith
    | j + 3 =>
      have := hw (j + 1)
      change 0 < (-1) ^ (j + 3) * trigPoly m a' b' (w (j + 1))
      rwa [show j + 3 = j + 1 + 2 by ring, pow_add, neg_one_sq, mul_one]
  obtain ⟨Z, hcard, hZ⟩ := exists_zeros_of_alternating continuous_trigPoly s (2 * m + 2) hs1 hs2
  have hend : s (2 * m + 2) = w 0 + 2 * π := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    change w (2 * n + 1 + 1) = _
    simp only [w]
    push_cast at hm' ⊢
    field_simp
    ring
  have hzero := trigPoly_eq_zero_of_card (m := m) (a := a') (b := b') (c := w 0) Z
    (fun u hu => ⟨(hZ u hu).1.1.le, hend ▸ (hZ u hu).1.2⟩) (fun u hu => (hZ u hu).2) (by omega)
  have := hw 0
  rw [hzero] at this
  simp at this

private theorem abs_deriv_le_of_abs_lt_one (hm : 0 < m) (h : ∀ u, |trigPoly m a b u| < 1)
    (t : ℝ) : |trigPolyDeriv m a b t| ≤ m * √(1 - trigPoly m a b t ^ 2) := by
  refine abs_le.2 ⟨?_, deriv_le_of_abs_lt_one hm h t⟩
  have h1 := deriv_le_of_abs_lt_one (m := m) (a := fun j => -1 * a j) (b := fun j => -1 * b j) hm
    (fun u => by rw [trigPoly_smul, abs_mul]; simpa using h u) t
  rw [trigPoly_smul, trigPolyDeriv_smul] at h1
  have h2 : (-1 * trigPoly m a b t) ^ 2 = trigPoly m a b t ^ 2 := by ring
  rw [h2] at h1
  linarith

private theorem abs_smul_lt_one (h : ∀ u, |trigPoly m a b u| ≤ 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (u : ℝ) : |trigPoly m (fun j => r * a j) (fun j => r * b j) u| < 1 := by
  rw [trigPoly_smul, abs_mul, abs_of_pos hr.1]
  exact (mul_le_of_le_one_right hr.1.le (h u)).trans_lt hr.2

/-- **The inequality of Szegő.** A real trigonometric polynomial `T` of degree at most `m` with
`|T| ≤ 1` satisfies `|T'(u)| ≤ m √(1 - T(u)²)` for every `u` (Lemma 1, first part, of
arXiv:2608.21587). -/
theorem abs_trigPolyDeriv_le (hm : 0 < m) (h : ∀ u, |trigPoly m a b u| ≤ 1) (t : ℝ) :
    |trigPolyDeriv m a b t| ≤ m * √(1 - trigPoly m a b t ^ 2) := by
  have hc1 : Continuous fun r : ℝ => |r * trigPolyDeriv m a b t| := by fun_prop
  have hc2 : Continuous fun r : ℝ => m * √(1 - (r * trigPoly m a b t) ^ 2) := by fun_prop
  have hcl : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    simp
  have := le_on_closure (s := Ioo (0 : ℝ) 1) (fun r hr => ?_) hc1.continuousOn hc2.continuousOn hcl
  · simpa using this
  · simpa only [trigPoly_smul, trigPolyDeriv_smul] using
      abs_deriv_le_of_abs_lt_one hm (abs_smul_lt_one h hr) t

/-- If a real trigonometric polynomial `T` of degree at most `m` satisfies `|T| ≤ 1`, then
`arccos ∘ T` is Lipschitz with constant `m`; in particular the values near a point `s` with
`T(s) = 1` are bounded by `arccos (T u) ≤ m |u - s|`. -/
theorem arccos_trigPoly_le (hm : 0 < m) (h : ∀ u, |trigPoly m a b u| ≤ 1) {s : ℝ}
    (hs : trigPoly m a b s = 1) (u : ℝ) : arccos (trigPoly m a b u) ≤ m * |u - s| := by
  have hc1 : Continuous fun r : ℝ => arccos (r * trigPoly m a b u) :=
    continuous_arccos.comp (by fun_prop)
  have hc2 : Continuous fun r : ℝ => arccos r + m * |u - s| := by
    have := continuous_arccos
    fun_prop
  have hcl : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    simp
  have := le_on_closure (s := Ioo (0 : ℝ) 1) (fun r hr => ?_) hc1.continuousOn hc2.continuousOn hcl
  · simpa using this
  · have hlt := abs_smul_lt_one h hr
    have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt
        (fun x => arccos (trigPoly m (fun j => r * a j) (fun j => r * b j) x))
        (-(1 / √(1 - trigPoly m (fun j => r * a j) (fun j => r * b j) x ^ 2)) *
          trigPolyDeriv m (fun j => r * a j) (fun j => r * b j) x) univ x := fun x _ =>
      ((hasDerivAt_arccos (abs_lt.1 (hlt x)).1.ne' (abs_lt.1 (hlt x)).2.ne).comp x
        (hasDerivAt_trigPoly x)).hasDerivWithinAt
    have hb : ∀ x ∈ (univ : Set ℝ),
        ‖-(1 / √(1 - trigPoly m (fun j => r * a j) (fun j => r * b j) x ^ 2)) *
          trigPolyDeriv m (fun j => r * a j) (fun j => r * b j) x‖ ≤ m := by
      intro x _
      have hpos : 0 < √(1 - trigPoly m (fun j => r * a j) (fun j => r * b j) x ^ 2) := by
        apply sqrt_pos.2
        nlinarith [abs_lt.1 (hlt x)]
      rw [norm_mul, norm_neg, norm_eq_abs, norm_eq_abs, abs_of_pos (by positivity), one_div,
        inv_mul_le_iff₀ hpos, mul_comm]
      exact abs_deriv_le_of_abs_lt_one hm hlt x
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (mem_univ s)
      (mem_univ u)
    simp only [trigPoly_smul, hs, mul_one, norm_eq_abs] at h1
    linarith [(abs_le.1 h1).2]

/-- If a real trigonometric polynomial `T` of degree at most `m` satisfies `|T| ≤ 1` and
`T(s) = 1`, then `T(u) ≥ cos (m |u - s|)` for `|u - s| ≤ π / m` (Lemma 1, second part, of
arXiv:2608.21587). -/
theorem cos_le_trigPoly (hm : 0 < m) (h : ∀ u, |trigPoly m a b u| ≤ 1) {s : ℝ}
    (hs : trigPoly m a b s = 1) {u : ℝ} (hu : |u - s| ≤ π / m) :
    cos (m * |u - s|) ≤ trigPoly m a b u := by
  have hu' : m * |u - s| ≤ π := by
    rwa [le_div_iff₀' (Nat.cast_pos.2 hm)] at hu
  have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hu' (arccos_trigPoly_le hm h hs u)
  rwa [cos_arccos (abs_le.1 (h u)).1 (abs_le.1 (h u)).2] at this

end TopComb.Circle
