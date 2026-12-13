module

public import TopComb.Simplicial.GapCriterion
public import TopComb.Probability.RandomGraph.Restrict
public import PaperLib.Probability.Concentration.InhomogeneousSpectral
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Spectral gaps of random graphs

The spectral gap of an independent-edge random graph on `Fin N`, through the gap criterion
`Spectral.hasGap_of_split` and the operator-norm concentration of the centered adjacency matrix
`A - E[A]` (the vendored Füredi–Komlós and Talagrand bound
`SimpleGraph.inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le`):

* `hasGap_of_opNorm`: if the quadratic form of a matrix `P` is nonpositive on a hyperplane, every
  degree is at least `δ > 0` and `‖A - P‖ ≤ θ δ` with `θ < 1`, the spectral gap is at least
  `1 - θ`;
* `real_not_hasGap_le`: for an inhomogeneous random graph whose expected adjacency matrix has
  this property and whose expected degrees are at least `2 δ`,
  `P(gap < 1 - ε) ≤ N e^{-δ/4} + 2 e^{-t²/128}` as soon as
  `16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t ≤ ε δ`;
* `binomialRandom_real_not_hasGap_le`: the case `G(m, p)`;
* `eventually_binomialRandom_real_not_hasGap_le`: in the polynomial regime `m p ≥ m^c`,
  `P(gap of G(m, p) < 1 - ε) ≤ (m + 2) e^{-m p / 16}` for all large `m`, uniformly in `p`.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology SimpleGraph
open scoped Matrix Matrix.Norms.L2Operator

namespace TopComb.RandomGraph

/-! ### Deterministic part -/

/-- The quadratic form of a real matrix is bounded by its `ℓ²` operator norm. -/
theorem quadForm_le_opNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (h : Fin N → ℝ) :
    ∑ u, ∑ v, X u v * h u * h v ≤ ‖X‖ * ∑ v, h v ^ 2 := by
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 h
  have hx : ‖x‖ ^ 2 = ∑ v, h v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
  have hform : ∑ u, ∑ v, X u v * h u * h v =
      inner ℝ x ((EuclideanSpace.equiv (Fin N) ℝ).symm (X *ᵥ x)) := by
    simp only [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [hform]
  calc _ ≤ ‖x‖ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (X *ᵥ x)‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖X‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec X x)
        (norm_nonneg _)
    _ = ‖X‖ * ∑ v, h v ^ 2 := by rw [← hx]; ring

open Classical in
theorem adjForm_eq {N : ℕ} (G : SimpleGraph (Fin N)) (h : Fin N → ℝ) :
    Spectral.adjForm G h = ∑ u, ∑ v, realAdjMatrix G u v * h u * h v := by
  simp only [Spectral.adjForm, realAdjMatrix_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- **Spectral gap from the operator norm.** If the quadratic form of `P` is nonpositive on the
hyperplane `∑ y · h = 0`, every degree of `G` is at least `δ > 0`, and
`‖A - P‖ ≤ θ δ` with `θ < 1`, then `G` has spectral gap at least `1 - θ`. -/
theorem hasGap_of_opNorm {N : ℕ} (G : SimpleGraph (Fin N)) (P : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (hP : ∀ h : Fin N → ℝ, ∑ v, y v * h v = 0 → ∑ u, ∑ v, P u v * h u * h v ≤ 0)
    {δ θ : ℝ} (hδ : 0 < δ) (hdeg : ∀ v, δ ≤ Spectral.deg G v) (hθ : θ < 1)
    (hnorm : ‖realAdjMatrix G - P‖ ≤ θ * δ) :
    Spectral.HasGap G (1 - θ) := by
  have hθ0 : 0 ≤ θ := by
    by_contra h
    have : θ * δ < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hδ
    linarith [norm_nonneg (realAdjMatrix G - P)]
  refine Spectral.hasGap_of_split G hθ y (fun h => ∑ u, ∑ v, P u v * h u * h v)
    (fun h => ∑ u, ∑ v, (realAdjMatrix G - P) u v * h u * h v) (fun h => ?_) hP (fun h => ?_)
  · rw [adjForm_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.sub_apply]; ring
  · refine (quadForm_le_opNorm _ h).trans ?_
    calc ‖realAdjMatrix G - P‖ * ∑ v, h v ^ 2 ≤ θ * δ * ∑ v, h v ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg fun v _ => sq_nonneg _)
      _ ≤ θ * Spectral.degNormSq G h := by
          rw [Spectral.degNormSq, mul_assoc, Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) hθ0
          exact mul_le_mul_of_nonneg_right (hdeg v) (sq_nonneg _)

/-- The expected adjacency matrix of `G(m, p)`, `p (J - I)`, has nonpositive quadratic form on
the functions with sum zero. -/
theorem quadForm_expected_const_nonpos {N : ℕ} (p : unitInterval) (h : Fin N → ℝ)
    (hh : ∑ v, (1 : ℝ) * h v = 0) :
    ∑ u, ∑ v, expectedAdjMatrix (fun _ => p) u v * h u * h v ≤ 0 := by
  have hsum : ∑ v, h v = 0 := by simpa using hh
  have : ∑ u, ∑ v, expectedAdjMatrix (fun _ => p) u v * h u * h v =
      (p : ℝ) * ((∑ v, h v) ^ 2 - ∑ v, h v ^ 2) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ u), expectedAdjMatrix_apply_self]
    have : ∑ v ∈ univ.erase u, expectedAdjMatrix (fun _ => p) u v * h u * h v =
        ∑ v ∈ univ.erase u, (p : ℝ) * (h u * h v) :=
      Finset.sum_congr rfl fun v hv => by
        rw [expectedAdjMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hv).symm]; ring
    rw [this, ← Finset.mul_sum]; ring
  rw [this, hsum]
  nlinarith [(p.2.1 : (0 : ℝ) ≤ p), Finset.sum_nonneg fun v (_ : v ∈ univ) => sq_nonneg (h v)]

/-! ### Degrees -/

section Degree

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deg_eq_sum_edgeMemIndicator (G : SimpleGraph V) (u : V) :
    Spectral.deg G u = ∑ v ∈ univ.erase u, edgeMemIndicator s(u, v) G := by
  classical
  rw [Spectral.deg, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  simp only [SimpleGraph.irrefl, ite_false, zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [edgeMemIndicator_def]
  by_cases h : G.Adj u v <;> simp [h]

theorem sum_subtype_ne (u : V) (f : V → ℝ) :
    ∑ v : {v : V // v ≠ u}, f v.1 = ∑ v ∈ univ.erase u, f v :=
  (Finset.sum_subtype (univ.erase u) (fun v => by simp) f).symm

/-- **Lower tail of a degree.** In an independent-edge random graph, the degree of `u` is at most
half its expectation `m_u = ∑_{v ≠ u} p(u, v)` with probability at most `e^{-m_u / 8}`. -/
theorem real_deg_le_half_le (p : Sym2 V → unitInterval) (u : V) :
    (inhomogeneousRandomMeasure V p).real
        {G | Spectral.deg G u ≤ (1 - 1 / 2) * ∑ v ∈ univ.erase u, (p s(u, v) : ℝ)} ≤
      Real.exp (-(∑ v ∈ univ.erase u, (p s(u, v) : ℝ)) * (1 / 2) ^ 2 / 2) := by
  have hind := iIndepFun_incident_edgeMemIndicator_inhomogeneousRandomMeasure p u
  have hchern := hind.measureReal_sum_le_one_sub_mul_le_exp
    (s := (Finset.univ : Finset {v : V // v ≠ u}))
    (fun _ _ => (measurable_of_finite _).aemeasurable)
    (fun v _ => Filter.Eventually.of_forall (edgeMemIndicator_mem_Icc s(u, v.1)))
    (δ := 1 / 2) (by norm_num)
  have hmean : ∑ v : {v : V // v ≠ u},
      ∫ G, edgeMemIndicator s(u, v.1) G ∂(inhomogeneousRandomMeasure V p) =
      ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) := by
    refine (Finset.sum_congr rfl fun v _ =>
      integral_edgeMemIndicator_inhomogeneousRandomMeasure p
        (Sym2.mk_isDiag_iff.not.mpr v.2.symm)).trans ?_
    exact sum_subtype_ne u (fun v => (p s(u, v) : ℝ))
  have hsum : ∀ G : SimpleGraph V,
      (∑ v : {v : V // v ≠ u}, edgeMemIndicator s(u, v.1) G) = Spectral.deg G u :=
    fun G => (sum_subtype_ne u (fun v => edgeMemIndicator s(u, v) G)).trans
      (deg_eq_sum_edgeMemIndicator G u).symm
  simpa only [hmean, hsum] using hchern

/-- If every expected degree is at least `2 δ`, then the degree of `u` is below `δ` with
probability at most `e^{-δ / 4}`. -/
theorem real_deg_lt_le (p : Sym2 V → unitInterval) (u : V) {δ : ℝ}
    (hdeg : 2 * δ ≤ ∑ v ∈ univ.erase u, (p s(u, v) : ℝ)) :
    (inhomogeneousRandomMeasure V p).real {G | Spectral.deg G u < δ} ≤ Real.exp (-δ / 4) := by
  refine (measureReal_mono ?_).trans ((real_deg_le_half_le p u).trans (Real.exp_le_exp.2 ?_))
  · intro G (hG : Spectral.deg G u < δ)
    show Spectral.deg G u ≤ _
    linarith
  · linarith

end Degree

/-! ### Independent-edge random graphs -/

/-- **Spectral gap of an independent-edge random graph.** Let `p` be edge probabilities on
`Fin N` whose expected adjacency matrix has nonpositive quadratic form on a hyperplane, with every
expected degree at least `2 δ > 0` and `p (1 - p) ≤ σ²`. If
`16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t ≤ ε δ` with `t ≥ 0` and `ε < 1`, the spectral gap is below
`1 - ε` with probability at most `N e^{-δ/4} + 2 e^{-t²/128}`. -/
theorem real_not_hasGap_le {N : ℕ} (p : Sym2 (Fin N) → unitInterval) (y : Fin N → ℝ)
    (hP : ∀ h : Fin N → ℝ, ∑ v, y v * h v = 0 →
      ∑ u, ∑ v, expectedAdjMatrix p u v * h u * h v ≤ 0)
    {δ σ t ε : ℝ} (hδ : 0 < δ) (hdeg : ∀ u, 2 * δ ≤ ∑ v ∈ univ.erase u, (p s(u, v) : ℝ))
    (hσ : 0 ≤ σ) (hvar : ∀ i j : Fin N, i ≠ j → (p s(i, j) : ℝ) * (1 - (p s(i, j) : ℝ)) ≤ σ ^ 2)
    (ht : 0 ≤ t) (hε : ε < 1)
    (hM : 16 * σ * Real.sqrt (N : ℝ) + 96 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 + t ≤ ε * δ) :
    (inhomogeneousRandomMeasure (Fin N) p).real {G | ¬ Spectral.HasGap G (1 - ε)} ≤
      N * Real.exp (-δ / 4) + 2 * Real.exp (-(t ^ 2) / 128) := by
  set M := 16 * σ * Real.sqrt (N : ℝ) + 96 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 + t
  have hsub : {G : SimpleGraph (Fin N) | ¬ Spectral.HasGap G (1 - ε)} ⊆
      (⋃ u, {G | Spectral.deg G u < δ}) ∪ {G | M ≤ ‖realAdjMatrix G - expectedAdjMatrix p‖} := by
    intro G hG
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_lt] at hc
    exact hG (hasGap_of_opNorm G _ y hP hδ hc.1 hε ((not_le.1 hc.2).le.trans hM))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ u, (inhomogeneousRandomMeasure (Fin N) p).real {G | Spectral.deg G u < δ}
        ≤ ∑ _u : Fin N, Real.exp (-δ / 4) :=
          Finset.sum_le_sum fun u _ => real_deg_lt_le p u (hdeg u)
      _ = N * Real.exp (-δ / 4) := by simp
  · exact inhomogeneousRandomMeasure_l2_opNorm_adj_sub_expected_two_exp_le p hσ hvar ht

/-! ### The binomial random graph -/

/-- **Spectral gap of `G(m, p)`.** If `2 δ ≤ (m - 1) p` with `δ > 0` and
`16 √p √m + 96 (⌊log₂ m⌋ + 1)² + t ≤ ε δ` with `t ≥ 0`, `ε < 1`, the spectral gap of `G(m, p)` is
below `1 - ε` with probability at most `m e^{-δ/4} + 2 e^{-t²/128}`. -/
theorem binomialRandom_real_not_hasGap_le {m : ℕ} (p : unitInterval) {δ t ε : ℝ} (hδ : 0 < δ)
    (hdeg : 2 * δ ≤ ((m : ℝ) - 1) * p) (ht : 0 ≤ t) (hε : ε < 1)
    (hM : 16 * Real.sqrt p * Real.sqrt (m : ℝ) + 96 * ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 2 + t ≤
      ε * δ) :
    (G(Fin m, p)).real {G | ¬ Spectral.HasGap G (1 - ε)} ≤
      m * Real.exp (-δ / 4) + 2 * Real.exp (-(t ^ 2) / 128) := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom]
  refine real_not_hasGap_le (fun _ => p) (fun _ => 1) (fun h hh => quadForm_expected_const_nonpos
    p h hh) hδ (fun u => ?_) (Real.sqrt_nonneg _) (fun i j _ => ?_) ht hε hM
  · have hm : 1 ≤ m := u.pos
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
    exact hdeg
  · rw [Real.sq_sqrt p.2.1]
    nlinarith [p.2.1, p.2.2]

/-- `⌊log₂ m⌋ + 1 ≤ (8 / c + 1) m^{c/4}` for `m ≥ 1`. -/
theorem natLog_add_one_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ (8 / c + 1) * (m : ℝ) ^ (c / 4) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have hl2 := Real.log_two_gt_d9
  have hlm := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ m) (by positivity : 0 < c / 4)
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ (c / 4) := Real.one_le_rpow hm0 (by positivity)
  have hk : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by nlinarith [(Nat.log 2 m).cast_nonneg (α := ℝ)]
  have : Real.log m ≤ 4 / c * (m : ℝ) ^ (c / 4) := by
    rw [div_div_eq_mul_div] at hlm; linarith [show (m : ℝ) ^ (c / 4) * 4 / c =
      4 / c * (m : ℝ) ^ (c / 4) by ring]
  have e : (8 / c + 1) * (m : ℝ) ^ (c / 4) = 2 * (4 / c * (m : ℝ) ^ (c / 4)) +
      (m : ℝ) ^ (c / 4) := by ring
  push_cast
  linarith

/-- **Spectral gap of `G(m, p)` in the polynomial regime.** For `0 < ε < 1` and `c > 0`, for all
large `m` and every `p` with `m p ≥ m^c`, the spectral gap of `G(m, p)` is below `1 - ε` with
probability at most `(m + 2) e^{-m p / 16}`. -/
theorem eventually_binomialRandom_real_not_hasGap_le {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ p : unitInterval, (m : ℝ) ^ c ≤ m * p →
      (G(Fin m, p)).real {G | ¬ Spectral.HasGap G (1 - ε)} ≤
        (m + 2) * Real.exp (-(m * p) / 16) := by
  set K := max ((152 / ε) ^ 2) (768 * (8 / c + 1) ^ 2 / ε)
  have hK := ((tendsto_rpow_atTop (by positivity : 0 < c / 2)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [hK, eventually_ge_atTop 2] with m hmK hm2 p hp
  simp only [Function.comp_apply] at hmK
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set X := (m : ℝ) * p with hX
  have hhalf : (m : ℝ) ^ c = (m : ℝ) ^ (c / 2) * (m : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ (c / 2) := Real.one_le_rpow hm1 (by positivity)
  have hK1 : (152 / ε) ^ 2 ≤ (m : ℝ) ^ (c / 2) := (le_max_left _ _).trans hmK
  have hK2 : 768 * (8 / c + 1) ^ 2 / ε ≤ (m : ℝ) ^ (c / 2) := (le_max_right _ _).trans hmK
  have hXge : (m : ℝ) ^ (c / 2) * (m : ℝ) ^ (c / 2) ≤ X := hhalf ▸ hp
  have hX1 : (152 / ε) ^ 2 ≤ X := by nlinarith
  have hX0 : 0 ≤ X := le_trans (sq_nonneg _) hX1
  have hsX : 152 / ε ≤ Real.sqrt X := Real.le_sqrt_of_sq_le hX1
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  -- the operator-norm budget
  have hsq : Real.sqrt p * Real.sqrt m = Real.sqrt X := by
    rw [hX, Real.sqrt_mul (by positivity), mul_comm]
  have hs8 : Real.sqrt (8 * X) ≤ 3 * Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hL := natLog_add_one_le hc (by omega : 1 ≤ m)
  have hL2 : ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 2 ≤ (8 / c + 1) ^ 2 * (m : ℝ) ^ (c / 2) := by
    have h0 : (0 : ℝ) ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) := by positivity
    calc ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 2 ≤ ((8 / c + 1) * (m : ℝ) ^ (c / 4)) ^ 2 := by gcongr
      _ = (8 / c + 1) ^ 2 * (m : ℝ) ^ (c / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (c / 4)) 2, ← Real.rpow_mul (by positivity)]
        ring_nf
  have hA : 19 * Real.sqrt X ≤ ε * X / 8 := by
    have : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0).symm
    have h152 : 152 ≤ ε * Real.sqrt X := by rwa [div_le_iff₀' hε0] at hsX
    nlinarith [Real.sqrt_nonneg X]
  have hB : 96 * ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 2 ≤ ε * X / 8 := by
    have h1 : 768 * (8 / c + 1) ^ 2 ≤ ε * (m : ℝ) ^ (c / 2) := by rwa [div_le_iff₀' hε0] at hK2
    nlinarith
  have hbudget : 16 * Real.sqrt p * Real.sqrt (m : ℝ) + 96 * ((Nat.log 2 m + 1 : ℕ) : ℝ) ^ 2 +
      Real.sqrt (8 * X) ≤ ε * (X / 4) := by
    rw [mul_assoc 16, hsq]; nlinarith
  have hdeg : 2 * (X / 4) ≤ ((m : ℝ) - 1) * p := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rw [hX]; nlinarith
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX1
  refine (binomialRandom_real_not_hasGap_le p (by positivity) hdeg (Real.sqrt_nonneg _) hε1
    hbudget).trans (le_of_eq ?_)
  rw [Real.sq_sqrt (by positivity)]
  have e1 : -(X / 4) / 4 = -X / 16 := by ring
  have e2 : -(8 * X) / 128 = -X / 16 := by ring
  rw [e1, e2]; ring

/-- **Spectral gap of `G(n, p)`, with overwhelming probability, in the polynomial regime**: if
`n p_n ≥ n^c` eventually for some `c > 0`, then for every `ε > 0` the spectral gap of
`G(n, p_n)` is at least `1 - ε` with probability `1 - n^{-ω(1)}`. -/
theorem wop_hasGap {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ n * p n) {ε : ℝ} (hε : 0 < ε) :
    WOP p fun _ G => Spectral.HasGap G (1 - ε) := by
  wlog hε1 : ε < 1 generalizing ε
  · refine (this (ε := 1 / 2) (by norm_num) (by norm_num)).mono fun n G hG => ?_
    exact hG.mono (by linarith)
  refine (SuperPolySmall.pow_mul_exp_neg_rpow (c := 1 / 16) (ε := c) (by norm_num) hc 3
    (by norm_num) 1).mono ?_
  filter_upwards [eventually_binomialRandom_real_not_hasGap_le hε hε1 hc, hp,
    eventually_ge_atTop 1] with n hn hpn hn1
  refine (hn (p n) hpn).trans ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  calc ((n : ℝ) + 2) * Real.exp (-(n * p n) / 16) ≤ (3 * (n : ℝ) ^ 1) *
        Real.exp (-(1 / 16 * (n : ℝ) ^ c)) := by
        gcongr
        · linarith
        · linarith
      _ = _ := by ring

/-! ### Induced subgraphs -/

/-- The subgraph of `G(V, q)` induced on a fixed set `S` has spectral gap below `μ` with at most
the probability that `G(|S|, q)` has. -/
theorem binomialRandom_real_not_hasGap_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : unitInterval) (S : Finset V) (μ : ℝ) :
    (G(V, q)).real {G | ¬ Spectral.HasGap (G.induce (S : Set V)) μ} ≤
      (G(Fin S.card, q)).real {H | ¬ Spectral.HasGap H μ} := by
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom V q]
  refine (le_of_eq (real_induce_inhomogeneousRandomMeasure (fun _ => q) (S : Set V)
    {H | ¬ Spectral.HasGap H μ})).trans ?_
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  let e : Fin S.card ≃ (S : Set V) := (Fintype.equivFinOfCardEq hcard).symm
  have hsub : {H : SimpleGraph (S : Set V) | ¬ Spectral.HasGap H μ} ⊆
      SimpleGraph.comap e.toEmbedding ⁻¹' {K | ¬ Spectral.HasGap K μ} :=
    fun H hH hK => hH (Spectral.hasGap_of_comap_equiv H e hK)
  refine (measureReal_mono hsub).trans (le_of_eq ?_)
  rw [← map_measureReal_apply (measurable_comap _) (Set.toFinite _).measurableSet,
    map_comap_inhomogeneousRandomMeasure, ← inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-! ### Random bipartite graphs -/

section Bipartite

variable {N : ℕ}

/-- The edge probabilities of the random bipartite graph with parts `A` and `Aᶜ`: `q` for a pair
crossing between the parts, `0` otherwise. -/
def crossProb (A : Finset (Fin N)) (q : unitInterval) : Sym2 (Fin N) → unitInterval :=
  Sym2.lift ⟨fun i j => if (i ∈ A ↔ j ∈ A) then 0 else q, fun i j => by
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj]⟩

theorem crossProb_apply (A : Finset (Fin N)) (q : unitInterval) (i j : Fin N) :
    crossProb A q s(i, j) = if (i ∈ A ↔ j ∈ A) then 0 else q := by
  simp [crossProb, Sym2.lift_mk]

/-- The indicator of `A` as a real function. -/
def ind (A : Finset (Fin N)) (v : Fin N) : ℝ := if v ∈ A then 1 else 0

theorem expectedAdjMatrix_crossProb (A : Finset (Fin N)) (q : unitInterval) (u v : Fin N) :
    expectedAdjMatrix (crossProb A q) u v = q * (ind A u - ind A v) ^ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [expectedAdjMatrix_apply_of_ne _ huv, crossProb_apply]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, ind]

/-- The expected adjacency matrix of the random bipartite graph has nonpositive quadratic form on
the functions with sum zero. -/
theorem quadForm_expected_crossProb_nonpos (A : Finset (Fin N)) (q : unitInterval)
    (h : Fin N → ℝ) (hh : ∑ v, (1 : ℝ) * h v = 0) :
    ∑ u, ∑ v, expectedAdjMatrix (crossProb A q) u v * h u * h v ≤ 0 := by
  have hsum : ∑ v, h v = 0 := by simpa using hh
  have hind : ∀ v, ind A v ^ 2 = ind A v := fun v => by by_cases hv : v ∈ A <;> simp [ind, hv]
  set a := ∑ v, ind A v * h v
  have key : ∑ u, ∑ v, expectedAdjMatrix (crossProb A q) u v * h u * h v =
      (q : ℝ) * (a * ∑ v, h v - 2 * (a * a) + (∑ v, h v) * a) := by
    have e : ∀ u v, expectedAdjMatrix (crossProb A q) u v * h u * h v =
        (q : ℝ) * ((ind A u * h u) * h v - 2 * ((ind A u * h u) * (ind A v * h v)) +
          h u * (ind A v * h v)) := fun u v => by
      rw [expectedAdjMatrix_crossProb]
      have hu := hind u; have hv := hind v
      linear_combination (q : ℝ) * h u * h v * (hu + hv)
    have hexp : a * ∑ v, h v - 2 * (a * a) + (∑ v, h v) * a = ∑ u, ∑ v,
        ((ind A u * h u) * h v - 2 * ((ind A u * h u) * (ind A v * h v)) +
          h u * (ind A v * h v)) := by
      simp only [a]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => e u v
  rw [key, hsum]
  have : (0 : ℝ) ≤ q := q.2.1
  nlinarith [sq_nonneg a]

theorem sum_crossProb (A : Finset (Fin N)) (q : unitInterval) (u : Fin N) :
    ∑ v ∈ univ.erase u, (crossProb A q s(u, v) : ℝ) =
      q * (if u ∈ A then (Aᶜ.card : ℝ) else A.card) := by
  rw [Finset.sum_erase _ (by simp [crossProb_apply])]
  simp only [crossProb_apply]
  have e : ∀ v, ((if (u ∈ A ↔ v ∈ A) then 0 else q : unitInterval) : ℝ) =
      if (u ∈ A ↔ v ∈ A) then 0 else (q : ℝ) := fun v => by split_ifs <;> simp
  simp only [e, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    nsmul_eq_mul]
  rw [mul_comm]
  congr 1
  by_cases hu : u ∈ A
  · simp only [hu, true_iff, ite_true]
    congr 2; ext v; simp
  · simp only [hu, false_iff, ite_false, not_not]
    congr 2; ext v; simp

/-- **Spectral gap of a random bipartite graph.** Let the crossing pairs between `A` and `Aᶜ`
be edges independently with probability `q`, with `2 δ ≤ q |A|`, `2 δ ≤ q |Aᶜ|`, `δ > 0`,
`q (1 - q) ≤ σ²`. If `16 σ √N + 96 (⌊log₂ N⌋ + 1)² + t ≤ ε δ` with `t ≥ 0`, `ε < 1`, the spectral
gap is below `1 - ε` with probability at most `N e^{-δ/4} + 2 e^{-t²/128}`. -/
theorem crossProb_real_not_hasGap_le (A : Finset (Fin N)) (q : unitInterval) {δ σ t ε : ℝ}
    (hδ : 0 < δ) (hA : 2 * δ ≤ q * A.card) (hAc : 2 * δ ≤ q * Aᶜ.card) (hσ : 0 ≤ σ)
    (hvar : (q : ℝ) * (1 - q) ≤ σ ^ 2) (ht : 0 ≤ t) (hε : ε < 1)
    (hM : 16 * σ * Real.sqrt (N : ℝ) + 96 * ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 + t ≤ ε * δ) :
    (inhomogeneousRandomMeasure (Fin N) (crossProb A q)).real
        {G | ¬ Spectral.HasGap G (1 - ε)} ≤
      N * Real.exp (-δ / 4) + 2 * Real.exp (-(t ^ 2) / 128) := by
  refine real_not_hasGap_le _ (fun _ => 1) (fun h hh => quadForm_expected_crossProb_nonpos A q h
    hh) hδ (fun u => ?_) hσ (fun i j _ => ?_) ht hε hM
  · rw [sum_crossProb]
    split_ifs
    · exact hAc
    · exact hA
  · rw [crossProb_apply]
    split_ifs
    · simp [sq_nonneg]
    · exact hvar

end Bipartite

end TopComb.RandomGraph
