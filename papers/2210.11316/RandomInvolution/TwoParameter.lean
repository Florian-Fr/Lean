module

public import TopComb.Probability.RandomGraph.Spectral
public import TopComb.Probability.RandomGraph.Tail

@[expose] public section

/-!
# The two-parameter random graph and Lemma 18

The two-parameter random graph `G(n; p₀, p₁)` of arXiv:2210.11316, §6: each vertex of `[n]` is
kept independently with probability `p₀`, and each pair of kept vertices is an edge independently
with probability `p₁`. It is a measure on graphs on `Fin n` whose vertices that are not kept are
isolated (`twoParam`); isolated vertices do not change the spectral gap
(`TopComb.Spectral.hasGap_of_induce`).

`lemma_18` is Lemma 18 in the polynomial regime `n p₀ p₁ ≥ n^c`: the spectral gap is at least
`1 - ε` with probability `1 - n^{-ω(1)}`. `lemma_18_connected` is its connectivity statement in the
same regime: the graph on the random vertex set is connected with probability `1 - n^{-ω(1)}`.
-/

noncomputable section

open MeasureTheory Finset Filter TopComb TopComb.RandomGraph SimpleGraph

namespace RandomInvolution

/-- The graph with the edges of `G` that have both ends in `S`. -/
def restrictTo {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- The probability that a vertex is kept (`true`) or not (`false`). -/
def keepWeight (p₀ : unitInterval) (b : Bool) : ℝ := if b then (p₀ : ℝ) else 1 - p₀

/-- The vertices kept by a selection `τ`. -/
def kept {n : ℕ} (τ : Fin n → Bool) : Finset (Fin n) := univ.filter fun w => τ w = true

/-- **The two-parameter random graph `G(n; p₀, p₁)`**: the vertex set is a random subset `S` of
`[n]` containing each vertex independently with probability `p₀`; given `S`, the graph is
`G(S, p₁)`. The vertices outside `S` are isolated vertices of the graph on `Fin n`. -/
def twoParam (n : ℕ) (p₀ p₁ : unitInterval) : Measure (SimpleGraph (Fin n)) :=
  Measure.sum fun τ : Fin n → Bool => ENNReal.ofReal (∏ w, keepWeight p₀ (τ w)) •
    (G(Fin n, p₁)).map (restrictTo (kept τ))

theorem keepWeight_nonneg (p₀ : unitInterval) (b : Bool) : 0 ≤ keepWeight p₀ b := by
  cases b
  · simpa [keepWeight] using p₀.2.2
  · simpa [keepWeight] using p₀.2.1

theorem sum_keepWeight (p₀ : unitInterval) : ∑ b, keepWeight p₀ b = 1 := by
  simp [keepWeight]

theorem sum_prod_keepWeight (n : ℕ) (p₀ : unitInterval) :
    ∑ τ : Fin n → Bool, ∏ w, keepWeight p₀ (τ w) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun _ b => keepWeight p₀ b)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [keepWeight]

theorem twoParam_real (n : ℕ) (p₀ p₁ : unitInterval) (E : Set (SimpleGraph (Fin n))) :
    (twoParam n p₀ p₁).real E = ∑ τ : Fin n → Bool, (∏ w, keepWeight p₀ (τ w)) *
      (G(Fin n, p₁)).real (restrictTo (kept τ) ⁻¹' E) := by
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [measureReal_def, twoParam, Measure.sum_apply _ hE, tsum_fintype,
    ENNReal.toReal_sum fun τ _ => ?_]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun w _ => keepWeight_nonneg p₀ (τ w)),
      ← measureReal_def, map_measureReal_apply (measurable_of_finite _) hE]
  · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

instance (n : ℕ) (p₀ p₁ : unitInterval) : IsProbabilityMeasure (twoParam n p₀ p₁) := by
  refine ⟨?_⟩
  rw [twoParam, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun τ _ =>
    Finset.prod_nonneg fun w _ => keepWeight_nonneg p₀ (τ w), sum_prod_keepWeight,
    ENNReal.ofReal_one]

theorem induce_restrictTo {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    (restrictTo S G).induce (S : Set (Fin n)) = G.induce (S : Set (Fin n)) := by
  ext u v
  simp [restrictTo]

/-- A spectral gap of the subgraph induced on `S` is one of `restrictTo S G`. -/
theorem hasGap_restrictTo {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) {μ : ℝ}
    (h : Spectral.HasGap (G.induce (S : Set (Fin n))) μ) :
    Spectral.HasGap (restrictTo S G) μ :=
  Spectral.hasGap_of_induce (restrictTo S G) S (fun _ _ h => h.2.1) (by rwa [induce_restrictTo])

/-- **Lemma 18 of arXiv:2210.11316, in the polynomial regime.** If `n p₀ p₁ ≥ n^c` eventually for
some `c > 0`, then for every `ε > 0` the two-parameter random graph `G(n; p₀, p₁)` has spectral
gap at least `1 - ε` with probability `1 - n^{-ω(1)}`. -/
theorem lemma_18 {c : ℝ} (hc : 0 < c) {p₀ p₁ : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ n * p₀ n * p₁ n) {ε : ℝ} (hε : 0 < ε) :
    SuperPolySmall fun n =>
      (twoParam n (p₀ n) (p₁ n)).real {G | ¬ Spectral.HasGap G (1 - ε)} := by
  wlog hε1 : ε < 1 generalizing ε
  · refine (this (ε := 1 / 2) (by norm_num) (by norm_num)).mono (Eventually.of_forall
      fun n => measureReal_mono fun G hG h => hG (h.mono (by linarith)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (eventually_binomialRandom_real_not_hasGap_le hε hε1 (by positivity : 0 < c / 2))
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (c / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine (SuperPolySmall.pow_mul_exp_neg_rpow (c := 1 / 64) (ε := c) (by norm_num) hc 4
    (by norm_num) 1).mono ?_
  filter_upwards [hp, eventually_ge_atTop 1, hlim.eventually_ge_atTop 4,
    hlim.eventually_ge_atTop (2 * Real.sqrt M₀)] with n hpn hn1 hn4 hnM
  set q₀ : ℝ := (p₀ n : ℝ)
  set q₁ : ℝ := (p₁ n : ℝ)
  have hq₀ : 0 ≤ q₀ := (p₀ n).2.1
  have hq₀1 : q₀ ≤ 1 := (p₀ n).2.2
  have hq₁ : 0 ≤ q₁ := (p₁ n).2.1
  have hq₁1 : q₁ ≤ 1 := (p₁ n).2.2
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set X := (n : ℝ) * q₀ * q₁ with hX
  have hhalf : (n : ℝ) ^ c = (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hX0 : X ≤ n * q₀ := by rw [hX]; exact mul_le_of_le_one_right (by positivity) hq₁1
  set a : ℝ := n * q₀ / 4
  set B : ℝ := ((n : ℝ) + 2) * Real.exp (-X / 64)
  have hB : 0 ≤ B := by positivity
  -- the bound for one selection
  have hterm : ∀ τ : Fin n → Bool,
      (G(Fin n, p₁ n)).real (restrictTo (kept τ) ⁻¹' {G | ¬ Spectral.HasGap G (1 - ε)}) ≤
        (if (((univ.filter fun w => τ w ∈ ({true} : Finset Bool)).card : ℕ) : ℝ) ≤ a then 1
          else 0) + B := by
    intro τ
    have hk : kept τ = univ.filter fun w => τ w ∈ ({true} : Finset Bool) := by
      ext w; simp [kept]
    split_ifs with hcard
    · exact (measureReal_le_one).trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      rw [not_le] at hcard
      set m := (kept τ).card with hm
      rw [← hk, ← hm] at hcard
      have hmn : (m : ℝ) ≤ n := by
        have := Finset.card_le_univ (kept τ)
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hmX : X / 4 ≤ m * q₁ := by
        have : a * q₁ ≤ m * q₁ := mul_le_mul_of_nonneg_right hcard.le hq₁
        simp only [a] at this; rw [hX]; linarith
      have hsq : (n : ℝ) ^ c ≤ X := hpn
      have hm0 : (M₀ : ℝ) ≤ m := by
        have h1 : (2 * Real.sqrt M₀) ^ 2 ≤ (n : ℝ) ^ c := by
          rw [hhalf, ← sq]; gcongr
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        have : X / 4 ≤ m := by nlinarith
        linarith
      have hmc : (m : ℝ) ^ (c / 2) ≤ m * q₁ := by
        have h1 : (m : ℝ) ^ (c / 2) ≤ (n : ℝ) ^ (c / 2) :=
          Real.rpow_le_rpow (by positivity) hmn (by positivity)
        have h2 : 4 * (n : ℝ) ^ (c / 2) ≤ (n : ℝ) ^ c := by rw [hhalf]; nlinarith
        linarith
      have hF := hM₀ m (by exact_mod_cast hm0) (p₁ n) hmc
      have hsub : restrictTo (kept τ) ⁻¹' {G | ¬ Spectral.HasGap G (1 - ε)} ⊆
          {G | ¬ Spectral.HasGap (G.induce (kept τ : Set (Fin n))) (1 - ε)} :=
        fun G hG h => hG (hasGap_restrictTo _ G h)
      refine (measureReal_mono hsub).trans
        ((binomialRandom_real_not_hasGap_induce_le (p₁ n) (kept τ) (1 - ε)).trans
          (hF.trans ?_))
      show ((m : ℝ) + 2) * Real.exp (-(m * q₁) / 16) ≤ B
      exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (by linarith)
  rw [twoParam_real]
  calc ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
        (G(Fin n, p₁ n)).real (restrictTo (kept τ) ⁻¹' {G | ¬ Spectral.HasGap G (1 - ε)})
      ≤ ∑ τ : Fin n → Bool, ((∏ w, keepWeight (p₀ n) (τ w)) *
          (if (((univ.filter fun w => τ w ∈ ({true} : Finset Bool)).card : ℕ) : ℝ) ≤ a then 1
            else 0) + (∏ w, keepWeight (p₀ n) (τ w)) * B) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hterm τ)
          (Finset.prod_nonneg fun w _ => keepWeight_nonneg _ _)
    _ ≤ Real.exp (a - n * q₀ / 2) + B := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_keepWeight, one_mul]
        gcongr
        have := sum_prod_mul_ite_card_le_le (W := Fin n) (keepWeight (p₀ n))
          (keepWeight_nonneg _) (sum_keepWeight _) {true} a
        simpa [keepWeight, Fintype.card_fin] using this
    _ ≤ 4 * (n : ℝ) ^ 1 * Real.exp (-(1 / 64 * (n : ℝ) ^ c)) := by
        have e1 : Real.exp (a - n * q₀ / 2) ≤ Real.exp (-X / 64) := by
          gcongr; simp only [a]; nlinarith
        have e2 : Real.exp (-X / 64) ≤ Real.exp (-(1 / 64 * (n : ℝ) ^ c)) := by
          gcongr; linarith [show (n : ℝ) ^ c ≤ X from hpn]
        have hexp : 0 ≤ Real.exp (-(1 / 64 * (n : ℝ) ^ c)) := (Real.exp_pos _).le
        simp only [B, pow_one]
        nlinarith [Real.exp_pos (-X / 64)]

/-- **Lemma 18 of arXiv:2210.11316, connectivity, in the polynomial regime.** If
`n p₀ p₁ ≥ n^c` eventually for some `c > 0`, then the two-parameter random graph `G(n; p₀, p₁)`,
as a graph on its random vertex set `S` (the kept vertices), is connected with probability
`1 - n^{-ω(1)}`: the probability that `G(S, p₁)` is not connected, averaged over `S`, is
superpolynomially small. -/
theorem lemma_18_connected {c : ℝ} (hc : 0 < c) {p₀ p₁ : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ n * p₀ n * p₁ n) :
    SuperPolySmall fun n => ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
      (G(Fin n, p₁ n)).real {G | ¬ (G.induce (kept τ : Set (Fin n))).Connected} := by
  refine (SuperPolySmall.pow_mul_exp_neg_rpow (c := 1 / 64) (ε := c) (by norm_num) hc 2
    (by norm_num) 2).mono ?_
  filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
  set q₀ : ℝ := (p₀ n : ℝ)
  set q₁ : ℝ := (p₁ n : ℝ)
  have hq₀ : 0 ≤ q₀ := (p₀ n).2.1
  have hq₁ : 0 ≤ q₁ := (p₁ n).2.1
  have hq₁1 : q₁ ≤ 1 := (p₁ n).2.2
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set X := (n : ℝ) * q₀ * q₁ with hX
  set a : ℝ := n * q₀ / 4
  set B : ℝ := (n : ℝ) ^ 2 * Real.exp (-X / 64)
  have hB : 0 ≤ B := by positivity
  -- the bound for one selection
  have hterm : ∀ τ : Fin n → Bool,
      (G(Fin n, p₁ n)).real {G | ¬ (G.induce (kept τ : Set (Fin n))).Connected} ≤
        (if (((univ.filter fun w => τ w ∈ ({true} : Finset Bool)).card : ℕ) : ℝ) ≤ a then 1
          else 0) + B := by
    intro τ
    have hk : kept τ = univ.filter fun w => τ w ∈ ({true} : Finset Bool) := by
      ext w; simp [kept]
    split_ifs with hcard
    · exact (measureReal_le_one).trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      rw [not_le] at hcard
      set m := (kept τ).card with hm
      rw [← hk, ← hm] at hcard
      have hmn : (m : ℝ) ≤ n := by
        have := Finset.card_le_univ (kept τ)
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hmX : X / 4 ≤ m * q₁ := by
        have : a * q₁ ≤ m * q₁ := mul_le_mul_of_nonneg_right hcard.le hq₁
        simp only [a] at this; rw [hX]; linarith
      have hm0 : 0 < m := by
        have : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hcard
        exact_mod_cast this
      obtain ⟨v, hv⟩ := Finset.card_pos.1 hm0
      have : Nonempty (kept τ : Set (Fin n)) := ⟨⟨v, hv⟩⟩
      have h := real_not_connected_induce_le (fun _ => p₁ n) (kept τ : Set (Fin n)) (p₁ n)
        (fun _ _ _ _ _ => rfl)
      rw [inhomogeneousRandomMeasure_const_eq_binomialRandom] at h
      refine h.trans ?_
      have hcardS : (Fintype.card (kept τ : Set (Fin n)) : ℝ) = m := by
        simp [m]
      rw [hcardS]
      have hX0 : 0 ≤ X := by positivity
      have hexp : -(q₁ * m / 2) ≤ -X / 64 := by nlinarith
      have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hmn 2
      exact mul_le_mul hm2 (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
  calc ∑ τ : Fin n → Bool, (∏ w, keepWeight (p₀ n) (τ w)) *
        (G(Fin n, p₁ n)).real {G | ¬ (G.induce (kept τ : Set (Fin n))).Connected}
      ≤ ∑ τ : Fin n → Bool, ((∏ w, keepWeight (p₀ n) (τ w)) *
          (if (((univ.filter fun w => τ w ∈ ({true} : Finset Bool)).card : ℕ) : ℝ) ≤ a then 1
            else 0) + (∏ w, keepWeight (p₀ n) (τ w)) * B) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hterm τ)
          (Finset.prod_nonneg fun w _ => keepWeight_nonneg _ _)
    _ ≤ Real.exp (a - n * q₀ / 2) + B := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_keepWeight, one_mul]
        gcongr
        have := sum_prod_mul_ite_card_le_le (W := Fin n) (keepWeight (p₀ n))
          (keepWeight_nonneg _) (sum_keepWeight _) {true} a
        simpa [keepWeight, Fintype.card_fin] using this
    _ ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(1 / 64 * (n : ℝ) ^ c)) := by
        have e1 : Real.exp (a - n * q₀ / 2) ≤ Real.exp (-X / 64) := by
          have hXq : X ≤ n * q₀ := by rw [hX]; exact mul_le_of_le_one_right (by positivity) hq₁1
          gcongr; simp only [a]; nlinarith
        have e2 : Real.exp (-X / 64) ≤ Real.exp (-(1 / 64 * (n : ℝ) ^ c)) := by
          gcongr; linarith [show (n : ℝ) ^ c ≤ X from hpn]
        have hexp : 0 ≤ Real.exp (-(1 / 64 * (n : ℝ) ^ c)) := (Real.exp_pos _).le
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1'
        simp only [B]
        nlinarith [Real.exp_pos (-X / 64)]

end RandomInvolution
