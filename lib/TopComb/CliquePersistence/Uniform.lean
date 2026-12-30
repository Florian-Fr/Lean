module

public import TopComb.CliquePersistence.Condition

/-!
# Simultaneous estimates for common neighborhoods

At probability `p = n⁻ᵅ`, when `α j < 1`, every set of `j` vertices has polynomially
many common neighbors. When `α (j+1) < 1`, the induced graphs also have a spectral
gap arbitrarily close to one.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology SimpleGraph
open scoped Classical

namespace TopComb.CliquePersistence
open RandomGraph

namespace Dense

/-- A union bound over all vertex sets of a prescribed size. -/
theorem wop_sets {p : ℕ → unitInterval} (j : ℕ)
    (F : ∀ n, Finset (Fin n) → SimpleGraph (Fin n) → Prop) {q : ℕ → ℝ} (hq : SuperPolySmall q)
    (hf : ∀ᶠ n in atTop, ∀ A, #A = j → (G(Fin n, p n)).real {G | ¬ F n A G} ≤ q n) :
    WOP p fun n G => ∀ A, #A = j → F n A G := by
  let S (n : ℕ) := powersetCard j (univ : Finset (Fin n))
  have hc : ∀ᶠ n in atTop, Fintype.card ↥(S n) ≤ 1 * n ^ j :=
    Eventually.of_forall fun n => by simpa [S] using Nat.choose_le_pow n j
  refine (WOP.forall_of_card_le (p := p) (ι := fun n => ↥(S n))
    (P := fun n i => F n i.val) hq 1 j hc ?_).mono ?_
  · exact hf.mono fun _ hn i => hn _ (mem_powersetCard.mp i.property).2
  · exact fun _ _ h A hA => h ⟨A, mem_powersetCard.mpr ⟨subset_univ _, hA⟩⟩

/-- Polynomial lower bound for half the expected number of neighbors, optionally
multiplied by a power of the edge probability. -/
theorem growth (j l : ℕ) {α c : ℝ} (ha : 0 ≤ α) (hc : 0 < c)
    (he : c + c = 1 - α * (j + l : ℕ)) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c ≤ ((n - j : ℕ) : ℝ) * (pw α n : ℝ) ^ (j + l) / 2 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 4, eventually_ge_atTop (2 * j + 1)] with n h4 hn
  have h1 : 1 ≤ n := by omega
  have h0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hn' : (2 : ℝ) * j ≤ n := by exact_mod_cast (by omega : 2 * j ≤ n)
  have hx : (n : ℝ) ^ c * (n : ℝ) ^ c = n * (pw α n : ℝ) ^ (j + l) := by
    rw [← Real.rpow_add h0, he, sub_eq_add_neg, Real.rpow_add h0, Real.rpow_one,
      pw_pow ha h1, mul_comm α]
  rw [Nat.cast_sub (by omega : j ≤ n)]
  have hmul := mul_le_mul_of_nonneg_right hn'
    (pow_nonneg (pw α n).property.1 (j + l))
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h0.le c)]

/-- Common neighborhood sizes simultaneously exceed the polynomial threshold. -/
theorem sizes (j l : ℕ) {α c : ℝ} (ha : 0 ≤ α) (hc : 0 < c)
    (he : c + c = 1 - α * (j + l : ℕ)) :
    WOP (pw α) fun n G => ∀ A, #A = j → (n : ℝ) ^ c < #(pool A G) * (pw α n : ℝ) ^ l := by
  refine wop_sets j (fun n A G => (n : ℝ) ^ c < #(pool A G) * (pw α n : ℝ) ^ l)
    (SuperPolySmall.exp_neg_rpow (c := 1 / 4) (by norm_num) hc) ?_
  filter_upwards [growth j l ha hc he, eventually_ge_atTop 1] with n hn h1 A hA
  rw [pow_add, ← mul_assoc, mul_div_right_comm] at hn
  have h0 : (0 : ℝ) < pw α n := by
    rw [pw_coe ha h1]
    positivity
  have htail := pool_lower_tail (pw α n) A
  rw [card_compl, Fintype.card_fin, hA] at htail
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (htail.trans ?_)
  · intro G hG
    exact le_of_mul_le_mul_right ((not_lt.mp hG).trans hn) (pow_pos h0 _)
  · have hp := pow_le_one₀ h0.le (pw α n).property.2 (n := l)
    have hz := hn.trans (mul_le_of_le_one_right (by positivity) hp)
    exact Real.exp_le_exp.mpr (by linarith)

/-- Overwhelming probability of a simultaneous gap for all common-neighborhood graphs. -/
theorem gaps (j : ℕ) {α ε : ℝ} (ha : 0 ≤ α) (hlt : α * (j + 1) < 1)
    (he0 : 0 < ε) (he1 : ε < 1) :
    WOP (pw α) fun _ G => ∀ A, #A = j →
      Spectral.HasGap (G.induce (pool A G : Set _)) (1 - ε) := by
  let c := (1 - α * (j + 1)) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hs := sizes j 1 ha hc (by push_cast; dsimp [c]; ring)
  let q (n : ℕ) := 3 * (n : ℝ) ^ 1 * Real.exp (-(1 / 16 * (n : ℝ) ^ c))
  have hq : SuperPolySmall q :=
    SuperPolySmall.pow_mul_exp_neg_rpow (by norm_num) hc 3 (by norm_num) 1
  have hgood : WOP (pw α) fun n G => ∀ A, #A = j →
      (n : ℝ) ^ c / (pw α n : ℝ) < #(pool A G) →
      Spectral.HasGap (G.induce (pool A G : Set _)) (1 - ε) := by
    refine wop_sets j (fun n A G => (n : ℝ) ^ c / (pw α n : ℝ) < #(pool A G) →
      Spectral.HasGap (G.induce (pool A G : Set _)) (1 - ε)) hq ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (eventually_binomialRandom_real_not_hasGap_le he0 he1 hc)
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop atTop :=
      (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop N, eventually_ge_atTop 1] with n hn h1 A _
    have h0 : (0 : ℝ) < pw α n := by rw [pw_coe ha h1]; positivity
    simp only [not_imp]
    refine pool_gap_le _ A _ _ _ (by unfold q; positivity) ?_
    intro m hm hm'
    rw [Fintype.card_fin] at hm
    have hm0 : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hx := (div_lt_iff₀ h0).mp hm'
    have hNm : N ≤ m := by
      have := hn.trans (hx.le.trans (mul_le_of_le_one_right (by positivity)
        (pw α n).property.2))
      exact_mod_cast this
    refine (hN m hNm _ ((Real.rpow_le_rpow (by positivity) hm0 hc.le).trans hx.le)).trans ?_
    have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
    unfold q
    gcongr <;> linarith
  refine (hs.and hgood).mono fun n G h A hA => h.2 A hA ?_
  have hz := h.1 A hA
  rw [pow_one] at hz
  have hp : (0 : ℝ) < pw α n := by
    by_contra! hn
    exact hz.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans
      (Real.rpow_nonneg (by positivity) _))
  exact (div_lt_iff₀ hp).mpr hz

end Dense
end TopComb.CliquePersistence
