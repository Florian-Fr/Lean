module

public import TopComb.SphericalCodes.Delsarte
public import TopComb.SphericalCodes.Rate
public import TopComb.Rips.Angular
public import TopComb.SphericalCodes.NearOrthogonal
public import TopComb.SphericalCodes.Zonal

@[expose] public section

/-!
# The Kabatiansky–Levenshtein bound at a fixed angle

For `0 < δ < π/2` and `b > klRate (sin δ)`, every spherical code in `S^d` with
minimum angle `δ` eventually has at most `e^{bd}` points (`kabatiansky_levenshtein`).

The proof applies the linear programming bound `Zonal.sphere_lp` with the
Kabatiansky–Levenshtein parameters. Write `σ = sin δ`, `κ₀ = (1 - σ)/(2σ)` and
`n = d + 1`. For `κ₁ > κ₀` and `λ` slightly above `cos δ`, the truncated eigenvector of
the Jacobi matrix stops within degree `κ₁ n + O(1)` (`Zonal.four_al_ga`). So a code
has at most `(κ₂ n + 1) e^{n · ent κ₂}` points for any `κ₂ > κ₁` and large `n`, where
`ent κ` is the growth rate of `C(n - 1 + κ n, κ n)`. Finally `ent κ₀ = klRate σ`.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/KabatianskyLevenshtein.lean`.
-/

noncomputable section
namespace TopComb.Rips

open Filter Topology Real Finset Examples InnerProductGeometry

/-- A slightly smaller angle still has rate below `b`. -/
theorem smaller {t b : ℝ} (ht : 0 < t) (ht' : t < π/2) (hb : klRate (sin t) < b) :
    ∃ s,0 < s ∧ s < t ∧ klRate (sin s) < b := by
  have hp := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have h₁ : sin t < 1 := lt_of_lt_of_eq (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl ht') sin_pi_div_two
  have hq : (1-sin t)/(1+sin t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hf : ContinuousAt (fun x => klRate (sin x)) t := by
    unfold klRate binEntropy;fun_prop (disch := positivity)
  have he := hf.eventually_lt continuousAt_const hb
  obtain ⟨s,hs,hs',hs''⟩ := ((show ∀ᶠ x : ℝ in 𝓝[<] t,x < t from self_mem_nhdsWithin).and
    (((lt_mem_nhds ht).and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hs',hs,hs''⟩

/-- The exponential growth rate of `C((1 + κ) n, κ n)`. -/
def ent (κ : ℝ) := (1 + κ) * binEntropy (κ / (1 + κ))

theorem ent_eq {κ : ℝ} (hκ : 0 < κ) :
    ent κ = -(κ * log (κ / (1 + κ))) - log (1 - κ / (1 + κ)) := by
  have h : (1 : ℝ) + κ ≠ 0 := by positivity
  have e : 1 - κ / (1 + κ) = 1 / (1 + κ) := by field_simp; ring
  have e1 : (1 + κ) * (κ / (1 + κ)) = κ := by field_simp
  have e2 : (1 + κ) * (1 / (1 + κ)) = 1 := by field_simp
  unfold ent binEntropy
  rw [e]
  linear_combination (-log (κ / (1 + κ))) * e1 + (-log (1 / (1 + κ))) * e2

theorem klRate_eq_ent {σ : ℝ} (h0 : 0 < σ) : klRate σ = ent ((1 - σ) / (2 * σ)) := by
  have e1 : 1 + (1 - σ) / (2 * σ) = (1 + σ) / (2 * σ) := by field_simp; ring
  have e2 : (1 - σ) / (2 * σ) / ((1 + σ) / (2 * σ)) = (1 - σ) / (1 + σ) := by
    field_simp
  unfold klRate ent
  rw [e1, e2]

/-- One term of the binomial expansion of `(p + (1 - p))^(a + k)`. -/
theorem choose_mul_pow_le (a k : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((a + k).choose k : ℝ) * p ^ k * (1 - p) ^ a ≤ 1 := by
  have hk : k ∈ range (a + k + 1) := mem_range.mpr (by omega)
  calc ((a + k).choose k : ℝ) * p ^ k * (1 - p) ^ a
      = p ^ k * (1 - p) ^ (a + k - k) * ((a + k).choose k : ℝ) := by
        rw [Nat.add_sub_cancel]; ring
    _ ≤ ∑ m ∈ range (a + k + 1), p ^ m * (1 - p) ^ (a + k - m) * ((a + k).choose m : ℝ) :=
        single_le_sum (f := fun m => p ^ m * (1 - p) ^ (a + k - m) * ((a + k).choose m : ℝ))
          (fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))
            (Nat.cast_nonneg _)) hk
    _ = 1 := by rw [← add_pow, show p + (1 - p) = 1 by ring, one_pow]

theorem choose_le_exp {κ N : ℝ} (hκ : 0 < κ) {a k : ℕ} (ha : (a : ℝ) ≤ N)
    (hk : (k : ℝ) ≤ κ * N) : ((a + k).choose k : ℝ) ≤ exp (N * ent κ) := by
  have hE := ent_eq hκ
  set p := κ / (1 + κ) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by positivity)]; linarith
  have h := choose_mul_pow_le a k hp0.le hp1.le
  have ek : p ^ k = exp (k * log p) := by rw [exp_nat_mul, exp_log hp0]
  have ea : (1 - p) ^ a = exp (a * log (1 - p)) := by
    rw [exp_nat_mul, exp_log (by linarith)]
  rw [ek, ea, mul_assoc, ← exp_add] at h
  have hlp : log p ≤ 0 := log_nonpos hp0.le hp1.le
  have hlq : log (1 - p) ≤ 0 := log_nonpos (by linarith) (by linarith)
  set X := (k : ℝ) * log p + a * log (1 - p)
  calc ((a + k).choose k : ℝ) = (a + k).choose k * exp X * exp (-X) := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ ≤ 1 * exp (-X) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ ≤ exp (N * ent κ) := by
        rw [one_mul, exp_le_exp, hE]
        nlinarith [mul_le_mul_of_nonpos_right hk hlp, mul_le_mul_of_nonpos_right ha hlq]

theorem sum_choose_le {n K : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) (hK : (K : ℝ) + 1 ≤ κ * n) :
    ∑ k ∈ range (K + 2), ((n + k - 1).choose k : ℝ) ≤ (K + 2) * exp (n * ent κ) := by
  calc ∑ k ∈ range (K + 2), ((n + k - 1).choose k : ℝ)
      ≤ ∑ _k ∈ range (K + 2), exp (n * ent κ) := by
        apply sum_le_sum
        intro k hk
        have hk' : k ≤ K + 1 := by have := mem_range.mp hk; omega
        rw [show n + k - 1 = (n - 1) + k by omega]
        apply choose_le_exp hκ
        · exact_mod_cast Nat.sub_le n 1
        · have : (k : ℝ) ≤ K + 1 := by exact_mod_cast hk'
          linarith
    _ = (K + 2) * exp (n * ent κ) := by simp

theorem lin_le_exp (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, A * x ≤ exp (ε * x) := by
  filter_upwards [eventually_ge_atTop (4 * |A| / ε ^ 2), eventually_ge_atTop 0] with x hx h0
  have h1 := add_one_le_exp (ε * x / 2)
  have h2 : exp (ε * x) = exp (ε * x / 2) ^ 2 := by
    rw [pow_two, ← exp_add]; congr 1; ring
  have h3 : 4 * |A| ≤ ε ^ 2 * x := by rw [div_le_iff₀ (by positivity)] at hx; linarith
  have h4 : A * x ≤ |A| * x := mul_le_mul_of_nonneg_right (le_abs_self A) h0
  have h5 : |A| * x ≤ (ε * x / 2) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h3 h0]
  have h6 : (ε * x / 2) ^ 2 ≤ exp (ε * x / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

/-- The linear programming bound at the Kabatiansky–Levenshtein parameters. -/
theorem lp_count {n : ℕ} (hn : 3 ≤ n) {s lam ρ κ₁ κ₂ : ℝ} {m : ℕ}
    (hs0 : 0 ≤ s) (hsl : s < lam) (hlam1 : lam ≤ 1) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hρ0 : 0 ≤ ρ) (hlam : lam ^ 2 ≤ ρ * (1 - 1 / (1 + 2 * κ₁) ^ 2))
    (hm : ρ ^ (m + 1) ≤ κ₁ / (2 * κ₁ + 1) / 2)
    (h2 : 2 ≤ κ₁ * n) (h3 : κ₁ * n + m + 3 ≤ κ₂ * n)
    (C : Finset (Fin n → ℝ)) (hC : ∀ x ∈ C, Zonal.sq x = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∑ i, x i * y i ≤ s) :
    (C.card : ℝ) * (lam - s) ≤ (κ₂ * n + 1) * exp (n * ent κ₂) := by
  have hn2 : 2 ≤ n := by omega
  set J := ⌈κ₁ * n⌉₊ with hJ
  have hJ1 : κ₁ * n ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < κ₁ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJ3 : 2 ≤ J := by exact_mod_cast (show (2 : ℝ) ≤ J by linarith)
  obtain ⟨K, hK, hb⟩ := Zonal.sphere_lp (δ := 1 - ρ) (J := J) (m := m) hn
    (hsl.le.trans hlam1) hsl hlam1 (by linarith) (by omega)
    (by
      rw [sub_sub_cancel]
      linarith [Zonal.ga_lower hn2 hκ₁ hJ1 (by omega)])
    (by
      intro j hj1 _
      rw [sub_sub_cancel]
      have hj : κ₁ * n ≤ j := hJ1.trans (by exact_mod_cast hj1)
      have h4 := Zonal.four_al_ga hn hκ₁ hj (by omega)
      calc lam ^ 2 ≤ ρ * (1 - 1 / (1 + 2 * κ₁) ^ 2) := hlam
        _ ≤ ρ * (4 * Zonal.al n (j - 1) * Zonal.ga n (j + 1)) :=
            mul_le_mul_of_nonneg_left h4 hρ0
        _ = 4 * ρ * Zonal.al n (j - 1) * Zonal.ga n (j + 1) := by ring)
    C hC hsep
  have hK' : (K : ℝ) ≤ J + m + 1 := by exact_mod_cast hK
  have hsum := sum_choose_le (n := n) (K := K) (by omega) hκ₂ (by linarith)
  have hnn : 0 ≤ ∑ k ∈ range (K + 2), ((n + k - 1).choose k : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs1 : (1 - s) * ∑ k ∈ range (K + 2), ((n + k - 1).choose k : ℝ) ≤
      ∑ k ∈ range (K + 2), ((n + k - 1).choose k : ℝ) := by nlinarith
  calc (C.card : ℝ) * (lam - s) ≤ (K + 2) * exp (n * ent κ₂) := hb.trans (hs1.trans hsum)
    _ ≤ (κ₂ * n + 1) * exp (n * ent κ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- The Kabatiansky–Levenshtein parameters. Here `s = cos δ`, `σ = sin δ` and
`σ₂ = sin δ₂` for a slightly smaller angle `δ₂` with `klRate σ₂ < b`. -/
theorem kl_params {s σ σ₂ b : ℝ} (hs0 : 0 < s) (hss : s ^ 2 + σ ^ 2 = 1) (hσ₂ : 0 < σ₂)
    (hσσ : σ₂ < σ) (hσ1 : σ < 1) (hb : ent ((1 - σ₂) / (2 * σ₂)) < b) :
    ∃ lam ρ κ₁ κ₂ : ℝ, ∃ m : ℕ, s < lam ∧ lam ≤ 1 ∧ 0 < κ₁ ∧ κ₁ < κ₂ ∧ 0 ≤ ρ ∧
      lam ^ 2 ≤ ρ * (1 - 1 / (1 + 2 * κ₁) ^ 2) ∧ ρ ^ (m + 1) ≤ κ₁ / (2 * κ₁ + 1) / 2 ∧
      ent κ₂ < b := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (σ₂ + σ) / 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by linarith
  have hu1 : u < σ := by linarith
  have hu2 : σ₂ < u := by linarith
  have hκ₁0 : 0 < (1 - u) / (2 * u) := div_pos (by linarith) (by linarith)
  have hκ : (1 - u) / (2 * u) < (1 - σ₂) / (2 * σ₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  have hq : 1 - 1 / (1 + 2 * ((1 - u) / (2 * u))) ^ 2 = 1 - u ^ 2 := by
    rw [show 1 + 2 * ((1 - u) / (2 * u)) = 1 / u by field_simp; ring]
    field_simp
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = σ ^ 2 - u ^ 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; nlinarith
  have hη1 : η ≤ 1 := by rw [hη]; nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = s + η / 4 := ⟨_, rfl⟩
  have hsl : s < lam := by linarith
  have hlq : lam ^ 2 < 1 - u ^ 2 := by
    have e : lam ^ 2 = s ^ 2 + s * η / 2 + η * η / 16 := by rw [hlam]; ring
    have h1 : s * η ≤ η := mul_le_of_le_one_left hη0.le hs1
    have h2 : η * η ≤ η := mul_le_of_le_one_left hη0.le hη1
    linarith
  have hq0 : 0 < 1 - u ^ 2 := by nlinarith
  have hlam1 : lam ≤ 1 := by nlinarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = lam ^ 2 / (1 - u ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (sq_nonneg _) hq0.le
  have hρ1 : ρ < 1 := by rw [hρ]; exact (div_lt_one hq0).mpr hlq
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (div_pos (div_pos hκ₁0 (by linarith)) two_pos : 0 < (1 - u) / (2 * u) / (2 * ((1 - u) / (2 * u)) + 1) / 2) hρ1
  refine ⟨lam, ρ, (1 - u) / (2 * u), (1 - σ₂) / (2 * σ₂), m, hsl, hlam1, hκ₁0, hκ, hρ0, ?_,
    (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ m)).trans hm.le, hb⟩
  rw [hq, hρ, div_mul_cancel₀ _ hq0.ne']

/-- A code on `S^d` as a set of unit vectors in `ℝ^(d+1)`. -/
theorem code_coords {d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (T : Finset (S d))
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ θ x y) :
    ∃ C : Finset (Fin (d + 1) → ℝ), C.card = T.card ∧ (∀ z ∈ C, Zonal.sq z = 1) ∧
      ∀ z ∈ C, ∀ w ∈ C, z ≠ w → ∑ i, z i * w i ≤ cos δ := by
  let v : S d → (Fin (d + 1) → ℝ) := fun x => WithLp.ofLp x.val
  have hv : Function.Injective v := fun x y h => Subtype.ext (WithLp.ofLp_injective 2 h)
  have hinner (x y : S d) : ∑ i, v x i * v y i = inner ℝ x.val y.val := by
    simp [v, PiLp.inner_apply, mul_comm]
  refine ⟨T.image v, card_image_of_injective _ hv, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.mp hz
    rw [Zonal.sq, hinner, real_inner_self_eq_norm_sq, unit]
    norm_num
  · intro z hz w hw hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    rw [hinner, ← cosθ]
    exact cos_le_cos_of_nonneg_of_le_pi h0 (angle_le_pi _ _)
      (hT x hx y hy fun h => hne (congrArg v h))

/-- Kabatiansky–Levenshtein (reference [44] of [2609.10402]): for `0 < δ < π/2` and `b > klRate (sin δ)`,
codes in `S^d` with minimum angle `δ` eventually have at most `e^{bd}` points. -/
theorem kabatiansky_levenshtein {δ b : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2)
    (hb : klRate (sin δ) < b) :
    ∀ᶠ d : ℕ in atTop, ∀ T : Finset (S d), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ θ x y) →
      (T.card : ℝ) ≤ exp (b * d) := by
  obtain ⟨δ₂, hδ₂0, hδ₂, hb₂⟩ := smaller h0 h1 hb
  have hσ1 : sin δ < 1 := lt_of_lt_of_eq
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl h1) sin_pi_div_two
  have hσ₂ : 0 < sin δ₂ := sin_pos_of_pos_of_lt_pi hδ₂0 (by linarith [pi_pos])
  have hσσ : sin δ₂ < sin δ :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h1.le hδ₂
  have hs0 : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  obtain ⟨lam, ρ, κ₁, κ₂, m, hsl, hlam1, hκ₁0, hκ, hρ0, hlamρ, hm, hE⟩ :=
    kl_params hs0 (by rw [add_comm]; exact sin_sq_add_cos_sq δ) hσ₂ hσσ hσ1
      (by rw [← klRate_eq_ent hσ₂]; exact hb₂)
  have hκ₂0 : 0 < κ₂ := hκ₁0.trans hκ
  have hls : 0 < lam - cos δ := by linarith
  obtain ⟨ε, hε, hε0⟩ : ∃ ε, ε = b - ent κ₂ ∧ 0 < ε := ⟨_, rfl, by linarith⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (2 * κ₂ + 1) * exp (ent κ₂) / (lam - cos δ) := ⟨_, rfl⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (lin_le_exp A hε0),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / κ₁),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((m + 3) / (κ₂ - κ₁))]
    with d hAd hd2 hd3 hd4 T hT
  obtain ⟨C, hCT, hC, hsep⟩ := code_coords h0.le T hT
  have hd2' : 2 ≤ d := by exact_mod_cast hd2
  have hd3' : (2 : ℝ) ≤ κ₁ * d := by rw [div_le_iff₀ hκ₁0] at hd3; linarith
  have hd4' : (m + 3 : ℝ) ≤ (κ₂ - κ₁) * d := by
    rw [div_le_iff₀ (by linarith)] at hd4; linarith
  have hlp := lp_count (n := d + 1) (by omega) hs0.le hsl hlam1 hκ₁0 hκ₂0 hρ0 hlamρ hm
    (by push_cast; linarith) (by push_cast; linarith) C hC hsep
  rw [hCT] at hlp
  push_cast at hlp
  have e1 : exp (((d : ℝ) + 1) * ent κ₂) = exp (ent κ₂) * exp (d * ent κ₂) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (b * d) = exp (ε * d) * exp (d * ent κ₂) := by
    rw [← exp_add]; congr 1; rw [hε]; ring
  have hlin : κ₂ * ((d : ℝ) + 1) + 1 ≤ (2 * κ₂ + 1) * d := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) hκ₂0.le
    linarith
  have hAeq : (lam - cos δ) * (A * d) = (2 * κ₂ + 1) * exp (ent κ₂) * d := by
    rw [hA]; field_simp
  have key : (T.card : ℝ) * (lam - cos δ) ≤ exp (b * d) * (lam - cos δ) :=
    calc (T.card : ℝ) * (lam - cos δ)
        ≤ (κ₂ * ((d : ℝ) + 1) + 1) * exp (((d : ℝ) + 1) * ent κ₂) := hlp
      _ ≤ (2 * κ₂ + 1) * d * (exp (ent κ₂) * exp (d * ent κ₂)) := by
          rw [e1]; exact mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = (lam - cos δ) * (A * d) * exp (d * ent κ₂) := by rw [hAeq]; ring
      _ ≤ (lam - cos δ) * exp (ε * d) * exp (d * ent κ₂) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAd hls.le) (exp_pos _).le
      _ = exp (b * d) * (lam - cos δ) := by rw [e2]; ring
  exact le_of_mul_le_mul_right key hls

end TopComb.Rips
