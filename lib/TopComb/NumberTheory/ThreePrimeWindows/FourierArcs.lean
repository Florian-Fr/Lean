module

public import TopComb.NumberTheory.ThreePrimeWindows.SieveFourier
public import TopComb.NumberTheory.ThreePrimeWindows.Vinogradov

/-!
# Fourier transform of the enveloping sieve: major and minor arcs

For `ν = β_R` (the enveloping sieve of `j ↦ W j + B` at level `R`) and
`D_M(θ) = Σ_{1 ≤ j ≤ M} e(-jθ)`:

* `expSum_sieveWeight_eq`: `ν̂(θ) = Σ_{a/q, q ≤ R²} c(q, a) D_M(θ + a/q)` (from the exact
  expansion `sieveWeight_fourier`), the term `a/q = 0/1` being `D_M(θ)`;
* `norm_expSum_one_le`: `|D_M(x)| ≤ min(M, 1/(2‖x‖))`;
* `norm_sum_ap_le`: the exponential sum over `j ≤ M` with `e ∣ W j + B` (`(e, W) = 1`) is at most
  `min(M/e + 1, 1/(2‖eθ‖))`;
* `norm_expSum_sub_le_major` (**major arcs**): if `|θ - b/r| ≤ 1/(2R²r)`, then
  `|ν̂(θ) - D_M(θ)| ≤ (3/(w - 1)) M + Σ_{q ≤ R²} 3^ω(q) h_W(q) (6qr + 6q(1 + log q))`;
* `norm_expSum_le_minor` (**minor arcs**, the Type I bound):
  `|ν̂(θ)| ≤ G_W(R) Σ_{e ≤ R²} τ(e)² min(2M/e, 1/(2‖eθ‖))`.

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581, Appendix A (the expansion and the spacing of Farey fractions).
* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Section 4 (the Fourier condition (2) for the majorant).
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- `ν̂(θ) = Σ_{a/q, q ≤ R²} c(q, a) D_M(θ + a/q)`. -/
theorem expSum_sieveWeight_eq (W B R M : ℕ) (hB : 0 < B) (θ : ℝ) :
    expSum (sieveWeight W B R) M θ = ∑ p ∈ redPairs (R ^ 2),
      sieveCoeff W B R p.1 p.2 * expSum (fun _ => 1) M (θ + p.2 / p.1) := by
  unfold expSum
  have hj : ∀ j ∈ Icc 1 M, ((sieveWeight W B R j : ℝ) : ℂ) * ePhase (-(j * θ)) =
      ∑ p ∈ redPairs (R ^ 2), sieveCoeff W B R p.1 p.2 * ePhase (-(j * (θ + p.2 / p.1))) := by
    intro j _
    rw [sieveWeight_eq_sum_sieveCoeff W B R j (by positivity),
      sum_redPairs (R ^ 2) (fun q a => sieveCoeff W B R q a * ePhase (-((a : ℝ) * j / q))),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc, ← ePhase_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl hj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ j ∈ Icc 1 M, f j = ∑ i ∈ range M, f (i + 1) := by
  rw [← Finset.sum_image (s := range M) (g := (· + 1)) (fun a _ b _ h => by simpa using h)]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨e - 1, by omega, by omega⟩
  · rintro ⟨a, ha, rfl⟩; omega

/-- `|D_M(x)| ≤ min(M, 1/(2‖x‖))`. -/
theorem norm_expSum_one_le (M : ℕ) (x : ℝ) :
    ‖expSum (fun _ => 1) M x‖ ≤ minInv M (2 * distZ x) := by
  have : expSum (fun _ => 1) M x = ∑ i ∈ range M, ePhase (-(x + i * x)) := by
    unfold expSum
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_one, one_mul]
    congr 1; push_cast; ring
  rw [this]
  exact norm_geom_le x x M

/-- Exponential sums over the `j ≤ M` with `e ∣ W j + B`, for `e` coprime to `W`. -/
theorem norm_sum_ap_le (W B M e : ℕ) (he : 0 < e) (heW : e.Coprime W) (θ : ℝ) :
    ‖∑ j ∈ (Icc 1 M).filter (fun j => e ∣ W * j + B), ePhase (-(j * θ))‖ ≤
      minInv ((M : ℝ) / e + 1) (2 * distZ (e * θ)) := by
  set S := (Icc 1 M).filter (fun j => e ∣ W * j + B)
  have hnn : 0 ≤ minInv ((M : ℝ) / e + 1) (2 * distZ (e * θ)) :=
    minInv_nonneg (by positivity) (by have := distZ_nonneg (e * θ); positivity)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty, norm_zero]; exact hnn
  set j₀ := S.min' hS
  have hj₀ : j₀ ∈ S := S.min'_mem hS
  have hj₀' := Finset.mem_filter.1 hj₀
  have hj₀M := Finset.mem_Icc.1 hj₀'.1
  set k := (M - j₀) / e + 1
  have hSeq : S = (range k).image (fun i => j₀ + e * i) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hj
      have hj' := Finset.mem_filter.1 hj
      have hjM := Finset.mem_Icc.1 hj'.1
      have hle : j₀ ≤ j := S.min'_le j hj
      -- `e ∣ W (j - j₀)`, hence `e ∣ j - j₀`
      have hd : e ∣ W * (j - j₀) := by
        have := (Nat.dvd_sub hj'.2 hj₀'.2)
        rwa [show W * j + B - (W * j₀ + B) = W * (j - j₀) by
          rw [Nat.add_sub_add_right, ← Nat.mul_sub]] at this
      have hd' : e ∣ j - j₀ := heW.dvd_of_dvd_mul_left hd
      obtain ⟨i, hi⟩ := hd'
      refine ⟨i, ?_, by omega⟩
      have : e * i ≤ M - j₀ := by omega
      have : i ≤ (M - j₀) / e := (Nat.le_div_iff_mul_le he).2 (by rw [mul_comm]; exact this)
      omega
    · rintro ⟨i, hi, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, ?_⟩
      · have : e * i ≤ M - j₀ := by
          have h1 : i ≤ (M - j₀) / e := by omega
          calc e * i ≤ e * ((M - j₀) / e) := Nat.mul_le_mul_left e h1
            _ ≤ M - j₀ := Nat.mul_div_le (M - j₀) e
        omega
      · have : W * (j₀ + e * i) + B = (W * j₀ + B) + e * (W * i) := by ring
        rw [this]
        exact Nat.dvd_add hj₀'.2 (dvd_mul_right e _)
  have hinj : Set.InjOn (fun i => j₀ + e * i) (range k : Set ℕ) := fun a _ b _ h => by
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left he (by omega)
  rw [hSeq, Finset.sum_image hinj]
  have hsum : ∑ i ∈ range k, ePhase (-(((j₀ + e * i : ℕ) : ℝ) * θ)) =
      ∑ i ∈ range k, ePhase (-((j₀ : ℝ) * θ + i * (e * θ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  rw [hsum]
  refine (norm_geom_le _ _ k).trans (minInv_mono ?_)
  -- `k ≤ M/e + 1`
  have hk : (k : ℝ) * e ≤ M + e := by
    have h1 : ((M - j₀) / e) * e ≤ M := (Nat.div_mul_le_self _ _).trans (Nat.sub_le M j₀)
    have : ((M - j₀) / e + 1) * e ≤ M + e := by rw [Nat.add_mul, one_mul]; omega
    exact_mod_cast this
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  rw [div_add_one he'.ne', le_div_iff₀ he']
  exact hk

/-- `3^ω(q) h_W(q) ≤ 3/(w - 1)` for `q ≥ 2` when every prime `p ≤ w` divides `W`. -/
theorem three_pow_mul_sieveH_le {w W q : ℕ} (hw : 4 ≤ w)
    (hwW : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) (hq : 2 ≤ q) :
    3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q ≤ 3 / ((w : ℝ) - 1) := by
  have hw' : (4 : ℝ) ≤ w := by exact_mod_cast hw
  by_cases h0 : sieveH W q = 0
  · rw [h0, mul_zero]; apply div_nonneg (by norm_num); linarith
  obtain ⟨hqs, hqW⟩ := squarefree_coprime_of_sieveH_ne_zero h0
  rw [sieveH_of_squarefree hqs hqW]
  -- `φ(q) = ∏_{p ∣ q} (p - 1) ≥ w^ω(q)`
  have hφ : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    have h := Nat.totient_mul_prod_primeFactors q
    rw [Nat.prod_primeFactors_of_squarefree hqs, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have hbig : ∀ p ∈ q.primeFactors, w ≤ p - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra hc
    have hpw : p ≤ w := by omega
    have := hwW p hpp hpw
    have hpq := Nat.dvd_of_mem_primeFactors hp
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_one (hqW ▸ Nat.dvd_gcd hpq this))
  have hφw : w ^ q.primeFactors.card ≤ q.totient := by
    rw [hφ]; exact Finset.pow_card_le_prod _ _ _ hbig
  have hk : 1 ≤ q.primeFactors.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Nat.primeFactors_eq_empty]
    omega
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  set k := q.primeFactors.card
  have hwk : (0 : ℝ) < (w : ℝ) ^ k := by positivity
  have hφw' : ((w : ℝ) ^ k) ≤ q.totient := by exact_mod_cast hφw
  calc (3 : ℝ) ^ k * (1 / q.totient) ≤ 3 ^ k * (1 / (w : ℝ) ^ k) := by
        gcongr
    _ = (3 / (w : ℝ)) ^ k := by rw [div_pow]; ring
    _ ≤ 3 / (w : ℝ) := by
        have h1 : 3 / (w : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have h2 : 0 ≤ 3 / (w : ℝ) := by positivity
        calc (3 / (w : ℝ)) ^ k = (3 / (w : ℝ)) ^ (k - 1) * (3 / (w : ℝ)) := by
              rw [← pow_succ, Nat.sub_add_cancel hk]
          _ ≤ 1 * (3 / (w : ℝ)) := by gcongr; exact pow_le_one₀ h2 h1
          _ = 3 / (w : ℝ) := one_mul _
    _ ≤ 3 / ((w : ℝ) - 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- Separation of fractions: if `a/q ≢ -b/r (mod 1)` and `|θ - b/r| ≤ 1/(2qr)`, then
`‖θ + a/q‖ ≥ 1/(2qr)`. -/
theorem distZ_add_ge {θ : ℝ} {b : ℤ} {r q a : ℕ} (hr : 0 < r) (hb : IsCoprime b (r : ℤ))
    (hq : 0 < q) (ha : a < q) (haq : a.Coprime q) (hne : (q, a) ≠ (r, ((-b) % r).toNat))
    (hθ : |θ - b / r| ≤ 1 / (2 * q * r)) : 1 / (2 * q * r) ≤ distZ (θ + a / q) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set N₀ : ℤ := b * q + a * r
  have hndvd : ¬ ((q * r : ℕ) : ℤ) ∣ N₀ := by
    intro h
    have hqr : (q : ℤ) ∣ a * r := by
      have : (q : ℤ) ∣ N₀ := (Dvd.intro (r : ℤ) (by push_cast; ring)).trans h
      have h2 : (q : ℤ) ∣ b * q := dvd_mul_left _ _
      have := dvd_sub this h2
      simpa [N₀] using this
    have hrq : (r : ℤ) ∣ b * q := by
      have : (r : ℤ) ∣ N₀ := (Dvd.intro_left (q : ℤ) (by push_cast; ring)).trans h
      have h2 : (r : ℤ) ∣ a * r := dvd_mul_left _ _
      have := dvd_sub this h2
      simpa [N₀] using this
    have hq_r : (q : ℤ) ∣ r :=
      (Nat.isCoprime_iff_coprime.2 haq.symm).dvd_of_dvd_mul_left hqr
    have hr_q : (r : ℤ) ∣ q := (IsCoprime.symm hb).dvd_of_dvd_mul_left hrq
    have hqr' : q = r := by
      have h1 := Int.le_of_dvd (by exact_mod_cast hr) hq_r
      have h2 := Int.le_of_dvd (by exact_mod_cast hq) hr_q
      omega
    subst hqr'
    have hba : (q : ℤ) ∣ b + a := by
      have : ((q * q : ℕ) : ℤ) = (q : ℤ) * q := by push_cast; ring
      rw [this, show N₀ = q * (b + a) by simp only [N₀]; ring] at h
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hq.ne')).1 h
    apply hne
    obtain ⟨k, hk⟩ := hba
    have hmod : (-b) % (q : ℤ) = a := by
      rw [show -b = (a : ℤ) + q * (-k) by linarith, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)
    rw [hmod]
    simp
  -- `‖b/r + a/q‖ ≥ 1/(qr)`
  have h1 : 1 / ((q : ℝ) * r) ≤ distZ (b / r + a / q) := by
    rw [distZ]
    set n := round ((b : ℝ) / r + a / q)
    have hne' : N₀ - n * (q * r) ≠ 0 := by
      intro h
      exact hndvd ⟨n, by push_cast; linarith⟩
    have h2 : (1 : ℝ) ≤ |((N₀ - n * (q * r) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
    have e1 : (b : ℝ) / r + a / q - n = ((N₀ - n * (q * r) : ℤ) : ℝ) / (q * r) := by
      simp only [N₀]; push_cast; field_simp
    rw [e1, abs_div, abs_of_pos (show (0 : ℝ) < q * r by positivity),
      div_le_div_iff_of_pos_right (show (0 : ℝ) < q * r by positivity)]
    exact h2
  have h3 := distZ_le_add ((b : ℝ) / r + a / q) (θ + a / q)
  have h4 : |(b : ℝ) / r + a / q - (θ + a / q)| = |θ - b / r| := by
    rw [← abs_neg]; congr 1; ring
  have h5 : 1 / ((q : ℝ) * r) = 1 / (2 * q * r) + 1 / (2 * q * r) := by field_simp; ring
  linarith

/-- **Major arcs.** If `|θ - b/r| ≤ 1/(2R²r)` with `(b, r) = 1`, then
`|ν̂(θ) - D_M(θ)| ≤ (3/(w - 1)) M + Σ_{q ≤ R²} 3^ω(q) h_W(q) (6qr + 6q(1 + log q))`. -/
theorem norm_expSum_sub_le_major (W B R M w : ℕ) (hR : 1 ≤ R) (hB : 0 < B) (hw : 4 ≤ w)
    (hwW : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) (θ : ℝ) {b : ℤ} {r : ℕ} (hr : 0 < r)
    (hb : IsCoprime b (r : ℤ)) (hθ : |θ - b / r| ≤ 1 / (2 * (R : ℝ) ^ 2 * r)) :
    ‖expSum (sieveWeight W B R) M θ - expSum (fun _ => 1) M θ‖ ≤
      3 / ((w : ℝ) - 1) * M + ∑ q ∈ Icc 1 (R ^ 2),
        3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q *
          (6 * q * r + 6 * q * (1 + Real.log q)) := by
  have hw' : (4 : ℝ) ≤ w := by exact_mod_cast hw
  set s := redPairs (R ^ 2)
  set K : ℕ → ℝ := fun q => 3 ^ ArithmeticFunction.cardDistinctFactors q * sieveH W q
  have hK0 : ∀ q, 0 ≤ K q := fun q => mul_nonneg (by positivity) (sieveH_nonneg W q)
  set g : ℕ × ℕ → ℝ := fun p => minInv M (2 * distZ (θ + p.2 / p.1))
  set F : ℕ × ℕ → ℂ := fun p => sieveCoeff W B R p.1 p.2 * expSum (fun _ => 1) M (θ + p.2 / p.1)
  have hFg : ∀ p, ‖F p‖ ≤ K p.1 * g p := by
    intro p
    simp only [F, norm_mul]
    exact mul_le_mul (norm_sieveCoeff_le W B R p.1 p.2) (norm_expSum_one_le M _)
      (norm_nonneg _) (hK0 _)
  have h10 : (1, 0) ∈ s := mem_redPairs.2
    ⟨Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_pow _ _ hR⟩, one_pos, Nat.coprime_zero_left 1 |>.2 rfl⟩
  have hF10 : F (1, 0) = expSum (fun _ => 1) M θ := by
    simp [F, sieveCoeff_one_zero W B R hR]
  set p₀ : ℕ × ℕ := (r, ((-b) % r).toNat)
  have hsplit : expSum (sieveWeight W B R) M θ - expSum (fun _ => 1) M θ =
      (∑ p ∈ s.filter (fun p => p ≠ (1, 0) ∧ p = p₀), F p) +
        ∑ p ∈ s.filter (fun p => p ≠ (1, 0) ∧ p ≠ p₀), F p := by
    rw [expSum_sieveWeight_eq W B R M hB θ]
    change ∑ p ∈ s, F p - _ = _
    rw [← Finset.sum_filter_add_sum_filter_not s (· = (1, 0)), Finset.filter_eq', ite_eq_left h10,
      Finset.sum_singleton, hF10, add_sub_cancel_left,
      ← Finset.sum_filter_add_sum_filter_not (s.filter (· ≠ (1, 0))) (· = p₀),
      Finset.filter_filter, Finset.filter_filter]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the fraction `-b/r` itself
    rcases (s.filter (fun p => p ≠ (1, 0) ∧ p = p₀)).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, Finset.sum_empty, norm_zero]
      have : 0 ≤ 3 / ((w : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      positivity
    have hsub : s.filter (fun p => p ≠ (1, 0) ∧ p = p₀) ⊆ {p₀} := by
      intro x hx; rw [Finset.mem_singleton]; exact (Finset.mem_filter.1 hx).2.2
    have hp' := (Finset.mem_filter.1 hp).2
    have hpp : p = p₀ := hp'.2
    have hr2 : 2 ≤ r := by
      by_contra hc
      have hr1 : r = 1 := by omega
      apply hp'.1
      rw [hpp]
      simp [p₀, hr1]
    have hcard : (s.filter (fun p => p ≠ (1, 0) ∧ p = p₀)) = {p₀} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨hpp ▸ hp, fun x hx => hsub hx |> Finset.mem_singleton.1⟩
    rw [hcard, Finset.sum_singleton]
    refine (hFg p₀).trans ?_
    have h1 : K p₀.1 ≤ 3 / ((w : ℝ) - 1) := three_pow_mul_sieveH_le hw hwW hr2
    have h2 : g p₀ ≤ M := minInv_le_left
    have h3 : 0 ≤ g p₀ := minInv_nonneg (Nat.cast_nonneg M) (by
      have := distZ_nonneg (θ + p₀.2 / p₀.1); positivity)
    calc K p₀.1 * g p₀ ≤ 3 / ((w : ℝ) - 1) * g p₀ := by gcongr
      _ ≤ 3 / ((w : ℝ) - 1) * M := by
          gcongr; exact div_nonneg (by norm_num) (by linarith)
  · -- all other fractions, by the spacing of `θ + a/q`
    set P : ℕ × ℕ → Prop := fun p => p ≠ (1, 0) ∧ p ≠ p₀
    set f : ℕ → ℕ → ℝ := fun q a => if (q, a) ∈ s ∧ P (q, a) then g (q, a) else 0
    have hf0 : ∀ q a, 0 ≤ f q a := fun q a => by
      simp only [f]; split_ifs
      · exact minInv_nonneg (Nat.cast_nonneg M) (by
          have := distZ_nonneg (θ + ((q, a).2 : ℝ) / (q, a).1); positivity)
      · exact le_rfl
    have hstep : ‖∑ p ∈ s.filter P, F p‖ ≤ ∑ q ∈ Icc 1 (R ^ 2), K q * ∑ a ∈ range q, f q a := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ s.filter P, ‖F p‖ ≤ ∑ p ∈ s.filter P, K p.1 * g p := Finset.sum_le_sum
            fun p _ => hFg p
        _ = ∑ p ∈ s, if P p then K p.1 * g p else 0 := Finset.sum_filter _ _
        _ = ∑ q ∈ Icc 1 (R ^ 2), ∑ a ∈ (range q).filter (·.Coprime q),
              (if P (q, a) then K q * g (q, a) else 0) :=
            (sum_redPairs (R ^ 2) (fun q a => if P (q, a) then K q * g (q, a) else 0)).symm
        _ ≤ ∑ q ∈ Icc 1 (R ^ 2), K q * ∑ a ∈ range q, f q a := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.mul_sum]
            refine (Finset.sum_le_sum fun a ha => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun a _ _ => mul_nonneg (hK0 q) (hf0 q a))
            have ha' := Finset.mem_filter.1 ha
            have hs : (q, a) ∈ s := mem_redPairs.2 ⟨hq, Finset.mem_range.1 ha'.1, ha'.2⟩
            by_cases h1 : P (q, a)
            · rw [ite_eq_left h1]
              have : f q a = g (q, a) := by simp only [f]; rw [ite_eq_left ⟨hs, h1⟩]
              rw [this]
            · rw [ite_eq_right h1]; exact mul_nonneg (hK0 q) (hf0 q a)
    refine hstep.trans (Finset.sum_le_sum fun q hq => ?_)
    have hq0 : 0 < q := (Finset.mem_Icc.1 hq).1
    have hqR : (q : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast (Finset.mem_Icc.1 hq).2
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hθq : |θ - b / r| ≤ 1 / (2 * q * r) := hθ.trans (by gcongr)
    show K q * _ ≤ K q * _
    apply mul_le_mul_of_nonneg_left _ (hK0 q)
    have hsp := sum_le_of_spacing (r := q) (b := 1) (φ := 1 / q) hq0 isCoprime_one_left
      (by simp only [Int.cast_one, sub_self, abs_zero]; positivity) θ (f q)
      (Y := q * r) (by positivity) ?_ ?_
    · calc ∑ a ∈ range q, f q a ≤ 6 * (q * r) + 6 * q * (1 + Real.log q) := hsp
        _ = 6 * q * r + 6 * q * (1 + Real.log q) := by ring
    · intro a ha
      simp only [f]
      split_ifs with h
      · obtain ⟨hs, hP⟩ := h
        obtain ⟨-, ha1, ha2⟩ := mem_redPairs.1 hs
        have hd := distZ_add_ge hr hb hq0 ha1 ha2 hP.2 hθq
        have hpos : 0 < 2 * distZ (θ + a / q) := by
          have : (0 : ℝ) < 1 / (2 * q * r) := by positivity
          linarith
        calc g (q, a) ≤ 1 / (2 * distZ (θ + a / q)) := minInv_le_inv hpos
          _ ≤ q * r := by
              rw [div_le_iff₀ hpos]
              rw [div_le_iff₀ (by positivity)] at hd
              nlinarith
      · positivity
    · intro a _ hfar
      rw [mul_one_div] at hfar
      have hpos : 0 < 2 * distZ (θ + a / q) := by
        have : (0 : ℝ) < 1 / (2 * q) := by positivity
        linarith
      rw [mul_one_div]
      simp only [f]
      split_ifs
      · exact minInv_le_inv hpos
      · positivity

end TopComb.NumberTheory.ThreePrimeWindows
