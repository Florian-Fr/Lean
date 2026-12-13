module

public import ZeroMeanRoots.Babenko

@[expose] public section

/-!
# Remark 4.3: Fourier coefficients vanishing at multiples of `p`

Remark 4.3 of arXiv:2503.19729, for a prime `p` and `f : S¹ → ℝ`:

* (`remark_4_3_a`) if `f̂(pk) = 0` for all `k ∈ ℤ` and the symmetric partial sums
  `Σ_{|n| ≤ N} f̂(n) e^{2πint}` converge uniformly to `f`, then `f` has a zero on every closed
  interval of length `(p − 1)/p`. The proof is by averaging: `Σ_{j < p} f(t + j/p) = 0`.
* (`remark_4_3_some_arc`) for a trigonometric polynomial with spectrum `S ⊆ ℤ_{>0}` such that
  `p` divides no element of `S`, and `r` the number of residues mod `p` of the elements of `S`,
  Theorem 1.1 for `γ_j(t) = Σ_{k ∈ S, k ≡ j} (b_k − i a_k) e^{2πikt}` gives one closed interval of
  length `r/(r+1)` on which `f`, and every `t ↦ Re Σ_j u_j γ_j(t)`, has a zero
  (`remark_4_3_some_arc_trigPoly`); for uniform limits as in the first part, with `r` the number of
  residues mod `p` of the frequencies `n > 0` with `f̂(n) ≠ 0`, `f` has a zero on some closed
  interval of length `r/(r+1)` (`remark_4_3_some_arc_limit`, by compactness).
* (`remark_4_3_every_arc`) if the elements of `S` are pairwise incongruent mod `p` (so `r = |S|`),
  the zero lies in every closed interval of length `r/(r+1)`.
* (`remark_4_3_example`) for `p = 3`, `f(t) = cos 2πt + (1/10) cos 8πt` has `f̂(3k) = 0`,
  `r = 1`, and no zero on the closed interval `[−1/4, 1/4]` of length `1/2 = r/(r+1)`.
-/

noncomputable section

namespace ZeroMeanRoots

open Real Set

/-- The symmetric partial sum `Σ_{|n| ≤ N} f̂(n) e^{2πint}` of the Fourier series of `f`. -/
def fourierPartialSum (f : S1 → ℂ) (N : ℕ) (t : S1) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff f n * fourier n t

/-- `Σ_{j < p} e^{2πinj/p} = 0` if `p ∤ n`. -/
theorem sum_exp_two_pi_I_eq_zero {n : ℤ} {p : ℕ} (hn : ¬ (p : ℤ) ∣ n) :
    ∑ j ∈ Finset.range p, Complex.exp (2 * π * Complex.I * n * (j / p : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  set ω := Complex.exp (2 * π * Complex.I * n / p)
  have hω : ω ≠ 1 := circle_exp_int_div_ne_one hp hn
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hωp : ω ^ p = 1 := by
    rw [← Complex.exp_nat_mul, show (p : ℂ) * (2 * π * Complex.I * n / p) =
      n * (2 * π * Complex.I) by field_simp, Complex.exp_int_mul_two_pi_mul_I]
  have : ∀ j ∈ Finset.range p, Complex.exp (2 * π * Complex.I * n * (j / p : ℝ)) = ω ^ j := by
    intro j _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl this, geom_sum_eq hω, hωp, sub_self, zero_div]

/-- The averages of the partial sums over the orbit of `ℤ/p` vanish: if `f̂(pk) = 0` for all `k`,
then `Σ_{j < p} S_N f(t + j/p) = 0`. -/
theorem sum_fourierPartialSum_eq_zero {p : ℕ} {f : S1 → ℂ}
    (hcoeff : ∀ k : ℤ, fourierCoeff f (p * k) = 0) (N : ℕ) (t : S1) :
    ∑ j ∈ Finset.range p, fourierPartialSum f N (t + ((j / p : ℝ) : S1)) = 0 := by
  unfold fourierPartialSum
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp_rw [fourier_coe_add_S1, ← Finset.mul_sum]
  by_cases hn : (p : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simp [hcoeff k]
  · rw [show (∑ j ∈ Finset.range p, Complex.exp (2 * π * Complex.I * n * (j / p : ℝ)) *
        fourier n t) = (∑ j ∈ Finset.range p,
          Complex.exp (2 * π * Complex.I * n * (j / p : ℝ))) * fourier n t by
        rw [Finset.sum_mul], sum_exp_two_pi_I_eq_zero hn]
    simp

/-- **Remark 4.3**, first part, of arXiv:2503.19729: let `p` be a prime and `f : S¹ → ℝ` a
function whose Fourier expansion converges uniformly to `f` (the symmetric partial sums
`Σ_{|n| ≤ N} f̂(n) e^{2πint}` converge uniformly). If `f̂(pk) = 0` for all `k ∈ ℤ`, then `f` has a
zero on every closed interval of `S¹` of length `(p − 1)/p`. -/
theorem remark_4_3_a {p : ℕ} [hp : Fact p.Prime] {f : S1 → ℝ}
    (hcoeff : ∀ k : ℤ, fourierCoeff (fun t => (f t : ℂ)) (p * k) = 0)
    (hconv : TendstoUniformly (fourierPartialSum fun t => (f t : ℂ)) (fun t => (f t : ℂ))
      Filter.atTop) (a₀ : ℝ) :
    ∃ t ∈ arc a₀ ((p - 1) / p), f t = 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  -- `f` is continuous, as a uniform limit of trigonometric polynomials
  have hcont : Continuous f := by
    have : Continuous fun t => (f t : ℂ) := hconv.continuous (Filter.Frequently.of_forall
      fun N => continuous_finsetSum _ fun n _ => continuous_const.mul (fourier n).continuous)
    simpa [Function.comp_def] using Complex.continuous_re.comp this
  -- the averages over the orbit of `ℤ/p` vanish
  have havg : ∀ t : S1, ∑ j ∈ Finset.range p, f (t + ((j / p : ℝ) : S1)) = 0 := by
    intro t
    have hlim : Filter.Tendsto (fun N => ∑ j ∈ Finset.range p,
        fourierPartialSum (fun t => (f t : ℂ)) N (t + ((j / p : ℝ) : S1))) Filter.atTop
        (nhds (∑ j ∈ Finset.range p, (f (t + ((j / p : ℝ) : S1)) : ℂ))) :=
      tendsto_finsetSum _ fun j _ => hconv.tendsto_at _
    simp_rw [sum_fourierPartialSum_eq_zero hcoeff] at hlim
    exact_mod_cast tendsto_nhds_unique hlim tendsto_const_nhds
  -- the points `a₀ + j/p`, `j < p`, lie in the arc
  have hmem : ∀ j ∈ Finset.range p, ((a₀ : S1) + ((j / p : ℝ) : S1)) ∈ arc a₀ ((p - 1) / p) := by
    intro j hj
    refine ⟨a₀ + j / p, ⟨by have : (0 : ℝ) ≤ j / p := by positivity
                            linarith, ?_⟩, rfl⟩
    have hj' : (j : ℝ) ≤ p - 1 := by
      have := Finset.mem_range.1 hj
      have : (j : ℝ) + 1 ≤ p := by exact_mod_cast this
      linarith
    have : (j : ℝ) / p ≤ (p - 1) / p := div_le_div_of_nonneg_right hj' hp0.le
    linarith
  refine exists_zero_of_changesSign_arc_S1 hcont ?_
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.2 hp.out.ne_zero
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ Finset.range p, 0 ≤ f ((a₀ : S1) + ((i / p : ℝ) : S1)) := by
    by_contra h
    push Not at h
    have := Finset.sum_neg h hne
    rw [havg] at this
    exact lt_irrefl _ this
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ Finset.range p, f ((a₀ : S1) + ((j / p : ℝ) : S1)) ≤ 0 := by
    by_contra h
    push Not at h
    have := Finset.sum_pos h hne
    rw [havg] at this
    exact lt_irrefl _ this
  exact ⟨_, hmem i hi, _, hmem j hj, hi', hj'⟩

/-! ### The refined form: one interval of length `r/(r+1)` -/

/-- The residues mod `p` of the elements of `S`. -/
def residuesMod (p : ℕ) (S : Finset ℕ) : Finset (ZMod p) := S.image fun k : ℕ => (k : ZMod p)

/-- The curve `γ_j(t) = Σ_{k ∈ S, k ≡ j mod p} c_k e^{2πikt}`, one coordinate for each residue `j`
of `S`. -/
def residueCurve (p : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :
    C(S1, EuclideanSpace ℂ (residuesMod p S)) where
  toFun t := WithLp.toLp 2 fun j =>
    ∑ k ∈ S.filter (fun k : ℕ => (k : ZMod p) = (j : ZMod p)), c k * fourier (k : ℤ) t
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (fourier _).continuous)

theorem residueCurve_apply (p : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (t : S1) (j : residuesMod p S) :
    residueCurve p S c t j =
      ∑ k ∈ S.filter (fun k : ℕ => (k : ZMod p) = (j : ZMod p)), c k * fourier (k : ℤ) t :=
  rfl

/-- `e^{2πik/p} = e^{2πi(k mod p)/p}`. -/
theorem exp_two_pi_I_div_eq_mod (k p : ℕ) (hp : 0 < p) :
    Complex.exp (2 * π * Complex.I * k / p) =
      Complex.exp (2 * π * Complex.I * (k % p : ℕ) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := Nat.mod_add_div k p
  set m := k % p
  set q := k / p
  rw [← h]
  push_cast
  rw [show 2 * π * Complex.I * (m + p * q) / p = 2 * π * Complex.I * m / p + q * (2 * π * Complex.I)
    by field_simp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The rotation by `1/p` multiplies the `j`-th coordinate of `γ` by `e^{2πij/p}`. -/
theorem residueCurve_add_inv (p : ℕ) [hp : Fact p.Prime] (S : Finset ℕ) (c : ℕ → ℂ) (t : S1) :
    residueCurve p S c (t + ((1 / p : ℝ) : S1)) =
      circleDiag (fun j : residuesMod p S =>
        Complex.exp (2 * π * Complex.I * (j : ZMod p).val / p)) (residueCurve p S c t) := by
  ext j
  rw [residueCurve_apply, circleDiag_apply, residueCurve_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [fourier_coe_add_S1, ← (Finset.mem_filter.1 hk).2, ZMod.val_natCast,
    ← exp_two_pi_I_div_eq_mod k p hp.out.pos]
  push_cast
  ring_nf

/-- The residues of elements of `S` that `p` does not divide are nonzero. -/
theorem not_dvd_val_of_mem_residues {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : ∀ k ∈ S, ¬ p ∣ k) (j : residuesMod p S) : ¬ p ∣ (j : ZMod p).val := by
  obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 j.2
  rw [← hkj, ZMod.val_natCast]
  intro h
  exact hS k hk (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ hp.out.pos)))

/-- **Remark 4.3** of arXiv:2503.19729, refined form, as Theorem 1.1 gives it: let `p` be a prime
that divides no element of a finite `S ⊆ ℕ`, let `r` be the number of residues mod `p` of the
elements of `S`, and `c : ℕ → ℂ`. Then there is a closed interval of `S¹` of length `r/(r+1)` on
which every function `t ↦ Re Σ_{k ∈ S} u_{k mod p} c_k e^{2πikt}`, `u : ℤ/p → ℂ`, has a zero. (For
`u = 1` and `c_k = b_k − i a_k` this function is `Σ_{k ∈ S} (a_k sin 2πkt + b_k cos 2πkt)`.) -/
theorem remark_4_3_some_arc {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ} (hS : ∀ k ∈ S, ¬ p ∣ k)
    (c : ℕ → ℂ) :
    ∃ a₀ : ℝ, ∀ u : ZMod p → ℂ,
      ∃ t ∈ arc a₀ ((residuesMod p S).card / ((residuesMod p S).card + 1)),
        (∑ k ∈ S, u k * c k * fourier (k : ℤ) t).re = 0 := by
  have hfin :
      Module.finrank ℝ (EuclideanSpace ℂ (residuesMod p S)) = 2 * (residuesMod p S).card := by
    rw [finrank_real_euclideanSpace_complex, Fintype.card_coe]
  obtain ⟨a₀, ha₀⟩ := (theorem_1_1_of_finrank hfin _ (circleDiag_pow_prime hp.out.ne_zero _)
    (circleDiag_fix hp.out.pos _ (not_dvd_val_of_mem_residues hS)) (residueCurve p S c)
    (residueCurve_add_inv p S c)).1
  refine ⟨a₀, fun u => ?_⟩
  obtain ⟨t, ht, h0⟩ := ha₀ (WithLp.toLp 2 fun j => starRingEnd ℂ (u j))
  refine ⟨t, ht, ?_⟩
  have key : ∀ j : ZMod p, inner ℝ (starRingEnd ℂ (u j))
      (∑ k ∈ S.filter (fun k : ℕ => (k : ZMod p) = j), c k * fourier (k : ℤ) t) =
      ∑ k ∈ S.filter (fun k : ℕ => (k : ZMod p) = j), (u k * c k * fourier (k : ℤ) t).re := by
    intro j
    rw [Complex.inner, Complex.conj_conj, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
    ring_nf
  rw [← h0, PiLp.inner_apply]
  simp only [residueCurve_apply, key]
  rw [Finset.sum_coe_sort (residuesMod p S) (fun j =>
      ∑ k ∈ S.filter (fun k : ℕ => (k : ZMod p) = j), (u k * c k * fourier (k : ℤ) t).re),
    Finset.sum_fiberwise_of_maps_to (g := fun k : ℕ => (k : ZMod p)) (t := residuesMod p S)
      (fun k hk => Finset.mem_image_of_mem _ hk), Complex.re_sum]

/-- **Remark 4.3** of arXiv:2503.19729, refined form, for a trigonometric polynomial: if `p` divides
no element of the spectrum `S`, then `f` has a zero on some closed interval of `S¹` of length
`r/(r+1)`, where `r` is the number of residues mod `p` of the elements of `S`. -/
theorem remark_4_3_some_arc_trigPoly {p : ℕ} [Fact p.Prime] {S : Finset ℕ}
    (hS : ∀ k ∈ S, ¬ p ∣ k) {f : S1 → ℝ} (hf : IsTrigPoly S f) :
    ∃ a₀ : ℝ, ∃ t ∈ arc a₀ ((residuesMod p S).card / ((residuesMod p S).card + 1)), f t = 0 := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨a₀, ha₀⟩ := remark_4_3_some_arc hS fun k => (⟨b k, -a k⟩ : ℂ)
  obtain ⟨t, ht, h0⟩ := ha₀ 1
  refine ⟨a₀, t, ht, ?_⟩
  obtain ⟨r, -, rfl⟩ := ht
  rw [hab, ← h0, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.one_apply, one_mul, Complex.mul_re, fourier_coe_re_S1, fourier_coe_im_S1]
  push_cast
  ring

/-- **Remark 4.3** of arXiv:2503.19729, refined form, for every interval, when it holds: if the
elements of the spectrum `S` are pairwise incongruent mod `p` and not divisible by `p` (so
`r = |S|`), then every trigonometric polynomial with spectrum `S` has a zero on every closed
interval of `S¹` of length `r/(r+1)`. -/
theorem remark_4_3_every_arc {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ} (hS : ∀ k ∈ S, ¬ p ∣ k)
    (hinj : Set.InjOn (fun k : ℕ => (k : ZMod p)) S) {f : S1 → ℝ} (hf : IsTrigPoly S f)
    (a₀ : ℝ) :
    ∃ t ∈ arc a₀ ((residuesMod p S).card / ((residuesMod p S).card + 1)), f t = 0 := by
  rw [residuesMod, Finset.card_image_of_injOn hinj]
  exact trigPoly_exists_zero_arc (fun h0 => hS 0 h0 (dvd_zero p)) le_rfl hf a₀

/-! ### The refined form for uniform limits -/

/-- The Fourier coefficients of a real function satisfy `f̂(−n) = conj f̂(n)`. -/
theorem fourierCoeff_neg_of_real (f : S1 → ℝ) (n : ℤ) :
    fourierCoeff (fun t => (f t : ℂ)) (-n) =
      starRingEnd ℂ (fourierCoeff (fun t => (f t : ℂ)) n) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  congr 1
  ext t
  rw [neg_neg, smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, fourier_neg,
    Complex.conj_conj]

/-- For real `f` with `f̂(0) = 0`, the real part of the symmetric partial sum is
`Σ_{n=1}^N Re(2 f̂(n) e^{2πint})`. -/
theorem re_fourierPartialSum_eq (f : S1 → ℝ) (h0 : fourierCoeff (fun t => (f t : ℂ)) 0 = 0)
    (N : ℕ) (t : S1) :
    (fourierPartialSum (fun t => (f t : ℂ)) N t).re =
      ∑ n ∈ Finset.Icc 1 N, (2 * fourierCoeff (fun t => (f t : ℂ)) n * fourier (n : ℤ) t).re := by
  induction N with
  | zero => simp [fourierPartialSum, h0]
  | succ N ih =>
    have hI : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]
      omega
    rw [fourierPartialSum, hI, Finset.sum_insert h1, Finset.sum_insert h2, ← fourierPartialSum,
      Complex.add_re, Complex.add_re, ih, Finset.sum_Icc_succ_top (by omega),
      fourierCoeff_neg_of_real, fourier_neg]
    have : (starRingEnd ℂ (fourierCoeff (fun t => (f t : ℂ)) ((N + 1 : ℕ) : ℤ)) *
        starRingEnd ℂ (fourier ((N + 1 : ℕ) : ℤ) t)).re =
        (fourierCoeff (fun t => (f t : ℂ)) ((N + 1 : ℕ) : ℤ) * fourier ((N + 1 : ℕ) : ℤ) t).re := by
      rw [← map_mul, Complex.conj_re]
    rw [this]
    simp only [Complex.mul_re]
    norm_num
    ring

/-- The residues mod `p` of the positive frequencies of `F`, the `n > 0` with `F̂(n) ≠ 0`. -/
def posSpectrumResidues (p : ℕ) (F : S1 → ℂ) : Finset (ZMod p) := by
  classical
  exact ((Finset.range p).filter
    fun j => ∃ n : ℕ, 0 < n ∧ n % p = j ∧ fourierCoeff F n ≠ 0).image fun j : ℕ => (j : ZMod p)

/-- **Remark 4.3** of arXiv:2503.19729, refined form, for uniform limits: let `p` be a prime and
`f : S¹ → ℝ` a function whose symmetric Fourier partial sums converge uniformly to `f`, with
`f̂(pk) = 0` for all `k`, and let `r` be the number of residues mod `p` of the frequencies `n > 0`
with `f̂(n) ≠ 0`. Then `f` has a zero on some closed interval of `S¹` of length `r/(r+1)`. -/
theorem remark_4_3_some_arc_limit {p : ℕ} [hp : Fact p.Prime] {f : S1 → ℝ}
    (hcoeff : ∀ k : ℤ, fourierCoeff (fun t => (f t : ℂ)) (p * k) = 0)
    (hconv : TendstoUniformly (fourierPartialSum fun t => (f t : ℂ)) (fun t => (f t : ℂ))
      Filter.atTop) :
    ∃ a₀ : ℝ, ∃ t ∈ arc a₀ ((posSpectrumResidues p fun t => (f t : ℂ)).card /
      ((posSpectrumResidues p fun t => (f t : ℂ)).card + 1)), f t = 0 := by
  classical
  set F : S1 → ℂ := fun t => (f t : ℂ) with hF
  set r := (posSpectrumResidues p F).card
  set ℓ : ℝ := r / (r + 1) with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 := by rw [hℓ, div_le_one (by positivity)]; linarith
  have hcont : Continuous f := by
    have : Continuous F := hconv.continuous (Filter.Frequently.of_forall
      fun N => continuous_finsetSum _ fun n _ => continuous_const.mul (fourier n).continuous)
    simpa [Function.comp_def, hF] using Complex.continuous_re.comp this
  have h0 : fourierCoeff F 0 = 0 := by simpa using hcoeff 0
  -- each partial sum has a zero on an interval of length `ℓ`
  have hzero : ∀ N : ℕ, ∃ a s : ℝ, s ∈ Icc a (a + ℓ) ∧ (fourierPartialSum F N s).re = 0 := by
    intro N
    set S := (Finset.Icc 1 N).filter fun n : ℕ => fourierCoeff F n ≠ 0
    have hS : ∀ k ∈ S, ¬ p ∣ k := by
      intro k hk ⟨m, hm⟩
      refine (Finset.mem_filter.1 hk).2 ?_
      simpa [hm] using hcoeff m
    have hsub : residuesMod p S ⊆ posSpectrumResidues p F := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      simp only [posSpectrumResidues]
      refine Finset.mem_image.2 ⟨k % p, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.mod_lt _ hp.out.pos), k, by simp at hk1; omega, rfl, hk2⟩, ZMod.natCast_mod k p⟩
    obtain ⟨a₀, ha₀⟩ := remark_4_3_some_arc hS fun n => 2 * fourierCoeff F n
    obtain ⟨t, ht, h0t⟩ := ha₀ 1
    obtain ⟨s, hs, rfl⟩ := arc_subset_arc_of_le
      (div_succ_le_div_succ_of_le (Finset.card_le_card hsub)) ht
    refine ⟨a₀, s, hs, ?_⟩
    rw [re_fourierPartialSum_eq f h0, ← h0t, Complex.re_sum]
    simp only [Pi.one_apply, one_mul]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnS => ?_
    have : fourierCoeff F n = 0 := by
      by_contra h
      exact hnS (Finset.mem_filter.2 ⟨hn, h⟩)
    simp [this]
  -- compactness
  set K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 2) ∩ {x | x.1 ≤ x.2} ∩ {x | x.2 ≤ x.1 + ℓ}
  have hK : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd))
      |>.inter_right (isClosed_le continuous_snd (continuous_fst.add continuous_const))
  have hKne : K.Nonempty := ⟨(0, 0), by simp [K, hℓ0]⟩
  have hg : Continuous fun x : ℝ × ℝ => |f (x.2 : S1)| :=
    (hcont.comp (continuous_quotient_mk'.comp continuous_snd)).abs
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hKne hg.continuousOn
  have hsmall : ∀ ε > 0, |f (x.2 : S1)| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.1 hconv ε hε).exists
    obtain ⟨a, s, ⟨hs1, hs2⟩, hzs⟩ := hzero N
    set m := ⌊a⌋
    have hy : (a - m, s - m) ∈ K := by
      have h1 := Int.floor_le a
      have h2 := Int.lt_floor_add_one a
      refine ⟨⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩, ?_⟩
      · change a - m ≤ s - m
        linarith
      · change s - m ≤ a - m + ℓ
        linarith
    have hfs : f ((s - m : ℝ) : S1) = f (s : S1) := by
      congr 1
      rw [AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
    refine (hxmin hy).trans ?_
    have hd := (hN (s : S1)).le
    rw [Complex.dist_eq] at hd
    have hre : |f (s : S1)| = |(F (s : S1) - fourierPartialSum F N (s : S1)).re| := by
      rw [Complex.sub_re, hzs, sub_zero]
      rfl
    simp only [hfs]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans hd
  have hfx : f (x.2 : S1) = 0 := by
    by_contra h
    have := hsmall (|f (x.2 : S1)| / 2) (by positivity)
    linarith [abs_pos.2 h]
  exact ⟨x.1, x.2, ⟨x.2, ⟨hxK.1.2, hxK.2⟩, rfl⟩, hfx⟩

/-! ### The example `f(t) = cos 2πt + (1/10) cos 8πt` -/

/-- `f(t) = cos 2πt + (1/10) cos 8πt`. -/
def remark43Example (t : S1) : ℝ := (fourier 1 t).re + 1 / 10 * (fourier 4 t).re

theorem remark43Example_coe (s : ℝ) :
    remark43Example s = cos (2 * π * s) + 1 / 10 * cos (2 * π * 4 * s) := by
  rw [remark43Example, fourier_coe_re_S1, fourier_coe_re_S1]
  push_cast
  ring_nf

theorem isTrigPoly_remark43Example : IsTrigPoly {1, 4} remark43Example := by
  refine ⟨fun _ => 0, fun k => if k = 1 then 1 else 1 / 10, fun t => ?_⟩
  rw [remark43Example_coe, Finset.sum_pair (by norm_num)]
  simp

/-- `f(t) ≥ 1/10 > 0` on `[−1/4, 1/4]`. -/
theorem remark43Example_pos {t : S1} (ht : t ∈ arc (-1 / 4) (1 / 2)) : 0 < remark43Example t := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := ht
  rw [remark43Example_coe]
  set x := 2 * π * s
  have hx : 2 * π * 4 * s = 2 * (2 * x) := by ring
  rw [hx, cos_two_mul, cos_two_mul]
  have hu : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hu1 : cos x ≤ 1 := cos_le_one x
  nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu,
    mul_nonneg (mul_nonneg hu hu) (sub_nonneg.2 hu1)]

/-- The Fourier coefficients of `f`: `1/2` at `±1`, `1/20` at `±4`, `0` elsewhere. -/
def remark43Coeff (n : ℤ) : ℂ :=
  if n = 1 ∨ n = -1 then 1 / 2 else if n = 4 ∨ n = -4 then 1 / 20 else 0

/-- The support `{1, −1, 4, −4}` of the Fourier coefficients of `f`. -/
def remark43Support : Finset ℤ := {1, -1, 4, -4}

theorem remark43Coeff_eq_zero {n : ℤ} (hn : n ∉ remark43Support) : remark43Coeff n = 0 := by
  simp only [remark43Support, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [remark43Coeff, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]

theorem remark43Example_eq_sum (t : S1) :
    (remark43Example t : ℂ) = ∑ n ∈ remark43Support, remark43Coeff n * fourier n t := by
  have h1 : fourier (-1) t = (starRingEnd ℂ) (fourier 1 t) := fourier_neg
  have h4 : fourier (-4) t = (starRingEnd ℂ) (fourier 4 t) := fourier_neg
  rw [remark43Example]
  push_cast
  rw [Complex.re_eq_add_conj, Complex.re_eq_add_conj]
  simp only [remark43Support, remark43Coeff]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h1, h4]
  norm_num
  ring

theorem fourierCoeff_remark43Example (m : ℤ) :
    fourierCoeff (fun t => (remark43Example t : ℂ)) m = remark43Coeff m := by
  have hfun : (fun t => (remark43Example t : ℂ)) =
      ∑ n ∈ remark43Support, fun t => remark43Coeff n * fourier n t := by
    ext t
    rw [remark43Example_eq_sum, Finset.sum_apply]
  rw [hfun, fourierCoeff.sum remark43Support (fun n t => remark43Coeff n * fourier n t)
    fun n _ => ((continuous_const.mul (fourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), Finset.sum_apply]
  simp_rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (remark43Coeff_eq_zero h).symm

theorem fourierPartialSum_remark43Example {N : ℕ} (hN : 4 ≤ N) (t : S1) :
    fourierPartialSum (fun t => (remark43Example t : ℂ)) N t = remark43Example t := by
  rw [fourierPartialSum, remark43Example_eq_sum]
  simp_rw [fourierCoeff_remark43Example]
  symm
  refine Finset.sum_subset (fun n hn => ?_) fun n _ hn => by rw [remark43Coeff_eq_zero hn, zero_mul]
  simp only [remark43Support, Finset.mem_insert, Finset.mem_singleton] at hn
  simp only [Finset.mem_Icc]
  omega

/-- **The example of Remark 4.3** of arXiv:2503.19729: for `p = 3`,
`f(t) = cos 2πt + (1/10) cos 8πt` satisfies the hypotheses of Remark 4.3 (`f̂(3k) = 0` for all `k`,
the symmetric partial sums converge uniformly to `f`, the spectrum is `{1, 4}` with `r = 1` residue
mod `3`), but `f` has no zero on the closed interval `[−1/4, 1/4]` of length `r/(r+1) = 1/2`. So
this `f` has a zero on some closed interval of length `r/(r+1)` (`remark_4_3_some_arc_trigPoly`) and
on every closed interval of length `(p − 1)/p = 2/3` (`remark_4_3_a`), but not on every closed
interval of length `r/(r+1)`. -/
theorem remark_4_3_example :
    (∀ k : ℤ, fourierCoeff (fun t => (remark43Example t : ℂ)) (3 * k) = 0) ∧
    TendstoUniformly (fourierPartialSum fun t => (remark43Example t : ℂ))
      (fun t => (remark43Example t : ℂ)) Filter.atTop ∧
    IsTrigPoly {1, 4} remark43Example ∧ (∀ k ∈ ({1, 4} : Finset ℕ), ¬ 3 ∣ k) ∧
    (residuesMod 3 {1, 4}).card = 1 ∧
    ∀ t ∈ arc (-1 / 4) ((residuesMod 3 {1, 4}).card / ((residuesMod 3 {1, 4}).card + 1)),
      remark43Example t ≠ 0 := by
  have hres : (residuesMod 3 {1, 4}).card = 1 := by decide
  refine ⟨fun k => ?_, ?_, isTrigPoly_remark43Example, by decide, hres, fun t ht => ?_⟩
  · rw [fourierCoeff_remark43Example]
    apply remark43Coeff_eq_zero
    simp only [remark43Support, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN t
    rw [fourierPartialSum_remark43Example hN, dist_self]
    exact hε
  · rw [hres, Nat.cast_one, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at ht
    exact (remark43Example_pos ht).ne'

end ZeroMeanRoots
