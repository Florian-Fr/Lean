module

public import TopComb.NumberTheory.ThreePrimeWindows.TransferenceDenseModel

/-!
# The transference principle for three summands

This file proves the analogue of Matomäki–Maynard–Shao, Proposition 3.1, with a general density
threshold `α` in place of `1/3` and the bounded case as an explicit `Prop`:

* `DenseThreeSum α`: **the bounded case** (MMS, Proposition 3.2, with `α` for `1/3`), in the form
  of `conv3_ge_dense` (NT6): for every `ε > 0` there are `η₀, c > 0` and `M₀` such that for
  `M ≥ M₀` and `f₁, f₂, f₃ : [1, M] → [0, 1]` with `APAvgLower f_i M η₀ (α + ε)`, one has
  `conv3 f₁ f₂ f₃ M J ≥ c M²` for every `J ∈ [M/2, M]`.
* `conv3_ge_of_denseThreeSum_zmod`: **the transference principle on `ZMod p`.** Let `0 ≤ α` and
  assume `DenseThreeSum α`; let `ε, K > 0`, `2 < q < 3` and `A` be given. There are `η, c > 0` and
  `M₀` such that for `M ≥ M₀`, every `p` with `3 M < p ≤ A M` and functions `0 ≤ f_i ≤ ν_i` on
  `[1, M]` (`i = 0, 1, 2`) with
  1. `‖∑_{j ≤ M} (ν_i(j) - 1) e(-jγ/p)‖ ≤ η M` for all `γ ∈ ZMod p` (Fourier uniformity),
  2. `∑_γ ‖∑_{j ≤ M} f_i(j) e(-jγ/p)‖^q ≤ K^q p M^(q-1)` (restriction estimate),
  3. `APAvgLower f_i M η (α + ε)` (progression averages),

  one has `conv3 f₀ f₁ f₂ M J ≥ c M²` for every `J ∈ [M/2, M]`.
* `conv3_ge_transference_of_dense`: the same with `p = 4 M` and the hypotheses in terms of
  `expSum` and `restrNorm` of `Basic.lean`; `conv3_ge_transference_of` is the statement
  `conv3_ge_transference` of the NT0 interface with `DenseThreeSum (23 / 50)` as hypothesis.

The proof follows MMS, Section 4.3: each `f_i` is split as `g_i + h_i` with the dense model
`g_i = bohrAvg S_i (embedIcc f_i)` over a Bohr set `S_i ⊆ [0, δ M]` of the large spectrum
(`exists_bohrSet`), `g_i ≤ 1 + O(η)` (`bohrAvg_le_one_add`), `‖ĥ_i‖_∞ ≤ δ M`
(`norm_rdft_sub_rdft_bohrAvg_le`) and inherited progression sums (`le_sum_bohrAvg`). The bounded
case applies to `g_i / (1 + τ)`; the difference of the triple convolutions of `f` and `g` is
written as three terms with one factor `h_i` each (instead of the seven terms of the source),
each bounded by `δ^(3-q) K^q M²` through `norm_sum_mul_mul_mul_le`. The modulus `p` need not be
prime; the frequencies are the elements of `ZMod p`, so that the hypotheses are the restrictions
to `θ = γ / p` of the statements over `ℝ/ℤ` of the source, with the integral `∫ |f̂|^q` replaced
by the average over `ZMod p`.

## References

* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Propositions 3.1 and 3.2, Lemma 4.3.
* X. Shao, *A density version of the Vinogradov three primes theorem*, arXiv:1206.6139.
* B. Green, *Roth's theorem in the primes*, arXiv:math/0302311.
-/

@[expose] public section

open Finset ZMod

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- **The bounded case at threshold `α`** (MMS, Proposition 3.2, with `α` in place of `1/3`), in
the form of `conv3_ge_dense`: for every `ε > 0` there are `η₀, c > 0` and `M₀` such that for
`M ≥ M₀` and `f₁, f₂, f₃ : [1, M] → [0, 1]` whose sums along the progressions of length at least
`η₀ M` in `[1, M]` are at least `α + ε` times their length, `conv3 f₁ f₂ f₃ M J ≥ c M²` for all
`J ∈ [M/2, M]`. -/
def DenseThreeSum (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η₀ c : ℝ, 0 < η₀ ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ f₁ f₂ f₃ : ℕ → ℝ,
      (∀ j ∈ Icc 1 M, 0 ≤ f₁ j ∧ f₁ j ≤ 1) → (∀ j ∈ Icc 1 M, 0 ≤ f₂ j ∧ f₂ j ≤ 1) →
      (∀ j ∈ Icc 1 M, 0 ≤ f₃ j ∧ f₃ j ≤ 1) →
      APAvgLower f₁ M η₀ (α + ε) → APAvgLower f₂ M η₀ (α + ε) → APAvgLower f₃ M η₀ (α + ε) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 f₁ f₂ f₃ M J

section Convolution

variable {p : ℕ} [NeZero p]

/-- The triple convolution of nonnegative functions is monotone. -/
theorem tripleConv_mono {a b c a' b' c' : ZMod p → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hc : ∀ x, 0 ≤ c x) (haa : ∀ x, a x ≤ a' x) (hbb : ∀ x, b x ≤ b' x) (hcc : ∀ x, c x ≤ c' x)
    (J : ZMod p) : tripleConv a b c J ≤ tripleConv a' b' c' J :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul (mul_le_mul (haa x) (hbb y) (hb y) ((ha x).trans (haa x))) (hcc _) (hc _)
      (mul_nonneg ((ha x).trans (haa x)) ((hb y).trans (hbb y)))

/-- `conv3` is monotone in nonnegative functions. -/
theorem conv3_mono_of_nonneg {M J : ℕ} {f₁ f₂ f₃ g₁ g₂ g₃ : ℕ → ℝ}
    (h₁ : ∀ j ∈ Icc 1 M, 0 ≤ f₁ j ∧ f₁ j ≤ g₁ j) (h₂ : ∀ j ∈ Icc 1 M, 0 ≤ f₂ j ∧ f₂ j ≤ g₂ j)
    (h₃ : ∀ j ∈ Icc 1 M, 0 ≤ f₃ j ∧ f₃ j ≤ g₃ j) :
    conv3 f₁ f₂ f₃ M J ≤ conv3 g₁ g₂ g₃ M J := by
  unfold conv3
  refine sum_le_sum fun j₁ hj₁ => sum_le_sum fun j₂ hj₂ => sum_le_sum fun j₃ hj₃ => ?_
  have a := h₁ j₁ hj₁
  have b := h₂ j₂ hj₂
  have c := h₃ j₃ hj₃
  split_ifs
  · exact mul_le_mul (mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)) c.2 c.1
      (mul_nonneg (a.1.trans a.2) (b.1.trans b.2))
  · exact le_rfl

/-- The difference of two triple convolutions as three terms with one difference each. -/
theorem tripleConv_sub_tripleConv (a b c a' b' c' : ZMod p → ℝ) (J : ZMod p) :
    tripleConv a b c J - tripleConv a' b' c' J =
      tripleConv (fun x => a x - a' x) b c J + tripleConv a' (fun x => b x - b' x) c J +
        tripleConv a' b' (fun x => c x - c' x) J := by
  simp only [tripleConv, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem rdft_sub (F G : ZMod p → ℝ) (γ : ZMod p) :
    rdft (fun x => F x - G x) γ = rdft F γ - rdft G γ := by
  simp only [rdft, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

/-- The error terms of the transference: if the product of the Fourier coefficients of `a, b, c`
is `X Y Z` with `‖X‖ ≤ D` and `q`-th power sums of `X, Y, Z` at most `B`, then
`p |tripleConv a b c J| ≤ D^(3-q) B`. -/
theorem mul_abs_tripleConv_le {a b c : ZMod p → ℝ} (J : ZMod p) {q D B : ℝ} (hq : 2 < q)
    (hq3 : q ≤ 3) (hD : 0 ≤ D) (X Y Z : ZMod p → ℂ)
    (hprod : ∀ γ, rdft a γ * rdft b γ * rdft c γ = X γ * Y γ * Z γ) (hXD : ∀ γ, ‖X γ‖ ≤ D)
    (hX : ∑ γ, ‖X γ‖ ^ q ≤ B) (hY : ∑ γ, ‖Y γ‖ ^ q ≤ B) (hZ : ∑ γ, ‖Z γ‖ ^ q ≤ B) :
    (p : ℝ) * |tripleConv a b c J| ≤ D ^ (3 - q) * B := by
  have h := congrArg norm (sum_rdft_mul_eq_tripleConv a b c J)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
  rw [← h]
  simp only [hprod]
  exact norm_sum_mul_mul_mul_le univ X Y Z _ hq hq3
    (fun γ _ => (norm_stdAddChar_eq_one _).le) (fun γ _ => hXD γ) hX hY hZ hD

end Convolution

section Constants

/-- The number of cells of the pigeonhole argument for Bohr sets with at most
`⌊A K^q / δ^q⌋` frequencies and mesh `δ / 4`. -/
noncomputable def bohrConst (δ K q A : ℝ) : ℕ :=
  ((⌊2 / (δ / 4)⌋₊ + 1) * (⌊2 / (δ / 4)⌋₊ + 1)) ^ ⌊A * K ^ q / δ ^ q⌋₊

theorem one_le_bohrConst (δ K q A : ℝ) : 1 ≤ bohrConst δ K q A :=
  Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- Small `δ` make the error terms small: `3 δ^(3-q) K^q ≤ c / 2` for `δ ≤ δ₁`. -/
theorem exists_rpow_le {c K q : ℝ} (hc : 0 < c) (hK : 0 < K) (hq3 : q < 3) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₁ → 3 * δ ^ (3 - q) * K ^ q ≤ c / 2 := by
  have hKq : 0 < K ^ q := Real.rpow_pos_of_pos hK q
  have hx : 0 < c / (6 * K ^ q) := by positivity
  refine ⟨(c / (6 * K ^ q)) ^ (1 / (3 - q)), Real.rpow_pos_of_pos hx _, fun δ hδ hδ₁ => ?_⟩
  have h := Real.rpow_le_rpow hδ hδ₁ (by linarith : (0 : ℝ) ≤ 3 - q)
  rw [← Real.rpow_mul hx.le, show 1 / (3 - q) * (3 - q) = 1 by field_simp, Real.rpow_one] at h
  calc 3 * δ ^ (3 - q) * K ^ q ≤ 3 * (c / (6 * K ^ q)) * K ^ q := by gcongr
    _ = c / 2 := by field_simp; ring

theorem rpow_error_eq {δ M K q P : ℝ} (hδ : 0 ≤ δ) (hM : 0 < M) :
    (δ * M) ^ (3 - q) * (K ^ q * P * M ^ (q - 1)) = P * (δ ^ (3 - q) * K ^ q * M ^ 2) := by
  rw [Real.mul_rpow hδ hM.le]
  have : M ^ (3 - q) * M ^ (q - 1) = M ^ 2 := by
    rw [← Real.rpow_add hM, show 3 - q + (q - 1) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  calc δ ^ (3 - q) * M ^ (3 - q) * (K ^ q * P * M ^ (q - 1)) =
        P * (δ ^ (3 - q) * K ^ q * (M ^ (3 - q) * M ^ (q - 1))) := by ring
    _ = _ := by rw [this]

variable {p : ℕ} [NeZero p]

/-- **The Bohr set of the large spectrum.** If `∑_γ |F̂(γ)|^q ≤ K^q p M^(q-1)`, `p ≤ A M` and
`2 C ≤ δ M` with `C = bohrConst δ K q A`, then some `S ⊆ [0, δ M]` with `|S| ≥ δ M / (2 C)` has
characters within `δ / 2` of each other at every `γ` with `|F̂(γ)| ≥ δ M`. -/
theorem exists_bohrSet_of_sum_rpow_le {M : ℕ} (F : ZMod p → ℝ) {δ K q A : ℝ} (hδ : 0 < δ)
    (hK : 0 < K) (hq : 0 < q) (hM : (0 : ℝ) < M) (hpA : (p : ℝ) ≤ A * M)
    (hres : ∑ γ, ‖rdft F γ‖ ^ q ≤ K ^ q * p * (M : ℝ) ^ (q - 1))
    (hC : 2 * (bohrConst δ K q A : ℝ) ≤ δ * M) :
    ∃ S : Finset ℕ, (∀ s ∈ S, (s : ℝ) ≤ δ * M) ∧ δ * M / (2 * (bohrConst δ K q A : ℝ)) ≤ #S ∧
      ∀ γ : ZMod p, δ * M ≤ ‖rdft F γ‖ → ∀ s ∈ S, ∀ s' ∈ S,
        ‖stdAddChar ((s : ZMod p) * γ) - stdAddChar ((s' : ZMod p) * γ)‖ ≤ δ / 2 := by
  classical
  set C := bohrConst δ K q A
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast one_le_bohrConst δ K q A
  set T := (univ : Finset (ZMod p)).filter fun γ => δ * M ≤ ‖rdft F γ‖
  have hKq : 0 < K ^ q := Real.rpow_pos_of_pos hK q
  have hδM : 0 < δ * M := mul_pos hδ hM
  -- the size of the large spectrum
  have hT : #T ≤ ⌊A * K ^ q / δ ^ q⌋₊ := by
    refine Nat.le_floor ?_
    have h1 := card_filter_mul_rpow_le (rdft F) hδM hq
    have h2 : K ^ q * p * (M : ℝ) ^ (q - 1) ≤ (A * K ^ q / δ ^ q) * (δ * M) ^ q := by
      rw [Real.mul_rpow hδ.le hM.le, Real.rpow_sub_one hM.ne']
      have hδq : 0 < δ ^ q := Real.rpow_pos_of_pos hδ q
      have hMq : 0 < (M : ℝ) ^ q := Real.rpow_pos_of_pos hM q
      calc K ^ q * p * ((M : ℝ) ^ q / M) ≤ K ^ q * (A * M) * ((M : ℝ) ^ q / M) := by gcongr
        _ = A * K ^ q / δ ^ q * (δ ^ q * (M : ℝ) ^ q) := by field_simp
    have h3 := (h1.trans hres).trans h2
    exact le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hδM q)
  -- the number of elements of the Bohr set
  set L := ⌊δ * M⌋₊
  set n := ⌈δ * M / (2 * (C : ℝ))⌉₊
  have hn : ((⌊2 / (δ / 4)⌋₊ + 1) * (⌊2 / (δ / 4)⌋₊ + 1)) ^ #T * n ≤ L + 1 := by
    have hpow : ((⌊2 / (δ / 4)⌋₊ + 1) * (⌊2 / (δ / 4)⌋₊ + 1)) ^ #T ≤ C :=
      Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hT
    refine (Nat.mul_le_mul_right n hpow).trans ?_
    have h1 : (n : ℝ) < δ * M / (2 * C) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : δ * M < L + 1 := Nat.lt_floor_add_one _
    have h3 : (C : ℝ) * n < L + 1 := by
      calc (C : ℝ) * n ≤ C * (δ * M / (2 * C) + 1) := by gcongr
        _ = δ * M / 2 + C := by field_simp
        _ ≤ δ * M := by linarith
        _ < L + 1 := h2
    exact_mod_cast h3.le
  obtain ⟨S, hSL, hSn, hS⟩ := exists_bohrSet (p := p) T L n (σ := δ / 4) (by positivity) hn
  refine ⟨S, fun s hs => ?_, (Nat.le_ceil _).trans (Nat.cast_le.2 hSn), ?_⟩
  · have := mem_range.1 (hSL hs)
    have h1 : (s : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 this
    exact h1.trans (Nat.floor_le hδM.le)
  · intro γ hγ s hs s' hs'
    have := hS γ (mem_filter.2 ⟨mem_univ _, hγ⟩) s hs s' hs'
    linarith

end Constants

/-- **The transference principle on `ZMod p`** (Matomäki–Maynard–Shao, Proposition 3.1, with
threshold `α` and the bounded case `DenseThreeSum α` as hypothesis). For `ε, K > 0`, `2 < q < 3`
and `A` there are `η, c > 0` and `M₀` such that for `M ≥ M₀`, `3 M < p ≤ A M` and `0 ≤ f_i ≤ ν_i`
on `[1, M]` with `‖ν̂_i - 1̂_{[1, M]}‖_∞ ≤ η M` on `ZMod p`, `∑_γ |f̂_i(γ)|^q ≤ K^q p M^(q-1)` and
`APAvgLower f_i M η (α + ε)`, one has `conv3 f₀ f₁ f₂ M J ≥ c M²` for every `J ∈ [M/2, M]`. -/
theorem conv3_ge_of_denseThreeSum_zmod {α : ℝ} (hα : 0 ≤ α) (hdense : DenseThreeSum α)
    {ε K q A : ℝ} (hε : 0 < ε) (hK : 0 < K) (hq : 2 < q) (hq3 : q < 3) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (p : ℕ) [NeZero p], 3 * M < p →
      (p : ℝ) ≤ A * M → ∀ f ν : Fin 3 → ℕ → ℝ,
      (∀ i, ∀ j ∈ Icc 1 M, 0 ≤ f i j ∧ f i j ≤ ν i j) →
      (∀ i (γ : ZMod p),
        ‖∑ j ∈ Icc 1 M, ((ν i j : ℂ) - 1) * stdAddChar (-((j : ZMod p) * γ))‖ ≤ η * M) →
      (∀ i, ∑ γ : ZMod p, ‖∑ j ∈ Icc 1 M, (f i j : ℂ) * stdAddChar (-((j : ZMod p) * γ))‖ ^ q ≤
        K ^ q * p * (M : ℝ) ^ (q - 1)) →
      (∀ i, APAvgLower (f i) M η (α + ε)) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 (f 0) (f 1) (f 2) M J := by
  obtain ⟨ηB, cB, hηB, hcB, MB, hB⟩ := hdense (ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := exists_rpow_le hcB hK hq3
  set β := α + ε with hβ_def
  have hβ : 0 ≤ β := by positivity
  have hden : 0 < 2 * (1 + 2 * β / ε) := by positivity
  have hden2 : 2 ≤ 2 * (1 + 2 * β / ε) := by
    have : 0 ≤ 2 * β / ε := by positivity
    linarith
  set δ := min (min 1 (ηB / (2 * (1 + 2 * β / ε)))) δ₁ with hδ_def
  have hδ0 : 0 < δ := lt_min (lt_min one_pos (div_pos hηB hden)) hδ₁
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ * (2 * (1 + 2 * β / ε)) ≤ ηB := by
    have : δ ≤ ηB / (2 * (1 + 2 * β / ε)) := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hden] at this
  have hδη' : 2 * δ ≤ ηB := by nlinarith
  have hδc : 3 * δ ^ (3 - q) * K ^ q ≤ cB / 2 := hδ₁c δ hδ0.le (min_le_right _ _)
  set C := bohrConst δ K q A with hC_def
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast one_le_bohrConst δ K q A
  set τ := ε / (4 * α + ε) with hτ_def
  have hτ0 : 0 < τ := by positivity
  set η := min (min 1 (ηB / 2)) (τ * δ / (2 * C)) with hη_def
  have hη0 : 0 < η := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηB : η ≤ ηB / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hητ : η * (2 * C) ≤ τ * δ := by
    have := (min_le_right _ _ : η ≤ τ * δ / (2 * C))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨η, cB / 2, hη0, by positivity, max MB ⌈2 * C / δ⌉₊, ?_⟩
  intro M hM p _ hp hpA f ν hfν hν hres hAP J hJ hJM
  have hMB : MB ≤ M := (le_max_left _ _).trans hM
  have hMC : 2 * (C : ℝ) ≤ δ * M := by
    have : 2 * (C : ℝ) / δ ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM)
    rw [div_le_iff₀ hδ0] at this
    linarith
  have hMpos : (0 : ℝ) < M := pos_of_mul_pos_right (by linarith) hδ0.le
  have hMp : M < p := by omega
  have hJp : J < p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_neZero p
  set Bq := K ^ q * p * (M : ℝ) ^ (q - 1) with hBq
  set F : Fin 3 → ZMod p → ℝ := fun i => embedIcc p M (f i) with hF_def
  have hf0 : ∀ i, ∀ j ∈ Icc 1 M, 0 ≤ f i j := fun i j hj => (hfν i j hj).1
  have hF0 : ∀ i x, 0 ≤ F i x := fun i => embedIcc_nonneg (hf0 i)
  have hFres : ∀ i, ∑ γ, ‖rdft (F i) γ‖ ^ q ≤ Bq := fun i => by
    simpa only [F, rdft_embedIcc] using hres i
  -- the Bohr sets
  have hS : ∀ i : Fin 3, ∃ S : Finset ℕ, (∀ s ∈ S, (s : ℝ) ≤ δ * M) ∧
      δ * M / (2 * (C : ℝ)) ≤ #S ∧ ∀ γ : ZMod p, δ * M ≤ ‖rdft (F i) γ‖ → ∀ s ∈ S, ∀ s' ∈ S,
        ‖stdAddChar ((s : ZMod p) * γ) - stdAddChar ((s' : ZMod p) * γ)‖ ≤ δ / 2 :=
    fun i => exists_bohrSet_of_sum_rpow_le (F i) hδ0 hK (by linarith) hMpos hpA (hFres i) hMC
  choose S hSL hScard hSκ using hS
  have hSpos : ∀ i, (0 : ℝ) < #(S i) := fun i =>
    lt_of_lt_of_le (by positivity) (hScard i)
  have hSne : ∀ i, (S i).Nonempty := fun i => Finset.card_pos.1 (by exact_mod_cast hSpos i)
  have hSp : ∀ i, ∀ s ∈ S i, s < p := fun i s hs => by
    have h1 : (s : ℝ) ≤ M := (hSL i s hs).trans (mul_le_of_le_one_left hMpos.le hδ1)
    have h2 : s ≤ M := by exact_mod_cast h1
    omega
  have hSLnat : ∀ i, ∀ s ∈ S i, s ≤ ⌊δ * M⌋₊ := fun i s hs => Nat.le_floor (hSL i s hs)
  -- the dense models
  set g : Fin 3 → ZMod p → ℝ := fun i => bohrAvg (S i) (F i) with hg_def
  have hg0 : ∀ i x, 0 ≤ g i x := fun i x => bohrAvg_nonneg _ (hF0 i) x
  have hg1 : ∀ i x, g i x ≤ 1 + τ := by
    intro i x
    refine (bohrAvg_le_one_add hMp (hSne i) (hSp i) (hfν i) (hν i) x).trans ?_
    have hpos : 0 < δ * M / (2 * C) := by positivity
    have h1 : η * M / #(S i) ≤ η * M / (δ * M / (2 * C)) :=
      div_le_div_of_nonneg_left (by positivity) hpos (hScard i)
    have h2 : η * M / (δ * M / (2 * C)) = η * (2 * C) / δ := by field_simp
    have h3 : η * (2 * C) / δ ≤ τ := by rw [div_le_iff₀ hδ0]; linarith
    linarith
  have hfsum : ∀ i, ∑ j ∈ Icc 1 M, f i j ≤ (1 + η) * M := fun i =>
    (sum_le_sum fun j hj => (hfν i j hj).2).trans (sum_le_of_norm_sub_le (hν i))
  have hκδ : δ / 2 * ((1 + η) * M) ≤ δ * M := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 2)
      hMpos.le) (by positivity : (0 : ℝ) ≤ δ / 2)
    linarith
  have hh : ∀ i γ, ‖rdft (F i) γ - rdft (g i) γ‖ ≤ δ * M := fun i γ =>
    norm_rdft_sub_rdft_bohrAvg_le (hSne i) (hf0 i) (hfsum i) (hSκ i) hκδ γ
  have hgres : ∀ i, ∑ γ, ‖rdft (g i) γ‖ ^ q ≤ Bq := fun i =>
    (sum_le_sum fun γ _ => Real.rpow_le_rpow (norm_nonneg _) (norm_rdft_bohrAvg_le _ γ)
      (by linarith)).trans (hFres i)
  have hhres : ∀ i, ∑ γ, ‖rdft (F i) γ - rdft (g i) γ‖ ^ q ≤ Bq := fun i =>
    (sum_le_sum fun γ _ => Real.rpow_le_rpow (norm_nonneg _)
      (norm_rdft_sub_rdft_bohrAvg_le_norm _ γ) (by linarith)).trans (hFres i)
  -- the three error terms
  have hE : ∀ (a b c : ZMod p → ℝ) (X Y Z : ZMod p → ℂ),
      (∀ γ, rdft a γ * rdft b γ * rdft c γ = X γ * Y γ * Z γ) → (∀ γ, ‖X γ‖ ≤ δ * M) →
      ∑ γ, ‖X γ‖ ^ q ≤ Bq → ∑ γ, ‖Y γ‖ ^ q ≤ Bq → ∑ γ, ‖Z γ‖ ^ q ≤ Bq →
      |tripleConv a b c (J : ZMod p)| ≤ δ ^ (3 - q) * K ^ q * (M : ℝ) ^ 2 := by
    intro a b c X Y Z hprod hXD hX hY hZ
    have := mul_abs_tripleConv_le (J : ZMod p) hq hq3.le (by positivity) X Y Z hprod hXD hX hY hZ
    rw [hBq, rpow_error_eq hδ0.le hMpos] at this
    exact le_of_mul_le_mul_left this hp0
  have e1 := hE (fun x => F 0 x - g 0 x) (F 1) (F 2) (fun γ => rdft (F 0) γ - rdft (g 0) γ)
    (rdft (F 1)) (rdft (F 2)) (fun γ => by rw [rdft_sub]) (hh 0) (hhres 0) (hFres 1) (hFres 2)
  have e2 := hE (g 0) (fun x => F 1 x - g 1 x) (F 2) (fun γ => rdft (F 1) γ - rdft (g 1) γ)
    (rdft (g 0)) (rdft (F 2)) (fun γ => by rw [rdft_sub]; ring) (hh 1) (hhres 1) (hgres 0)
    (hFres 2)
  have e3 := hE (g 0) (g 1) (fun x => F 2 x - g 2 x) (fun γ => rdft (F 2) γ - rdft (g 2) γ)
    (rdft (g 0)) (rdft (g 1)) (fun γ => by rw [rdft_sub]; ring) (hh 2) (hhres 2) (hgres 0)
    (hgres 1)
  have hdecomp := tripleConv_sub_tripleConv (F 0) (F 1) (F 2) (g 0) (g 1) (g 2) (J : ZMod p)
  -- the main term
  set G : Fin 3 → ℕ → ℝ := fun i j => g i j / (1 + τ) with hG_def
  have hGb : ∀ i, ∀ j ∈ Icc 1 M, 0 ≤ G i j ∧ G i j ≤ 1 := fun i j _ =>
    ⟨div_nonneg (hg0 i j) (by positivity), (div_le_one (by positivity)).2 (hg1 i j)⟩
  have hGap : ∀ i, APAvgLower (G i) M ηB (α + ε / 4) := by
    intro i a d m ha hd hm0 hlast hm
    have hAPin := ap_mem_Icc_of_last_le ha hlast
    have hL : (⌊δ * M⌋₊ : ℝ) ≤ δ * M := Nat.floor_le (by positivity)
    have hm' : η * M + ⌊δ * M⌋₊ ≤ m := by
      have h1 := mul_le_mul_of_nonneg_right hηB hMpos.le
      have h2 := mul_le_mul_of_nonneg_right hδη' hMpos.le
      linarith
    have key := le_sum_bohrAvg hMp hβ (hf0 i) (hAP i) (hSne i) (hSLnat i) hd hAPin hm'
    have hβL : β * ⌊δ * M⌋₊ ≤ ε / 2 * m := by
      have e : ε / 2 * (δ * (2 * (1 + 2 * β / ε)) * M) = ε * δ * M + 2 * β * δ * M := by
        field_simp
      have h1 : δ * (2 * (1 + 2 * β / ε)) * M ≤ m := (mul_le_mul_of_nonneg_right hδη
        hMpos.le).trans hm
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 2)
      have h3 : β * ⌊δ * M⌋₊ ≤ β * (δ * M) := mul_le_mul_of_nonneg_left hL hβ
      have h4 : 0 ≤ β * δ * M := by positivity
      have h5 : 0 ≤ ε * δ * M := by positivity
      linarith
    have h2 : (α + ε / 2) * m ≤ β * ((m : ℝ) - ⌊δ * M⌋₊) := by
      rw [hβ_def] at hβL ⊢; linarith
    have h3 : (α + ε / 4) * (1 + τ) = α + ε / 2 := by
      rw [hτ_def]; field_simp; ring
    calc (α + ε / 4) * m = (α + ε / 2) * m / (1 + τ) := by
          rw [← h3]; field_simp
      _ ≤ (∑ k ∈ range m, g i ((a + d * k : ℕ) : ZMod p)) / (1 + τ) :=
          div_le_div_of_nonneg_right (h2.trans key) (by positivity)
      _ = ∑ k ∈ range m, G i (a + d * k) := by rw [Finset.sum_div]
  have hmain := hB M hMB (G 0) (G 1) (G 2) (hGb 0) (hGb 1) (hGb 2) (hGap 0) (hGap 1) (hGap 2)
    J hJ hJM
  have hGg : ∀ i, ∀ j ∈ Icc 1 M, 0 ≤ G i j ∧ G i j ≤ g i j := fun i j hj =>
    ⟨(hGb i j hj).1, div_le_self (hg0 i j) (by linarith)⟩
  have hmain' : conv3 (G 0) (G 1) (G 2) M J ≤ tripleConv (g 0) (g 1) (g 2) J := by
    calc conv3 (G 0) (G 1) (G 2) M J ≤ conv3 (fun j => g 0 j) (fun j => g 1 j)
          (fun j => g 2 j) M J := conv3_mono_of_nonneg (hGg 0) (hGg 1) (hGg 2)
      _ = tripleConv (embedIcc p M fun j => g 0 j) (embedIcc p M fun j => g 1 j)
          (embedIcc p M fun j => g 2 j) J := (tripleConv_embedIcc hp hJp _ _ _).symm
      _ ≤ tripleConv (g 0) (g 1) (g 2) J :=
          tripleConv_mono (embedIcc_nonneg fun j _ => hg0 0 j)
            (embedIcc_nonneg fun j _ => hg0 1 j) (embedIcc_nonneg fun j _ => hg0 2 j)
            (embedIcc_comp_le hMp (hg0 0)) (embedIcc_comp_le hMp (hg0 1))
            (embedIcc_comp_le hMp (hg0 2)) _
  have hFJ : tripleConv (F 0) (F 1) (F 2) J = conv3 (f 0) (f 1) (f 2) M J :=
    tripleConv_embedIcc hp hJp _ _ _
  rw [← hFJ]
  have hδc' := mul_le_mul_of_nonneg_right hδc (sq_nonneg (M : ℝ))
  have a1 := (abs_le.1 e1).1
  have a2 := (abs_le.1 e2).1
  have a3 := (abs_le.1 e3).1
  linarith

/-- **The transference principle on `ℤ/4Mℤ`** in the notation of `Basic.lean`: the hypotheses
are the Fourier uniformity of `ν_i` at the frequencies `γ / (4M)`, the restriction estimate
`restrNorm f_i M q ≤ K^q M^(q-1)` and `APAvgLower f_i M η (α + ε)`. -/
theorem conv3_ge_transference_of_dense {α : ℝ} (hα : 0 ≤ α) (hdense : DenseThreeSum α)
    {q K ε : ℝ} (hq₂ : 2 < q) (hq₃ : q < 3) (hK : 0 < K) (hε : 0 < ε) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ f ν : Fin 3 → ℕ → ℝ,
      (∀ i, ∀ j ∈ Icc 1 M, 0 ≤ f i j ∧ f i j ≤ ν i j) →
      (∀ i, APAvgLower (f i) M η (α + ε)) →
      (∀ i, ∀ γ ∈ range (4 * M), ‖expSum (ν i) M ((γ : ℝ) / (4 * M)) -
          expSum (fun _ => 1) M ((γ : ℝ) / (4 * M))‖ ≤ η * M) →
      (∀ i, restrNorm (f i) M q ≤ K ^ q * (M : ℝ) ^ (q - 1)) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 (f 0) (f 1) (f 2) M J := by
  obtain ⟨η, c, hη, hc, M₀, h⟩ :=
    conv3_ge_of_denseThreeSum_zmod (A := 4) hα hdense hε hK hq₂ hq₃
  refine ⟨η, c, hη, hc, max M₀ 1, fun M hM f ν hfν hAP hν hres J hJ hJM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have : NeZero (4 * M) := ⟨by omega⟩
  have hcast : ((4 * M : ℕ) : ℝ) = 4 * M := by push_cast; ring
  refine h M ((le_max_left _ _).trans hM) (4 * M) (by omega) (by rw [hcast]) f ν hfν
    (fun i γ => ?_) (fun i => ?_) hAP J hJ hJM
  · have h1 := hν i γ.val (mem_range.2 (ZMod.val_lt γ))
    rw [← hcast, expSum_div_eq_sum_stdAddChar, expSum_div_eq_sum_stdAddChar,
      ZMod.natCast_zmod_val, ← Finset.sum_sub_distrib] at h1
    simpa only [Complex.ofReal_one, sub_mul] using h1
  · have h1 := hres i
    rw [restrNorm, div_le_iff₀ (by positivity)] at h1
    rw [sum_zmod_eq_sum_range]
    calc ∑ γ ∈ range (4 * M), ‖∑ j ∈ Icc 1 M,
          (f i j : ℂ) * stdAddChar (-((j : ZMod (4 * M)) * (γ : ZMod (4 * M))))‖ ^ q
        = ∑ γ ∈ range (4 * M), ‖expSum (f i) M ((γ : ℝ) / (4 * M))‖ ^ q := by
          refine sum_congr rfl fun γ _ => ?_
          rw [← hcast, expSum_div_eq_sum_stdAddChar]
      _ ≤ K ^ q * (M : ℝ) ^ (q - 1) * (4 * M) := h1
      _ = K ^ q * ((4 * M : ℕ) : ℝ) * (M : ℝ) ^ (q - 1) := by rw [hcast]; ring

/-- The statement `conv3_ge_transference` of the NT0 interface (threshold `23/50`, `K ≥ 1`), with
the bounded case `DenseThreeSum (23 / 50)` (NT6, `conv3_ge_dense`) as hypothesis. -/
theorem conv3_ge_transference_of (hdense : DenseThreeSum (23 / 50)) {q K ε : ℝ} (hq₂ : 2 < q)
    (hq₃ : q < 3) (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ f ν : Fin 3 → ℕ → ℝ,
      (∀ i, ∀ j ∈ Icc 1 M, 0 ≤ f i j ∧ f i j ≤ ν i j) →
      (∀ i, APAvgLower (f i) M η (23 / 50 + ε)) →
      (∀ i, ∀ γ ∈ range (4 * M), ‖expSum (ν i) M ((γ : ℝ) / (4 * M)) -
          expSum (fun _ => 1) M ((γ : ℝ) / (4 * M))‖ ≤ η * M) →
      (∀ i, restrNorm (f i) M q ≤ K ^ q * (M : ℝ) ^ (q - 1)) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 (f 0) (f 1) (f 2) M J :=
  conv3_ge_transference_of_dense (by norm_num) hdense hq₂ hq₃ (by linarith) hε

end TopComb.NumberTheory.ThreePrimeWindows
