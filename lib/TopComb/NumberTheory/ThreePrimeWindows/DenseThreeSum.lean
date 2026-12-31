module

public import TopComb.NumberTheory.ThreePrimeWindows.PopularSums
public import TopComb.NumberTheory.ThreePrimeWindows.Basic

/-!
# The bounded case of the transference (Props 3.3′ and 3.2′)

* `TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_lt`: **Prop 3.3′.** For
  `2 / (3 + θ) < α ≤ 1` (`θ = (1 + √5) / 2`, `2 / (3 + θ) ≈ 0.4331`) there are `η₀, η_p, ε' > 0`
  and `N₀` such that for `N ≥ N₀` and sets `A₁, A₂ ⊆ [1, N]` of density at least `α` on every
  progression in `[1, N]` with at least `η₀ N` terms, at least `(2 - 2α + ε') N` integers of
  `[1, 2N]` have at least `η_p N` representations `a₁ + a₂`;
* `TopComb.NumberTheory.ThreePrimeWindows.conv3_ge_dense_of_lt`: **Prop 3.2′.** For the same `α`
  and `ε > 0` there are `η₀, c > 0` and `M₀` such that for `M ≥ M₀` and
  `f₁, f₂, f₃ : [1, M] → [0, 1]` with average at least `α + ε` on every progression in `[1, M]` with at least `η₀ M` terms,
  `Σ_{j₁ + j₂ + j₃ = J} f₁(j₁) f₂(j₂) f₃(j₃) ≥ c M²` for every `J ∈ [M/2, M]`;
* `card_popularSums_ge`, `conv3_ge_dense`: the instances `α = 23/50` used for the three primes
  theorem.

Prop 3.2′ is Matomäki–Maynard–Shao, Proposition 3.2, with the threshold `α` in place of `1/3`
(their deduction from Proposition 3.3 in Section 4.2), and Prop 3.3′ replaces their
Proposition 3.3 (see `PopularSums.lean`). As in the source, the statements need `N ≥ N₀` and
`M ≥ M₀`: for `M = 1` the hypotheses of Prop 3.2′ hold for `f₁ = f₂ = f₃ = 1` and the sum is `0`.

## References

* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Propositions 3.2 and 3.3 and Section 4.2.
* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060.
-/

@[expose] public section

open Finset

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- `r_{A + B}` of the images in `ℤ` of two sets of natural numbers. -/
theorem repCount_image_natCast (A₁ A₂ : Finset ℕ) (x : ℕ) :
    repCount (A₁.image (Nat.cast : ℕ → ℤ)) (A₂.image Nat.cast) (x : ℤ) =
      #((A₁ ×ˢ A₂).filter fun p => p.1 + p.2 = x) := by
  unfold repCount
  rw [← prodMap_image_product, filter_image,
    card_image_of_injective _ (Nat.cast_injective.prodMap Nat.cast_injective)]
  congr 1
  ext p
  simp only [mem_filter, Prod.map_fst, Prod.map_snd]
  constructor
  · intro h; exact ⟨h.1, by exact_mod_cast h.2⟩
  · intro h; exact ⟨h.1, by exact_mod_cast h.2⟩

/-- A set of natural numbers of density at least `α` on progressions has at least `α m` elements
in each block of `[1, N]`. -/
theorem le_card_inter_block {A₁ : Finset ℕ} {N : ℕ} {η α : ℝ}
    (h : APAvgLower (fun j => if j ∈ A₁ then 1 else 0) N η α) {k m j c : ℕ} (hj : j < k)
    (hc : c < 2) (hm : 1 ≤ m) (hkm : 2 * (k * m) ≤ N) (hη : η * N ≤ m) :
    α * m ≤ #((A₁.image (Nat.cast : ℕ → ℤ)) ∩ block m j c) := by
  have hmj : m * j + m ≤ k * m := by nlinarith
  have h1 := h (2 * (m * j) + 1 + c) 2 m (by omega) (by norm_num) hm (by omega) hη
  rw [sum_boole] at h1
  refine h1.trans (Nat.cast_le.2 (le_of_eq ?_))
  refine card_bij (fun i _ => ((2 * (m * j) + 1 + c + 2 * i : ℕ) : ℤ)) (fun i hi => ?_)
    (fun i _ i' _ h => by simp only [Nat.cast_inj] at h; omega) (fun x hx => ?_)
  · have hi' := mem_filter.1 hi
    exact mem_inter.2 ⟨mem_image.2 ⟨_, hi'.2, rfl⟩, mem_block.2 ⟨i, mem_range.1 hi'.1, rfl⟩⟩
  · obtain ⟨i, hi, rfl⟩ := mem_block.1 (mem_inter.1 hx).2
    obtain ⟨y, hy, hyx⟩ := mem_image.1 (mem_inter.1 hx).1
    have : y = 2 * (m * j) + 1 + c + 2 * i := by exact_mod_cast hyx
    exact ⟨i, mem_filter.2 ⟨mem_range.2 hi, this ▸ hy⟩, rfl⟩

theorem two_div_three_add_goldenRatio_lt : 2 / (3 + Real.goldenRatio) < 23 / 50 := by
  have h5 : (17 / 10 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have : (27 / 20 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- **Prop 3.3′ (popular sums).** Let `2 / (3 + θ) < α ≤ 1`. There are `η₀, η_p, ε' > 0` and
`N₀` such that for `N ≥ N₀` and `A₁, A₂ ⊆ [1, N]` of density at least `α` on every progression in
`[1, N]` with at least `η₀ N` terms, at least `(2 - 2α + ε') N` elements `x ∈ [1, 2N]` have at
least `η_p N` representations `x = a₁ + a₂`. -/
theorem card_popularSums_ge_of_lt {α : ℝ} (hα : 2 / (3 + Real.goldenRatio) < α) (hα1 : α ≤ 1) :
    ∃ η₀ ηp ε' : ℝ, 0 < η₀ ∧ 0 < ηp ∧ 0 < ε' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A₁ A₂ : Finset ℕ, A₁ ⊆ Icc 1 N → A₂ ⊆ Icc 1 N →
      APAvgLower (fun j => if j ∈ A₁ then 1 else 0) N η₀ α →
      APAvgLower (fun j => if j ∈ A₂ then 1 else 0) N η₀ α →
      (2 - 2 * α + ε') * N ≤ (((Icc 1 (2 * N)).filter fun x =>
        ηp * N ≤ (((A₁ ×ˢ A₂).filter fun p => p.1 + p.2 = x).card : ℝ)).card : ℝ) := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have h3φ : (0 : ℝ) < 3 + Real.goldenRatio := by linarith
  have hα' : 2 < (3 + Real.goldenRatio) * α := by
    rwa [div_lt_iff₀ h3φ, mul_comm] at hα
  have hα0 : 2 / 5 < α := lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num)
    h3φ (by linarith)) hα
  set δ := min ((3 + Real.goldenRatio) * α - 2) (α - 1 / 3) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (3 + Real.goldenRatio) * α - 2 := min_le_left _ _
  have hδ2 : δ ≤ α - 1 / 3 := min_le_right _ _
  have hαpos : 0 < α := by linarith
  set k : ℕ := ⌈16 / δ⌉₊ with hkdef
  have hk : 16 ≤ δ * k := by
    have := Nat.le_ceil (16 / δ)
    rw [← hkdef, div_le_iff₀ hδ] at this
    linarith
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hk; linarith
    · exact h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  set M₀ : ℕ := ⌈4 / δ + 100 / (δ * k * α) + 1 / α⌉₊ + 1 with hM₀
  refine ⟨1 / (4 * k), (δ / 100) ^ 2 * α ^ 2 / 16, δ / 8, by positivity, by positivity,
    by positivity, 2 * k * (M₀ + 1), fun N hN A₁ A₂ hA₁ hA₂ h₁ h₂ => ?_⟩
  set m := N / (2 * k) with hmdef
  have hmM : M₀ ≤ m := by
    rw [hmdef, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hmR : (4 / δ + 100 / (δ * k * α) + 1 / α : ℝ) ≤ m := by
    have h1 := Nat.le_ceil (4 / δ + 100 / (δ * k * α) + 1 / α)
    have h2 : ((⌈4 / δ + 100 / (δ * k * α) + 1 / α⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at h2
    linarith
  have hp1 : 0 < 4 / δ := by positivity
  have hp2 : 0 < 100 / (δ * k * α) := by positivity
  have hp3 : 0 < 1 / α := by positivity
  have hm1 : 4 ≤ δ * m := by
    have : 4 / δ ≤ m := by linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hm2 : 100 ≤ δ * k * α * m := by
    have : 100 / (δ * k * α) ≤ m := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hm3 : 1 ≤ α * m := by
    have : 1 / α ≤ m := by linarith
    rwa [div_le_iff₀ hαpos, mul_comm] at this
  have hmpos : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hdm := Nat.div_add_mod N (2 * k)
  have hmod := Nat.mod_lt N (show 0 < 2 * k by omega)
  have e1 : 2 * k * (N / (2 * k)) = 2 * (k * m) := by rw [← hmdef]; ring
  have hN1 : 2 * (k * m) ≤ N := by omega
  have hN2 : N < 2 * (k * (m + 1)) := by
    have : 2 * (k * (m + 1)) = 2 * (k * m) + 2 * k := by ring
    omega
  have hηN : 1 / (4 * k) * (N : ℝ) ≤ m := by
    have h1 : (N : ℝ) < 2 * (k * (m + 1)) := by exact_mod_cast hN2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    nlinarith
  set A := A₁.image (Nat.cast : ℕ → ℤ)
  set B := A₂.image (Nat.cast : ℕ → ℤ)
  have core := card_popularSums_ge_of_blocks hδ hδ1 hδ2 hα1 hk hm1 hm2 hm3 hN1 hN2
    (A := A) (B := B) (fun j hj c hc => le_card_inter_block h₁ hj hc hmpos hN1 hηN)
    (fun j hj c hc => le_card_inter_block h₂ hj hc hmpos hN1 hηN)
  refine core.trans (Nat.cast_le.2 (card_le_card_of_injOn Int.toNat (fun x hx => ?_) ?_))
  · obtain ⟨hxAB, hxpop⟩ := mem_filter.1 hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hxAB
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
    have h1 := mem_Icc.1 (hA₁ ha')
    have h2 := mem_Icc.1 (hA₂ hb')
    have hcast : ((a' : ℤ) + b').toNat = a' + b' := by omega
    simp only [coe_filter, Set.mem_ofPred_eq, hcast]
    refine ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have := repCount_image_natCast A₁ A₂ (a' + b')
    push_cast at this
    rw [this] at hxpop
    exact hxpop
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (mem_filter.1 hx).1
      obtain ⟨a', -, rfl⟩ := mem_image.1 ha
      obtain ⟨b', -, rfl⟩ := mem_image.1 hb
      positivity
    have hy0 : 0 ≤ y := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (mem_filter.1 hy).1
      obtain ⟨a', -, rfl⟩ := mem_image.1 ha
      obtain ⟨b', -, rfl⟩ := mem_image.1 hb
      positivity
    omega

/-- **Prop 3.3′ at `α = 23/50`** (the threshold of the three primes theorem). -/
theorem card_popularSums_ge : ∃ η₀ ηp : ℝ, 0 < η₀ ∧ 0 < ηp ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A₁ A₂ : Finset ℕ, A₁ ⊆ Icc 1 N → A₂ ⊆ Icc 1 N →
    APAvgLower (fun j => if j ∈ A₁ then 1 else 0) N η₀ (23 / 50) →
    APAvgLower (fun j => if j ∈ A₂ then 1 else 0) N η₀ (23 / 50) →
    (2 - 2 * (23 / 50 : ℝ)) * N ≤ (((Icc 1 (2 * N)).filter fun x =>
      ηp * N ≤ (((A₁ ×ˢ A₂).filter fun p => p.1 + p.2 = x).card : ℝ)).card : ℝ) := by
  obtain ⟨η₀, ηp, ε', hη₀, hηp, hε', N₀, h⟩ :=
    card_popularSums_ge_of_lt two_div_three_add_goldenRatio_lt (by norm_num)
  refine ⟨η₀, ηp, hη₀, hηp, N₀, fun N hN A₁ A₂ hA₁ hA₂ h₁ h₂ => ?_⟩
  have := h N hN A₁ A₂ hA₁ hA₂ h₁ h₂
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

/-- On a progression where `f ≤ 1`, the sum of `f` is at most the number of terms with
`f ≥ ε/2` plus `ε/2` times the number of terms. -/
theorem sum_le_sum_indicator_add {f : ℕ → ℝ} {L a d k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ j ∈ Icc 1 L, f j ≤ 1) (hP : ∀ i < k, a + d * i ∈ Icc 1 L) :
    ∑ i ∈ range k, f (a + d * i) ≤
      ∑ i ∈ range k, (if a + d * i ∈ (Icc 1 L).filter (fun j => ε / 2 ≤ f j) then 1 else 0) +
        ε / 2 * k := by
  have : ∀ i ∈ range k, f (a + d * i) ≤
      (if a + d * i ∈ (Icc 1 L).filter (fun j => ε / 2 ≤ f j) then 1 else 0) + ε / 2 := by
    intro i hi
    have hPi := hP i (mem_range.1 hi)
    by_cases h : ε / 2 ≤ f (a + d * i)
    · have hm : a + d * i ∈ (Icc 1 L).filter (fun j => ε / 2 ≤ f j) := mem_filter.2 ⟨hPi, h⟩
      simp only [hm, ↓reduceIte]; linarith [hf _ hPi]
    · have hm : a + d * i ∉ (Icc 1 L).filter (fun j => ε / 2 ≤ f j) :=
        fun hm => h (mem_filter.1 hm).2
      simp only [hm, ↓reduceIte]; linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- The essential support `{j ∈ [1, N'] | f j ≥ ε/2}` of a function with averages at least
`α + ε` on progressions has density at least `α` on progressions. -/
theorem apAvgLower_indicator {f : ℕ → ℝ} {M N' : ℕ} {η₀ η₁ α ε : ℝ} (hε : 0 ≤ ε)
    (hN' : N' ≤ M) (hf : ∀ j ∈ Icc 1 M, f j ≤ 1) (hη : η₀ * M ≤ η₁ * N')
    (h : APAvgLower f M η₀ (α + ε)) :
    APAvgLower (fun j => if j ∈ (Icc 1 N').filter (fun j => ε / 2 ≤ f j) then 1 else 0) N' η₁
      α := by
  intro a d k ha hd hk hak hηk
  have h1 := h a d k ha hd hk (hak.trans hN') (hη.trans hηk)
  have hP : ∀ i < k, a + d * i ∈ Icc 1 N' := fun i hi => mem_Icc.2 ⟨by omega, by
    have : d * i ≤ d * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have h2 := sum_le_sum_indicator_add hε (fun j hj => hf j (by
    rw [mem_Icc] at hj ⊢; omega)) hP
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : ε / 2 * k ≤ ε * k := by nlinarith
  linarith

/-- **Prop 3.2′ (the bounded case).** Let `2 / (3 + θ) < α ≤ 1` and `ε > 0`. There are
`η₀, c > 0` and `M₀` such that for `M ≥ M₀` and `f₁, f₂, f₃ : [1, M] → [0, 1]` with sum at least
`(α + ε) k` on every progression in `[1, M]` with `k ≥ η₀ M` terms,
`Σ_{j₁ + j₂ + j₃ = J} f₁(j₁) f₂(j₂) f₃(j₃) ≥ c M²` for every `J` with `M ≤ 2J` and `J ≤ M`. -/
theorem conv3_ge_dense_of_lt {α : ℝ} (hα : 2 / (3 + Real.goldenRatio) < α) (hα1 : α ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ η₀ c : ℝ, 0 < η₀ ∧ 0 < c ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → ∀ f₁ f₂ f₃ : ℕ → ℝ,
      (∀ j ∈ Icc 1 M, 0 ≤ f₁ j ∧ f₁ j ≤ 1) → (∀ j ∈ Icc 1 M, 0 ≤ f₂ j ∧ f₂ j ≤ 1) →
      (∀ j ∈ Icc 1 M, 0 ≤ f₃ j ∧ f₃ j ≤ 1) →
      APAvgLower f₁ M η₀ (α + ε) → APAvgLower f₂ M η₀ (α + ε) →
      APAvgLower f₃ M η₀ (α + ε) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 f₁ f₂ f₃ M J := by
  classical
  obtain ⟨η₁, ηp, ε', hη₁, hηp, hε', N₀, hpop⟩ := card_popularSums_ge_of_lt hα hα1
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hα0 : 0 < α := lt_trans (by positivity) hα
  refine ⟨min (η₁ / 5) (1 / 4), ε ^ 4 * ηp / 320, by positivity, by positivity,
    4 * N₀ + 10 + ⌈8 / ε⌉₊, fun M hM f₁ f₂ f₃ hf₁ hf₂ hf₃ h₁ h₂ h₃ J hJ1 hJ2 => ?_⟩
  set η₀ := min (η₁ / 5) (1 / 4) with hη₀
  have hMε : 8 / ε + 10 ≤ M := by
    have h1 := Nat.le_ceil (8 / ε)
    have h2 : ((⌈8 / ε⌉₊ + 10 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈8 / ε⌉₊ + 10 ≤ M)
    push_cast at h2
    linarith
  set N' := J / 2 with hN'def
  have hdm := Nat.div_add_mod J 2
  have hmod := Nat.mod_lt J (show 0 < 2 by norm_num)
  have hN'J : 2 * N' ≤ J := by omega
  have hN'0 : N₀ ≤ N' := by omega
  have hN'M : N' ≤ M := by omega
  have hN'5 : 2 * M ≤ 10 * N' := by omega
  have hN'5R : (M : ℝ) / 5 ≤ N' := by
    have : ((2 * M : ℕ) : ℝ) ≤ ((10 * N' : ℕ) : ℝ) := by exact_mod_cast hN'5
    push_cast at this; linarith
  have hηM : η₀ * M ≤ η₁ * N' := by
    have h1 : η₀ * M ≤ η₁ / 5 * M := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h2 : η₁ / 5 * M ≤ η₁ * N' := by
      have := mul_le_mul_of_nonneg_left hN'5R hη₁.le; linarith
    linarith
  -- The essential supports.
  set A₁ := (Icc 1 N').filter fun j => ε / 2 ≤ f₁ j
  set A₂ := (Icc 1 N').filter fun j => ε / 2 ≤ f₂ j
  set A₃ := (Icc 1 (J - 1)).filter fun j => ε / 2 ≤ f₃ j
  have hd₁ := apAvgLower_indicator hε.le hN'M (fun j hj => (hf₁ j hj).2) hηM h₁
  have hd₂ := apAvgLower_indicator hε.le hN'M (fun j hj => (hf₂ j hj).2) hηM h₂
  have hS := hpop N' hN'0 A₁ A₂ (filter_subset _ _) (filter_subset _ _) hd₁ hd₂
  set S := (Icc 1 (2 * N')).filter fun x =>
    ηp * N' ≤ (((A₁ ×ˢ A₂).filter fun p => p.1 + p.2 = x).card : ℝ) with hSdef
  -- The size of `A₃`.
  have hJ5 : 5 ≤ J := by omega
  have hA₃ : (α + ε / 2) * (J - 1 : ℕ) ≤ #A₃ := by
    have hP : ∀ i < J - 1, 1 + 1 * i ∈ Icc 1 (J - 1) := fun i hi => mem_Icc.2 ⟨by omega, by omega⟩
    have hlen : η₀ * M ≤ (J - 1 : ℕ) := by
      have h1 : η₀ * M ≤ 1 / 4 * M := mul_le_mul_of_nonneg_right (min_le_right _ _)
        (by positivity)
      have : ((M : ℕ) : ℝ) ≤ ((4 * (J - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith
    have h1 := h₃ 1 1 (J - 1) le_rfl le_rfl (by omega) (by omega) hlen
    have h2 := sum_le_sum_indicator_add (L := J - 1) hε.le
      (fun j hj => (hf₃ j (by rw [mem_Icc] at hj ⊢; omega)).2) hP
    rw [sum_boole] at h2
    have h3 : #((range (J - 1)).filter fun i => 1 + 1 * i ∈ A₃) = #A₃ := by
      refine card_bij (fun i _ => 1 + 1 * i) (fun i hi => (mem_filter.1 hi).2)
        (fun i _ i' _ h => by omega) (fun x hx => ?_)
      have := mem_Icc.1 (mem_filter.1 hx).1
      exact ⟨x - 1, mem_filter.2 ⟨mem_range.2 (by omega), by
        rw [show 1 + 1 * (x - 1) = x by omega]; exact hx⟩, by omega⟩
    rw [h3] at h2
    linarith
  -- Many `a ∈ A₃` with `J - a` popular.
  set T := A₃.filter fun a => J - a ∈ S
  have hT : (ε / 2) * (J - 1 : ℕ) - 1 ≤ (#T : ℝ) := by
    set S' := S.filter (· < J)
    have hS'1 : #S ≤ #S' + 1 := by
      have h1 : #S' + #(S.filter fun x => ¬ x < J) = #S := card_filter_add_card_filter_not _
      have h2 : #(S.filter fun x => ¬ x < J) ≤ 1 := by
        refine card_le_one.2 fun x hx y hy => ?_
        have hx' := mem_Icc.1 (mem_filter.1 (mem_filter.1 hx).1).1
        have hy' := mem_Icc.1 (mem_filter.1 (mem_filter.1 hy).1).1
        have := (mem_filter.1 hx).2
        have := (mem_filter.1 hy).2
        omega
      omega
    set R := S'.image (J - ·)
    have hR : #R = #S' := by
      refine card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' := (mem_filter.1 (mem_coe.1 hx)).2
      have hy' := (mem_filter.1 (mem_coe.1 hy)).2
      omega
    have hunion : A₃ ∪ R ⊆ Icc 1 (J - 1) := by
      refine union_subset (filter_subset _ _) fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have hx1 := mem_Icc.1 (mem_filter.1 (mem_filter.1 hx).1).1
      have hx2 := (mem_filter.1 hx).2
      rw [mem_Icc]; omega
    have hinter : A₃ ∩ R ⊆ T := by
      intro a ha
      obtain ⟨x, hx, hxa⟩ := mem_image.1 (mem_inter.1 ha).2
      have hx2 := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨(mem_inter.1 ha).1, ?_⟩
      rw [← hxa, show J - (J - x) = x by omega]
      exact (mem_filter.1 hx).1
    have h1 := card_union_add_card_inter A₃ R
    have h2 := card_le_card hunion
    have h3 := card_le_card hinter
    rw [Nat.card_Icc, hR] at *
    have h4 : (#A₃ : ℝ) + #S' ≤ (J - 1 : ℕ) + #T := by exact_mod_cast (by omega)
    have h5 : (#S : ℝ) ≤ #S' + 1 := by exact_mod_cast hS'1
    have h6 : ((J - 1 : ℕ) : ℝ) ≤ 2 * N' := by exact_mod_cast (by omega)
    have h7 : (2 - 2 * α + ε') * ((J - 1 : ℕ) : ℝ) ≤ (2 - 2 * α + ε') * (2 * N') :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    have h8 : 0 ≤ ε' * ((J - 1 : ℕ) : ℝ) := by positivity
    linarith
  -- The triples.
  set D := ((A₁ ×ˢ A₂) ×ˢ T).filter fun q => q.1.1 + q.1.2 + q.2 = J
  have hD : (#T : ℝ) * (ηp * N') ≤ #D := by
    have h1 : #D = ∑ a ∈ T, #((A₁ ×ˢ A₂).filter fun p => p.1 + p.2 + a = J) := by
      rw [card_filter, sum_product_right]
      exact sum_congr rfl fun a _ => (card_filter _ _).symm
    rw [h1]
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    have ha' := mem_filter.1 ha
    have haJ : a ≤ J - 1 := (mem_Icc.1 (mem_filter.1 ha'.1).1).2
    have := (mem_filter.1 ha'.2).2
    refine this.trans (le_of_eq ?_)
    congr 2
    ext p
    simp only [mem_filter]
    constructor <;> rintro ⟨hp, h⟩ <;> exact ⟨hp, by omega⟩
  -- The weighted count.
  have hconv : (ε / 2) ^ 3 * #D ≤ conv3 f₁ f₂ f₃ M J := by
    set I := Icc 1 M
    set g : (ℕ × ℕ) × ℕ → ℝ := fun q =>
      if q.1.1 + q.1.2 + q.2 = J then f₁ q.1.1 * f₂ q.1.2 * f₃ q.2 else 0
    have hconv' : conv3 f₁ f₂ f₃ M J = ∑ q ∈ (I ×ˢ I) ×ˢ I, g q := by
      rw [sum_product, sum_product]; rfl
    have hDsub : D ⊆ (I ×ˢ I) ×ˢ I := by
      intro q hq
      have hq' := mem_filter.1 hq
      have hqq := mem_product.1 hq'.1
      have hqa := mem_product.1 hqq.1
      have e1 := mem_Icc.1 (mem_filter.1 hqa.1).1
      have e2 := mem_Icc.1 (mem_filter.1 hqa.2).1
      have e3 := mem_Icc.1 (mem_filter.1 (mem_filter.1 hqq.2).1).1
      exact mem_product.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
        mem_Icc.2 ⟨by omega, by omega⟩⟩, mem_Icc.2 ⟨by omega, by omega⟩⟩
    have hg0 : ∀ q ∈ (I ×ˢ I) ×ˢ I, 0 ≤ g q := by
      intro q hq
      have hqq := mem_product.1 hq
      have hqa := mem_product.1 hqq.1
      simp only [g]
      split_ifs
      · exact mul_nonneg (mul_nonneg (hf₁ _ hqa.1).1 (hf₂ _ hqa.2).1) (hf₃ _ hqq.2).1
      · exact le_rfl
    have hgD : ∀ q ∈ D, (ε / 2) ^ 3 ≤ g q := by
      intro q hq
      have hq' := mem_filter.1 hq
      have hqq := mem_product.1 hq'.1
      have hqa := mem_product.1 hqq.1
      have e1 := (mem_filter.1 hqa.1).2
      have e2 := (mem_filter.1 hqa.2).2
      have e3 := (mem_filter.1 (mem_filter.1 hqq.2).1).2
      simp only [g, hq'.2, ↓reduceIte]
      have hε2 : 0 ≤ ε / 2 := by positivity
      calc (ε / 2) ^ 3 = ε / 2 * (ε / 2) * (ε / 2) := by ring
        _ ≤ f₁ q.1.1 * f₂ q.1.2 * f₃ q.2 := by
          apply mul_le_mul (mul_le_mul e1 e2 hε2 (hε2.trans e1)) e3 hε2
          exact mul_nonneg (hε2.trans e1) (hε2.trans e2)
    rw [hconv']
    calc (ε / 2) ^ 3 * #D = ∑ _q ∈ D, (ε / 2) ^ 3 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ D, g q := sum_le_sum hgD
      _ ≤ ∑ q ∈ (I ×ˢ I) ×ˢ I, g q := sum_le_sum_of_subset_of_nonneg hDsub
          fun q hq _ => hg0 q hq
  -- Final estimate.
  have hTM : ε * M / 8 ≤ (#T : ℝ) := by
    have h1 : ((J - 1 : ℕ) : ℝ) = J - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : (M : ℝ) ≤ 2 * J := by exact_mod_cast hJ1
    have h3 : ε * (8 / ε + 10) = 8 + 10 * ε := by field_simp
    have h4 : ε * (8 / ε + 10) ≤ ε * M := mul_le_mul_of_nonneg_left hMε hε.le
    have h5 : ε * M ≤ ε * (2 * J) := mul_le_mul_of_nonneg_left h2 hε.le
    rw [h1] at hT
    linarith
  have hN'R : (M : ℝ) / 5 ≤ N' := hN'5R
  have hfin : ε ^ 4 * ηp / 320 * (M : ℝ) ^ 2 ≤ (ε / 2) ^ 3 * (#T * (ηp * N')) := by
    have e1 : ε * M / 8 * (ηp * (M / 5)) ≤ #T * (ηp * N') :=
      mul_le_mul hTM (mul_le_mul_of_nonneg_left hN'R hηp.le) (by positivity) (by positivity)
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (ε / 2) ^ 3)
    calc ε ^ 4 * ηp / 320 * (M : ℝ) ^ 2 = (ε / 2) ^ 3 * (ε * M / 8 * (ηp * (M / 5))) := by ring
      _ ≤ _ := e2
  have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ (ε / 2) ^ 3)
  linarith

/-- **Prop 3.2′ at `α = 23/50`** (the threshold of the three primes theorem). -/
theorem conv3_ge_dense {ε : ℝ} (hε : 0 < ε) : ∃ η₀ c : ℝ, 0 < η₀ ∧ 0 < c ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → ∀ f₁ f₂ f₃ : ℕ → ℝ,
      (∀ j ∈ Icc 1 M, 0 ≤ f₁ j ∧ f₁ j ≤ 1) → (∀ j ∈ Icc 1 M, 0 ≤ f₂ j ∧ f₂ j ≤ 1) →
      (∀ j ∈ Icc 1 M, 0 ≤ f₃ j ∧ f₃ j ≤ 1) →
      APAvgLower f₁ M η₀ (23 / 50 + ε) → APAvgLower f₂ M η₀ (23 / 50 + ε) →
      APAvgLower f₃ M η₀ (23 / 50 + ε) →
      ∀ J : ℕ, M ≤ 2 * J → J ≤ M → c * (M : ℝ) ^ 2 ≤ conv3 f₁ f₂ f₃ M J :=
  conv3_ge_dense_of_lt two_div_three_add_goldenRatio_lt (by norm_num) hε

end TopComb.NumberTheory.ThreePrimeWindows

end
