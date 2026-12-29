module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecificLimits.Basic
import TopComb.Arrangement.HyperplaneSeparationCount
import TopComb.Combinatorics.BinaryCodesLinearProgramming

/-!
# The bound of McEliece, Rodemich, Rumsey and Welch for binary codes

For `0 < δ < 1 / 2` a binary code of length `n` in which different words have Hamming distance at
least `δ n` has at most `2 ^ {(h(1/2 - √(δ (1 - δ))) + o(1)) n}` words, where
`h(x) = - x log₂ x - (1 - x) log₂ (1 - x)` is the binary entropy function.

* `TopComb.exists_forall_card_code_le_two_pow`: the bound for families of subsets of a finite set,
  with the distance `|A ∆ B|`, in the form with `ε` and `N`;
* `TopComb.exists_forall_card_hammingCode_le_two_pow`: the bound for sets of binary words with the
  Hamming distance;
* `TopComb.exists_ne_card_symmDiff_lt`: a family of at least `2 ^ {θ n}` sets whose differences lie
  in a set with `n` elements has two members with `|A ∆ B| < δ n`, if
  `θ > h(1/2 - √(δ (1 - δ)))` and `n` is large.

In terms of the entropy function `Real.binEntropy` with natural logarithms,
`h(x) = Real.binEntropy x / Real.log 2`. The bound follows from
`TopComb.card_code_mul_le_sum_choose` with `a = ⌊α n⌋` and `b = ⌊ρ n⌋`, where `α < ρ` are slightly
larger than `1/2 - √(δ (1 - δ))`.

## References

* R. J. McEliece, E. R. Rodemich, H. Rumsey, L. R. Welch, *New upper bounds on the rate of a code
  via the Delsarte–MacWilliams inequalities*, IEEE Trans. Inform. Theory 23 (1977), 157–166.
* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Filter Finset Real Topology
open scoped symmDiff

namespace TopComb

/-- The eigenvalue bound for the layers between `α n` and `ρ n`, divided by `n`, tends to
`2 √(α (1 - ρ))`. -/
private theorem tendsto_layer_bound {α ρ : ℝ} (hα : 0 ≤ α) (hαρ : α < ρ) :
    Tendsto (fun n : ℕ => 2 * √((⌊α * n⌋₊ : ℝ) * (n - ⌊ρ * n⌋₊)) *
      (1 - 1 / ((⌊ρ * n⌋₊ : ℝ) - ⌊α * n⌋₊ - 1)) / n) atTop (𝓝 (2 * √(α * (1 - ρ)))) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (⌊α * n⌋₊ : ℝ) / n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα).comp hn
  have h2 : Tendsto (fun n : ℕ => (⌊ρ * n⌋₊ : ℝ) / n) atTop (𝓝 ρ) :=
    (tendsto_nat_floor_mul_div_atTop (hα.trans hαρ.le)).comp hn
  have h3 : Tendsto (fun n : ℕ => √((⌊α * n⌋₊ : ℝ) / n * (1 - (⌊ρ * n⌋₊ : ℝ) / n))) atTop
      (𝓝 √(α * (1 - ρ))) := (h1.mul (h2.const_sub 1)).sqrt
  have h4 : Tendsto (fun n : ℕ => (⌊ρ * n⌋₊ : ℝ) - ⌊α * n⌋₊ - 1) atTop atTop := by
    have h5 : Tendsto (fun n : ℕ => (n : ℝ) * ((⌊ρ * n⌋₊ : ℝ) / n - (⌊α * n⌋₊ : ℝ) / n)) atTop
        atTop := hn.atTop_mul_pos (sub_pos.2 hαρ) (h2.sub h1)
    refine (tendsto_atTop_add_const_right _ (-1) h5).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    field_simp
    ring
  have h5 : Tendsto (fun n : ℕ => 1 - 1 / ((⌊ρ * n⌋₊ : ℝ) - ⌊α * n⌋₊ - 1)) atTop (𝓝 (1 - 0)) :=
    (h4.const_div_atTop 1).const_sub 1
  have h6 := (h3.const_mul 2).mul h5
  rw [sub_zero, mul_one] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h7 : (⌊α * n⌋₊ : ℝ) / n * (1 - (⌊ρ * n⌋₊ : ℝ) / n) =
      (⌊α * n⌋₊ : ℝ) * (n - ⌊ρ * n⌋₊) / n ^ 2 := by field_simp
  rw [h7, sqrt_div' _ (by positivity), sqrt_sq hn1.le]
  ring

/-- **The linear programming bound for binary codes**, in terms of the entropy function with natural
logarithms. -/
private theorem exists_forall_card_code_le_exp {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι], N ≤ Fintype.card ι →
      ∀ 𝓒 : Finset (Finset ι),
        (∀ A ∈ 𝓒, ∀ B ∈ 𝓒, A ≠ B → δ * Fintype.card ι ≤ #(A ∆ B)) →
        (#𝓒 : ℝ) ≤ exp ((binEntropy (1 / 2 - √(δ * (1 - δ))) + ε) * Fintype.card ι) := by
  set ρ₀ := 1 / 2 - √(δ * (1 - δ)) with hρ₀
  have hs : √(δ * (1 - δ)) ^ 2 = δ * (1 - δ) := sq_sqrt (by nlinarith)
  have hs0 : 0 < √(δ * (1 - δ)) := sqrt_pos.2 (by nlinarith)
  have hs1 : √(δ * (1 - δ)) < 1 / 2 := by nlinarith [sq_nonneg (1 - 2 * δ)]
  have h0 : 0 < ρ₀ := by linarith
  have h1 : ρ₀ < 1 / 2 := by linarith
  -- a slightly larger number `ρ`, and `α < ρ`
  obtain ⟨ρ, ⟨hρ, hρ'⟩, hρH⟩ : ∃ ρ, (ρ₀ < ρ ∧ ρ < 1 / 2) ∧
      binEntropy ρ < binEntropy ρ₀ + ε / 2 := by
    have h2 : ∀ᶠ ρ in 𝓝[>] ρ₀, binEntropy ρ < binEntropy ρ₀ + ε / 2 :=
      (binEntropy_continuous.continuousAt.eventually (gt_mem_nhds (by linarith))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨ρ, h3, h4⟩ := ((Filter.Eventually.and (Ioo_mem_nhdsGT h1) h2).exists)
    exact ⟨ρ, h3, h4⟩
  have hc : (1 - 2 * δ) ^ 2 / 4 = ρ₀ * (1 - ρ₀) := by rw [hρ₀]; nlinarith
  have hc' : ρ₀ * (1 - ρ₀) < ρ * (1 - ρ) := by nlinarith
  obtain ⟨α, hα0, hαρ, hα⟩ : ∃ α, 0 ≤ α ∧ α < ρ ∧ (1 - 2 * δ) ^ 2 / 4 < α * (1 - ρ) := by
    have h2 : 0 < 1 - ρ := by linarith
    obtain ⟨α, h3, h4⟩ := exists_between ((div_lt_iff₀ h2).2 (hc ▸ hc'))
    exact ⟨α, le_trans (by positivity) h3.le, h4, (div_lt_iff₀ h2).1 h3⟩
  have hlim : 1 - 2 * δ < 2 * √(α * (1 - ρ)) := by
    have h2 : (1 - 2 * δ) / 2 < √(α * (1 - ρ)) := lt_sqrt_of_sq_lt (by linarith)
    linarith
  -- the conditions on `n`
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨κ, hκ, hκ'⟩ := exists_between hlim
  have e1 := (tendsto_layer_bound hα0 hαρ).eventually (lt_mem_nhds hκ')
  have e2 := (hn.const_mul_atTop (sub_pos.2 hκ)).eventually (eventually_ge_atTop 1)
  have e3 : ∀ᶠ n : ℕ in atTop, ⌊α * n⌋₊ + 2 ≤ ⌊ρ * n⌋₊ := by
    filter_upwards [(hn.const_mul_atTop (sub_pos.2 hαρ)).eventually
      (eventually_ge_atTop 2)] with n h2
    rw [← Nat.floor_add_ofNat (by positivity)]
    exact Nat.floor_le_floor (by linarith)
  have e4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ exp (ε / 2 * n) := by
    have h2 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hn.const_mul_atTop (half_pos hε))).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h2] with n h2
    simp only [Function.comp, pow_one, exp_neg] at h2
    rw [mul_inv_lt_iff₀ (exp_pos _)] at h2
    exact (lt_of_mul_lt_mul_left h2 (half_pos hε).le).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((e1.and e2).and ((e3.and e4).and (eventually_gt_atTop 0)))
  refine ⟨N, fun ι _ _ hι 𝓒 h𝓒 => ?_⟩
  obtain ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hN _ hι
  set n := Fintype.card ι
  set a := ⌊α * n⌋₊
  set b := ⌊ρ * n⌋₊
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h6
  have hbn : (b : ℝ) ≤ ρ * n := Nat.floor_le (by nlinarith)
  have hbn' : b ≤ n := by exact_mod_cast (hbn.trans (by nlinarith) : (b : ℝ) ≤ n)
  rw [lt_div_iff₀ hn0] at h2
  set l := 2 * √((a : ℝ) * (n - b)) * (1 - 1 / ((b : ℝ) - a - 1))
  have h7 : 1 ≤ l - n + 2 * (δ * n) := by nlinarith
  have h8 := card_code_mul_le_sum_choose (d := δ * n) (by positivity) h𝓒 h4 hbn' (by linarith)
  have h9 : ∑ j ∈ range b, (n.choose j : ℝ) ≤ exp (n * binEntropy ρ) := by
    have h10 := sum_choose_le_exp_binEntropy (n := n) (d := b - 1) (p := ρ) (by linarith) hρ'.le
      ((Nat.cast_le.2 (Nat.sub_le b 1)).trans hbn)
    rwa [Nat.sub_add_cancel (by omega)] at h10
  calc (#𝓒 : ℝ) ≤ (l - n + 2 * (δ * n)) * #𝓒 := le_mul_of_one_le_left (Nat.cast_nonneg _) h7
    _ ≤ 2 * (δ * n) * ∑ j ∈ range b, (n.choose j : ℝ) := h8
    _ ≤ n * exp (n * binEntropy ρ) :=
        mul_le_mul (by nlinarith) h9 (sum_nonneg fun _ _ => Nat.cast_nonneg _) hn0.le
    _ ≤ exp (ε / 2 * n) * exp (n * binEntropy ρ) := mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ ≤ _ := by
        rw [← exp_add]
        exact exp_le_exp.2 (by nlinarith)

/-- **The bound of McEliece, Rodemich, Rumsey and Welch for binary codes.** Let `0 < δ < 1 / 2` and
`ε > 0`. If `n` is large, then every family `𝓒` of subsets of a set with `n` elements such that
`|A ∆ B| ≥ δ n` for different members has at most `2 ^ {(h(1/2 - √(δ (1 - δ))) + ε) n}` members,
where `h` is the binary entropy function with logarithms to the base `2`. -/
theorem exists_forall_card_code_le_two_pow {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι], N ≤ Fintype.card ι →
      ∀ 𝓒 : Finset (Finset ι),
        (∀ A ∈ 𝓒, ∀ B ∈ 𝓒, A ≠ B → δ * Fintype.card ι ≤ #(A ∆ B)) →
        (#𝓒 : ℝ) ≤
          2 ^ ((binEntropy (1 / 2 - √(δ * (1 - δ))) / log 2 + ε) * Fintype.card ι) := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨N, hN⟩ := exists_forall_card_code_le_exp hδ hδ' (mul_pos hε h2)
  refine ⟨N, fun ι _ _ hι 𝓒 h𝓒 => (hN ι hι 𝓒 h𝓒).trans (le_of_eq ?_)⟩
  rw [rpow_def_of_pos two_pos]
  congr 1
  field_simp

/-- **The bound of McEliece, Rodemich, Rumsey and Welch for the Hamming distance.** Let
`0 < δ < 1 / 2` and `ε > 0`. If `n` is large, then every set of binary words of length `n` with
pairwise Hamming distances at least `δ n` has at most `2 ^ {(h(1/2 - √(δ (1 - δ))) + ε) n}`
elements, where `h` is the binary entropy function with logarithms to the base `2`. -/
theorem exists_forall_card_hammingCode_le_two_pow {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ 𝓒 : Finset (Fin n → Fin 2),
      (∀ x ∈ 𝓒, ∀ y ∈ 𝓒, x ≠ y → δ * n ≤ hammingDist x y) →
      (#𝓒 : ℝ) ≤ 2 ^ ((binEntropy (1 / 2 - √(δ * (1 - δ))) / log 2 + ε) * n) := by
  obtain ⟨N, hN⟩ := exists_forall_card_code_le_two_pow hδ hδ' hε
  refine ⟨N, fun n hn 𝓒 h𝓒 => ?_⟩
  let s : (Fin n → Fin 2) → Finset (Fin n) := fun x => {i | x i = 1}
  have hs : ∀ x y, #(s x ∆ s y) = hammingDist x y := fun x y => by
    refine congrArg card (ext fun i => ?_)
    simp only [s, mem_symmDiff, mem_filter, mem_univ, true_and]
    omega
  have hinj : Function.Injective s := fun x y hxy => by
    refine hammingDist_eq_zero.1 ?_
    rw [← hs, hxy, symmDiff_self]
    rfl
  have h1 := hN (Fin n) (by simpa using hn) (𝓒.image s) fun A hA B hB hAB => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hA
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hB
    rw [hs, Fintype.card_fin]
    exact h𝓒 x hx y hy fun h => hAB (by rw [h])
  rwa [card_image_of_injective _ hinj, Fintype.card_fin] at h1

/-- **Two close members of a large family.** Let `0 < δ < 1 / 2`, and let `θ` be larger than the
binary entropy `h(1/2 - √(δ (1 - δ)))`, with logarithms to the base `2`. If `n` is large, then every
family `𝓕` of at least `2 ^ {θ n}` sets whose differences lie in a set `V` with `n` elements has two
different members with `|A ∆ B| < δ n`. -/
theorem exists_ne_card_symmDiff_lt {δ θ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hθ : binEntropy (1 / 2 - √(δ * (1 - δ))) < θ * log 2) :
    ∃ N : ℕ, ∀ (α : Type*) [DecidableEq α] (V : Finset α), N ≤ #V → ∀ 𝓕 : Finset (Finset α),
      (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A ∆ B ⊆ V) → (2 : ℝ) ^ (θ * #V) ≤ #𝓕 →
      ∃ A ∈ 𝓕, ∃ B ∈ 𝓕, A ≠ B ∧ (#(A ∆ B) : ℝ) < δ * #V := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  rw [← div_lt_iff₀ h2] at hθ
  obtain ⟨N, hN⟩ := exists_forall_card_code_le_two_pow hδ hδ' (half_pos (sub_pos.2 hθ))
  refine ⟨N + 1, fun α _ V hV 𝓕 h𝓕 hc => ?_⟩
  by_contra! hcon
  let s : Finset α → Finset {x // x ∈ V} := fun A => A.subtype (· ∈ V)
  have hs : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, #(s A ∆ s B) = #(A ∆ B) := fun A hA B hB => by
    have h3 : s A ∆ s B = (A ∆ B).subtype (· ∈ V) := by
      ext x
      simp [s, mem_symmDiff]
    rw [h3, card_subtype, filter_true_of_mem fun x hx => h𝓕 A hA B hB hx]
  have hinj : Set.InjOn s 𝓕 := fun A hA B hB hAB => by
    have h3 := hs A hA B hB
    rw [hAB, symmDiff_self, bot_eq_empty, card_empty] at h3
    exact symmDiff_eq_bot.1 (card_eq_zero.1 h3.symm)
  have h3 := hN {x // x ∈ V} (by rw [Fintype.card_coe]; omega) (𝓕.image s)
    fun A' hA' B' hB' hAB => by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    rw [hs A hA B hB, Fintype.card_coe]
    exact hcon A hA B hB fun h => hAB (by rw [h])
  rw [card_image_of_injOn hinj, Fintype.card_coe] at h3
  have h4 : (0 : ℝ) < #V := by exact_mod_cast (by omega : 0 < #V)
  have h5 := (rpow_le_rpow_left_iff one_lt_two).1 (hc.trans h3)
  have h6 := le_of_mul_le_mul_right h5 h4
  linarith

end TopComb
