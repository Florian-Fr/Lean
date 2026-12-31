module

public import TopComb.Evasive.FourFifths.ThreeVerified
public import TopComb.NumberTheory.ThreePrimeWindows.ThreePrimes

/-!
# The four-fifths proportion without a prime hypothesis

The three-primes theorem with two primes in a window of proportional length below `n/5`
(`TopComb.NumberTheory.ThreePrimeWindows.three_primes_two_in_window`) gives the prime window
`PrimeWindow (fun n => ⌈δ n⌉₊)` for every `δ > 0`. With the finite prime bound this gives the
lower bound `(4/5 − δ) · C(n, 2)` on the depth of every decision tree for a nonconstant
monotone graph property on `n` vertices, for all large `n`, with no hypothesis left.
-/

@[expose] public section

noncomputable section
open Set TopComb TopComb.Evasive.FiveBlocks
namespace TopComb.Evasive.FourFifths.Three

/-- Linear prime windows: for every `δ > 0` the prime-window property holds with
`H n = ⌈δ n⌉₊`. -/
theorem linearPrimeWindow {δ : ℝ} (hδ : 0 < δ) : PrimeWindow (fun n => ⌈δ * n⌉₊) := by
  obtain ⟨N₀, hN₀⟩ :=
    TopComb.NumberTheory.ThreePrimeWindows.three_primes_two_in_window (half_pos hδ)
  filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 1] with n hn h1
  have hNle : n + (if Even n then 1 else 0) ≤ n + 1 := by split_ifs <;> omega
  have hNodd : Odd (n + (if Even n then 1 else 0)) := by
    rcases Nat.even_or_odd n with h | h
    · rw [ite_eq_left h]; exact h.add_one
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]; simpa using h
  obtain ⟨a, s, c, ha, hs, hc, hsum, hal, hsl, ha5, hs5⟩ :=
    hN₀ _ (hn.trans (Nat.le_add_right _ _)) hNodd
  have hNr : ((n + (if Even n then 1 else 0) : ℕ) : ℝ) ≤ 2 * n := by
    have : ((n + (if Even n then 1 else 0) : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast hNle
    have : (1 : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  have hnN : (n : ℝ) ≤ ((n + (if Even n then 1 else 0) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  have hceil : δ * n ≤ (⌈δ * n⌉₊ : ℝ) := Nat.le_ceil _
  have hprod := mul_le_mul_of_nonneg_left hNr hδ.le
  have key : ∀ x : ℕ, (1 / 5 - δ / 2) * ((n + (if Even n then 1 else 0) : ℕ) : ℝ) ≤ x →
      n ≤ 5 * x + 5 * ⌈δ * n⌉₊ := by
    intro x hx
    have : (n : ℝ) ≤ 5 * (x : ℝ) + 5 * (⌈δ * n⌉₊ : ℝ) := by nlinarith
    exact_mod_cast this
  exact ⟨a, s, c, ha, hs, hc, hsum, by omega, by omega, key a hal, key s hsl⟩

/-- The uniform lower bound `(4/5 − δ) · C(n, 2)` for graph properties given as
`GraphProperty`, with no hypothesis. -/
theorem four_fifths_fraction :
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in Filter.atTop, ∀ (V : Type) [Fintype V] (f : GraphProperty V) (k : ℕ),
        Fintype.card V = n → DecidesWithin f k →
        ((4 / 5 : ℝ) - δ) * (n.choose 2 : ℝ) ≤ k := by
  intro δ hδ
  set ε : ℝ := min (δ / 20) (1 / 60) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεδ : ε ≤ δ / 20 := min_le_left _ _
  have hε60 : ε ≤ 1 / 60 := min_le_right _ _
  have small : ∀ᶠ n in Filter.atTop, 30 * (fun n : ℕ => ⌈ε * n⌉₊) n ≤ n := by
    filter_upwards [Filter.eventually_ge_atTop 60] with n hn
    have hn' : (60 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : (⌈ε * n⌉₊ : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have hεn := mul_le_mul_of_nonneg_right hε60 (by positivity : (0 : ℝ) ≤ n)
    have : (30 : ℝ) * (⌈ε * n⌉₊ : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hbig : ∀ᶠ n : ℕ in Filter.atTop, (6 + δ) / (3 * δ / 10) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [primeWindow_error prime_finite_bound (linearPrimeWindow hε0) small, hbig,
    Filter.eventually_ge_atTop 1] with n hn hbig h1
  intro V _ f k hcard hf
  have hk := hn V f k hcard hf
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hc : (⌈ε * n⌉₊ : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbig' : 6 + δ ≤ 3 * δ / 10 * n := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hbig
  have hch : (n.choose 2 : ℝ) = n * (n - 1) / 2 := by
    rw [choose_two_real]
  rw [hch]
  have h4 : 4 * (n : ℝ) * (⌈ε * n⌉₊ : ℝ) ≤ 4 * n * (ε * n + 1) :=
    mul_le_mul_of_nonneg_left hc.le (by positivity)
  have h5 : ε * (n : ℝ) * n ≤ δ / 20 * n * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεδ (by positivity)) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hbig' (by positivity : (0 : ℝ) ≤ n)
  nlinarith

/-- **Headline.** Every decision tree computing a nonconstant monotone (or antitone)
graph property on `n` vertices queries at least `(4/5 − δ) · C(n, 2)` pairs, for every
`δ > 0` and all large `n`. No hypothesis remains. -/
theorem four_fifths_fraction_monotone :
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in Filter.atTop, ∀ (V : Type) [Fintype V] (g : Set (PotentialEdge V) → Bool),
        (Monotone g ∨ Antitone g) →
        (∀ (e : Equiv.Perm V) (S : Set (PotentialEdge V)),
          g ((potentialEdgeEquiv e) '' S) = g S) →
        (∃ S R, g S ≠ g R) →
        ∀ (T : DecisionTree (PotentialEdge V) Bool) (k : ℕ), T.depth ≤ k →
          (∀ S, T.run S = g S) → Fintype.card V = n →
            ((4 / 5 : ℝ) - δ) * (n.choose 2 : ℝ) ≤ k := by
  intro δ hδ
  filter_upwards [four_fifths_fraction δ hδ] with n hn
  intro V _ g hm hi hnon T k hk hT hc
  obtain ⟨f, hf⟩ := reduce_monotone g hm hi hnon T hk hT
  exact hn V f k hc hf

end TopComb.Evasive.FourFifths.Three

/-- info: 'TopComb.Evasive.FourFifths.Three.linearPrimeWindow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.linearPrimeWindow
/-- info: 'TopComb.Evasive.FourFifths.Three.four_fifths_fraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.four_fifths_fraction
/-- info: 'TopComb.Evasive.FourFifths.Three.four_fifths_fraction_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.four_fifths_fraction_monotone
