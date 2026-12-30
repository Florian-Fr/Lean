module

public import TopComb.ShatterHelly.Main
public import TopComb.ShatterHelly.ExMeasure

/-!
# Probability measures from the `(p, d + 1)`-property

Let `p ≥ d + 1 ≥ 2`, `B ≥ 1` and `p' = d (p - 1) + 1`. Let `A` be a finite family of nonempty
subsets of `ℝ^d` with `b_q(S) ≤ B` over a field `F` for all `S ≠ ∅` and `|S| + q ≤ d`, such that
among any `p` members some `d + 1` intersect. Then there is a probability measure on `ℝ^d` with
finite support for which every member of `A` has measure at least
`1 / (B (3 e)^(d+1) C(p', d + 1))`.

The fractional Helly theorem `TopComb.ShatterHelly.fractional_helly` gives the fractional Helly
property with constant `1 / (B (3 e)^(d+1))` for the families of subsets of `ℝ^d` with these bounds
on the Betti numbers, and this class of families is closed under copies of members.

## Main results

* `TopComb.ShatterHelly.hasFractionalHellyConst_euclidean`: the fractional Helly property.
* `TopComb.ShatterHelly.exists_weights_euclidean`, `TopComb.ShatterHelly.exists_measure_euclidean`:
  the weights and the measure.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory TopComb.Piercing Module

namespace TopComb.ShatterHelly

/-- The families with low-order Betti numbers at most `B` are closed under copies of members. -/
theorem copyStable_lowBettiLE (F : Type) [Field F] {X : Type} [TopologicalSpace X] (d B : ℕ) :
    CopyStable (fun _ (A : Fin _ → Set X) => LowBettiLE F A d B) :=
  fun _ _ _ φ hA => hA.comp φ

/-- **The fractional Helly property in `ℝ^d` with constant `1 / (B (3 e)^(d+1))`**, from the
fractional Helly theorem `TopComb.ShatterHelly.fractional_helly`. -/
theorem hasFractionalHellyConst_euclidean (F : Type) [Field F] {d B : ℕ} (hd : 1 ≤ d)
    (hB : 1 ≤ B) :
    HasFractionalHellyConst (X := EuclideanSpace ℝ (Fin d)) (fun _ A => LowBettiLE F A d B) d 0
      (1 / (B * (3 * Real.exp 1) ^ (d + 1))) := by
  intro n A hA hn _ α hα0 _ hcount
  have hX : IsThin F d (EuclideanSpace ℝ (Fin d)) :=
    isThin_normedSpace F _ (finrank_euclideanSpace_fin) hd
  obtain ⟨S, -, hS, hcard⟩ := fractional_helly F hd hX A hn hA.1 (B := (B : ℝ))
    (by exact_mod_cast hB) (fun S hS q hq => by exact_mod_cast hA.2 S hS q hq) hα0 hcount
  refine ⟨S, hS, le_of_eq_of_le ?_ hcard⟩
  ring

/-- **Weights on points.** Let `d ≥ 1`, `B ≥ 1`, `p ≥ d + 1` and `p' = d (p - 1) + 1`, and let
`A` be a finite family of nonempty subsets of `ℝ^d` with `b_q(S) ≤ B` for all `S ≠ ∅` and
`|S| + q ≤ d`, such that among any `p` members some `d + 1` have a common point. Then there are
nonnegative weights on finitely many points, of total weight `1`, for which every member contains
points of total weight at least `1 / (B (3 e)^(d+1) C(p', d + 1))`. -/
theorem exists_weights_euclidean (F : Type) [Field F] {d B p n : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hp : d + 1 ≤ p) {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hA : LowBettiLE F A d B)
    (hne : ∀ i, (A i).Nonempty) (hpq : HasPQProperty p (d + 1) A) :
    ∃ w : EuclideanSpace ℝ (Fin d) →₀ ℝ, 0 ≤ w ∧ mass w Set.univ = 1 ∧
      ∀ i, 1 / (B * (3 * Real.exp 1) ^ (d + 1) * (d * (p - 1) + 1).choose (d + 1)) ≤
        mass w (A i) := by
  obtain ⟨w, hw, h1, h⟩ := exists_weights_of_hasFractionalHellyConst (copyStable_lowBettiLE F d B)
    (by positivity) (hasFractionalHellyConst_euclidean F hd hB) hA hne hp hpq
  exact ⟨w, hw, h1, fun i => (le_of_eq (by rw [div_div])).trans (h i)⟩

/-- **Corollary (a probability measure with finite support).** Let `d ≥ 1`, `B ≥ 1`, `p ≥ d + 1`
and `p' = d (p - 1) + 1`. Let `A` be a finite family of nonempty subsets of `ℝ^d` with
`b_q(S) ≤ B` for all `S ≠ ∅` and `|S| + q ≤ d`, such that among any `p` members some `d + 1` have a
common point. Then there is a probability measure on `ℝ^d`, supported on a finite set, for which
every member of `A` has measure at least `1 / (B (3 e)^(d+1) C(p', d + 1))`. -/
theorem exists_measure_euclidean (F : Type) [Field F] {d B p n : ℕ} (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hp : d + 1 ≤ p) {A : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hA : LowBettiLE F A d B)
    (hne : ∀ i, (A i).Nonempty) (hpq : HasPQProperty p (d + 1) A) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧ μ sᶜ = 0 ∧
      ∀ i, ENNReal.ofReal (1 / (B * (3 * Real.exp 1) ^ (d + 1) *
        (d * (p - 1) + 1).choose (d + 1))) ≤ μ (A i) := by
  obtain ⟨s, μ, hμ, hs, h⟩ := exists_measure_of_hasFractionalHellyConst
    (copyStable_lowBettiLE F d B) (by positivity) (hasFractionalHellyConst_euclidean F hd hB) hA
    hne hp hpq
  exact ⟨s, μ, hμ, hs, fun i => (le_of_eq (by rw [div_div])).trans (h i)⟩

end TopComb.ShatterHelly
