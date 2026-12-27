module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.McDiarmid.Basic
public import TopComb.MeasureConcentration.Basic

/-!
# Concentration in products of probability spaces with the Hamming distance

The Hamming distance of two points of a product of `n` sets is the number of coordinates in which
they differ. For a product of probability measures a function with Lipschitz constant `1` for this
distance is sub-Gaussian around its mean with the constant `n / 4`, by the inequality of McDiarmid.
If a set `A` has measure at least `1 / 2`, then the points at distance more than `t` from `A` have
measure at most `exp (-t² / (2 n))`.

* `TopComb.exists_distance_function`: the distance to a set, for a distance with values in `ℕ`.
* `TopComb.hasSubgaussianMGF_pi_of_hammingDist`: Lipschitz functions.
* `TopComb.measureReal_pi_hammingDist_le`: sets, for products of countable probability spaces.
* `TopComb.card_hammingDist_le`: sets, for products of finite sets with the counting measure.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 14.2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace TopComb

/-- **The distance to a set.** Let `d` be a distance on `X` with values in `ℕ`, and let `A` be a
nonempty set. There is a function `s` that is `0` on `A`, does not expand distances, and is larger
than `t` at every point `x` with `d x a > t` for all `a ∈ A`. -/
theorem exists_distance_function {X : Type*} (d : X → X → ℕ) (h0 : ∀ x, d x x = 0)
    (hs : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z) {A : Set X}
    (hA : A.Nonempty) :
    ∃ s : X → ℝ, (∀ a ∈ A, s a = 0) ∧ (∀ x y, |s x - s y| ≤ d x y) ∧
      ∀ x (t : ℝ), (∀ a ∈ A, t < d x a) → t < s x := by
  have hmem : ∀ x, ∃ a ∈ A, d x a = sInf (d x '' A) := fun x => Nat.sInf_mem (hA.image (d x))
  have hle : ∀ x, ∀ a ∈ A, sInf (d x '' A) ≤ d x a := fun x a ha => Nat.sInf_le ⟨a, ha, rfl⟩
  have h1 : ∀ x y, sInf (d x '' A) ≤ d x y + sInf (d y '' A) := fun x y => by
    obtain ⟨a, ha, h⟩ := hmem y
    rw [← h]
    exact (hle x a ha).trans (htri x y a)
  refine ⟨fun x => (sInf (d x '' A) : ℕ), fun a ha => ?_, fun x y => ?_, fun x t h => ?_⟩
  · have h2 := hle a a ha
    rw [h0] at h2
    exact Nat.cast_eq_zero.2 (Nat.le_zero.1 h2)
  · have h2 : ((sInf (d x '' A) : ℕ) : ℝ) ≤ d x y + (sInf (d y '' A) : ℕ) := by
      exact_mod_cast h1 x y
    have h3 : ((sInf (d y '' A) : ℕ) : ℝ) ≤ d x y + (sInf (d x '' A) : ℕ) := by
      rw [hs x y]
      exact_mod_cast h1 y x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨a, ha, h2⟩ := hmem x
    have h3 := h a ha
    rwa [h2] at h3

section Product

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, DecidableEq (Ω i)]

/-- **Lipschitz functions for the Hamming distance.** Let `f` be a measurable function on the
product of `n` probability spaces with `|f x - f y| ≤ L k` for points that differ in `k`
coordinates. Then `f` is sub-Gaussian around its mean with the constant `n L² / 4`. -/
theorem hasSubgaussianMGF_pi_of_hammingDist [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, Ω i) → ℝ} (hf : Measurable f) {L : ℝ≥0}
    (hL : ∀ x y, |f x - f y| ≤ L * hammingDist x y) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi P) (Fintype.card ι * L ^ 2 / 4)
      (Measure.pi P) := by
  have h := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences P f hf
      (fun _ => (L : ℝ)) fun i x y hxy => by
    refine (hL x y).trans ?_
    have h1 : hammingDist x y ≤ 1 := by
      refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans (Finset.card_singleton i).le
      by_contra hji
      exact (Finset.mem_filter.1 hj).2 (hxy j (by simpa using hji))
    exact mul_le_of_le_one_right L.2 (by exact_mod_cast h1)
  simp only [Real.toNNReal_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rwa [← mul_div_assoc] at h

/-- **Concentration for the Hamming distance** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.2.3). Let `P` be a product of `n` probability measures on countable spaces, and let `A`
be a set with `P A ≥ 1 / 2`. The points that differ from every point of `A` in more than `t`
coordinates have measure at most `exp (-t² / (2 n))`. -/
theorem measureReal_pi_hammingDist_le [∀ i, MeasurableSpace (Ω i)] [∀ i, Countable (Ω i)]
    [∀ i, MeasurableSingletonClass (Ω i)] (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] {A : Set (∀ i, Ω i)} (hA : 1 / 2 ≤ (Measure.pi P).real A)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∀ a ∈ A, t < hammingDist x a} ≤
      Real.exp (-t ^ 2 / (2 * Fintype.card ι)) := by
  have hne : A.Nonempty := by
    by_contra! h0
    norm_num [h0] at hA
  obtain ⟨s, hs0, hsL, hst⟩ := exists_distance_function (fun x y : ∀ i, Ω i => hammingDist x y)
    hammingDist_self hammingDist_comm hammingDist_triangle hne
  have h1 := measureReal_pos_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_pi_of_hammingDist P (measurable_of_countable s) (L := 1)
      (by simpa using hsL)) (hA.trans (measureReal_mono fun a ha => (hs0 a ha).le)) ht
  refine (measureReal_mono fun x hx => hst x t hx).trans (h1.trans (le_of_eq (congrArg _ ?_)))
  push_cast
  congr 1
  ring

/-- **Concentration in a product of finite sets** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 14.2.3). Let `X` be a product of `n` finite sets, for example the set of the words of length
`n` over a finite alphabet, and let `A ⊆ X` contain at least half of the elements. The number of the
elements that differ from every element of `A` in more than `t` coordinates is at most
`exp (-t² / (2 n)) |X|`. -/
theorem card_hammingDist_le [DecidableEq ι] [∀ i, Fintype (Ω i)] {A : Finset (∀ i, Ω i)}
    (hA : Fintype.card (∀ i, Ω i) ≤ 2 * A.card) {t : ℝ} (ht : 0 ≤ t) :
    (({x | ∀ a ∈ A, t < hammingDist x a} : Finset (∀ i, Ω i)).card : ℝ) ≤
      Real.exp (-t ^ 2 / (2 * Fintype.card ι)) * Fintype.card (∀ i, Ω i) := by
  classical
  rcases isEmpty_or_nonempty (∀ i, Ω i) with he | he
  · simp [Finset.eq_empty_of_isEmpty]
  have hne : ∀ i, Nonempty (Ω i) := fun i => ⟨he.some i⟩
  let _ : ∀ i, MeasurableSpace (Ω i) := fun i => ⊤
  have hN : (0 : ℝ) < Fintype.card (∀ i, Ω i) := by exact_mod_cast Fintype.card_pos
  have hP : ∀ S : Finset (∀ i, Ω i),
      (Measure.pi fun i => uniformOn (Set.univ : Set (Ω i))).real S =
        S.card / Fintype.card (∀ i, Ω i) := fun S => by
    have h1 : ∀ x : ∀ i, Ω i, (Measure.pi fun i => uniformOn (Set.univ : Set (Ω i))).real {x} =
        1 / Fintype.card (∀ i, Ω i) := fun x => by
      rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Fintype.card_pi]
      simp [uniformOn_univ]
    rw [← sum_measureReal_singleton, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const,
      nsmul_eq_mul, mul_one_div]
  have h1 := measureReal_pi_hammingDist_le (fun i => uniformOn (Set.univ : Set (Ω i)))
    (A := (A : Set (∀ i, Ω i))) (by
      rw [hP, div_le_div_iff₀ two_pos hN, one_mul, mul_comm]
      exact_mod_cast hA) ht
  have h2 : {x : ∀ i, Ω i | ∀ a ∈ (A : Set (∀ i, Ω i)), t < hammingDist x a} =
      (({x | ∀ a ∈ A, t < hammingDist x a} : Finset (∀ i, Ω i)) : Set (∀ i, Ω i)) := by
    ext x
    simp
  rwa [h2, hP, div_le_iff₀ hN] at h1

end Product

end TopComb
