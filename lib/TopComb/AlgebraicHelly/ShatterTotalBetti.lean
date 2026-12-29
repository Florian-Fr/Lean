module

public import TopComb.AlgebraicHelly.ShatterPolynomialHelly

/-! # Fractional Helly theorems for bounds in terms of the number of sets

Two conjectures of Kalai and Meshulam on finite families of arbitrary subsets of `ℝ^d`, for
singular homology with coefficients in the field with two elements.

* `shatter_fractionalHelly_growth`: the reduced Betti numbers in degrees `q ≤ d` of every
  intersection of `s` members are at most `Ψ s`, for an arbitrary function `Ψ`
  (S. Avvakumov, M. Bin and X. Goaoc, arXiv:2601.02920, Conjecture 1, where `Ψ s = O(s^d)`).
* `shatter_fractionalHelly_totalBetti`: the sum of the reduced Betti numbers of every intersection
  of `s` members is at most `γ * s^(d+1)`
  (I. Bárány and G. Kalai, *Helly-type problems*, arXiv:2108.08804, Conjecture 2.6).

Both follow from `shatter_fractionalHelly_reducedModTwo`, since a bound for all `s` bounds the
finitely many Betti numbers that are used there. Families with fewer than `2(d+1)` members are
included: the members of one intersecting `(d+1)`-tuple are at least half of such a family. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology Module

namespace TopComb.AlgebraicHelly

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype ι]

/-- The fractional Helly theorem for reduced mod-two Betti numbers and all families with at least
`d + 1` members. -/
theorem shatter_fractionalHelly_reducedModTwo_of_succ_le (A : ι → Set E) (d B : ℕ)
    (hd : Module.finrank ℝ E = d) (hd0 : 0 < d)
    (α : ℝ) (hα : 0 ≤ α) (hn : d + 1 ≤ Fintype.card ι)
    (hfaces : α * ((Fintype.card ι).choose (d + 1) : ℝ) ≤ (intersectingFaces A d).card)
    (hBfinite : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card + q ≤ d →
      Module.Finite (ZMod 2) (reducedIntersectionHomology A S q))
    (hB : ∀ S : Finset ι, S ≠ ∅ → ∀ q, S.card + q ≤ d →
      Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) ≤ B) :
    ∃ S : Finset ι, (familyIntersection (TopCat.of E) A S).Nonempty ∧
      α * (Fintype.card ι) ≤
        ((B + 1 : ℕ) : ℝ) * d * 2 ^ (d + 1) * (d + 1).factorial * S.card := by
  classical
  by_cases hn' : 2 * (d + 1) ≤ Fintype.card ι
  · let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    exact shatter_fractionalHelly_reducedModTwo A d B hd hd0 α hα hn' hfaces hBfinite hB
  rcases hα.eq_or_lt with rfl | hα
  · refine ⟨∅, ⟨0, by simp [familyIntersection]⟩, by simp⟩
  have hchoose : (0 : ℝ) < ((Fintype.card ι).choose (d + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have hle : (intersectingFaces A d).card ≤ (Fintype.card ι).choose (d + 1) := by
    rw [← Finset.card_univ, ← Finset.card_powersetCard]
    refine Finset.card_le_card fun S hS => ?_
    simp only [intersectingFaces, Finset.mem_filter] at hS
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hS.2.1⟩
  have hα1 : α ≤ 1 := by
    have h : α * ((Fintype.card ι).choose (d + 1) : ℝ) ≤
        1 * ((Fintype.card ι).choose (d + 1) : ℝ) := by
      rw [one_mul]
      exact hfaces.trans (by exact_mod_cast hle)
    exact le_of_mul_le_mul_right h hchoose
  have hne : (intersectingFaces A d).Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast (mul_pos hα hchoose).trans_le hfaces
  obtain ⟨S, hS⟩ := hne
  simp only [intersectingFaces, Finset.mem_filter] at hS
  refine ⟨S, hS.2.2, ?_⟩
  have hc : Fintype.card ι ≤ (B + 1) * d * 2 ^ (d + 1) * (d + 1).factorial * S.card := by
    rw [hS.2.1]
    refine (not_le.1 hn').le.trans (Nat.mul_le_mul_right _ ?_)
    have h1 : 1 ≤ (B + 1) * d := Nat.mul_pos (Nat.succ_pos B) hd0
    have h2 : 2 ≤ 2 ^ (d + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := d)
      omega
    calc 2 = 1 * 2 * 1 := rfl
      _ ≤ (B + 1) * d * 2 ^ (d + 1) * (d + 1).factorial :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.factorial_pos _)
  calc α * (Fintype.card ι) ≤ 1 * (Fintype.card ι) := by gcongr
    _ = (Fintype.card ι : ℝ) := one_mul _
    _ ≤ _ := by exact_mod_cast hc

/-- If the reduced mod-two Betti numbers in degrees `q ≤ d` of every intersection of `s` members
are at most `Ψ s`, for an arbitrary function `Ψ`, then a positive fraction of intersecting
`(d+1)`-tuples forces a point in a positive fraction of the sets. For functions with
`Ψ s = O(s^d)` this is the conjecture of Kalai and Meshulam in the form of arXiv:2601.02920,
Conjecture 1. The number `β` depends only on `d`, `Ψ` and `α`. -/
theorem shatter_fractionalHelly_growth (d : ℕ) (hd0 : 0 < d) (Ψ : ℕ → ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (ι : Type) [Fintype ι] (A : ι → Set (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ Fintype.card ι →
      (∀ S : Finset ι, S ≠ ∅ → ∀ q ≤ d,
        Module.Finite (ZMod 2) (reducedIntersectionHomology A S q) ∧
        Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) ≤ Ψ S.card) →
      α * ((Fintype.card ι).choose (d + 1) : ℝ) ≤ (intersectingFaces A d).card →
      ∃ S : Finset ι, (⋂ i ∈ S, A i).Nonempty ∧ β * (Fintype.card ι) ≤ S.card := by
  set B := (Finset.range (d + 1)).sup Ψ
  have hc : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) * d * 2 ^ (d + 1) * (d + 1).factorial := by positivity
  refine ⟨α / (((B + 1 : ℕ) : ℝ) * d * 2 ^ (d + 1) * (d + 1).factorial), by positivity, ?_⟩
  intro ι _ A hn hA hfaces
  obtain ⟨S, hS, h⟩ := shatter_fractionalHelly_reducedModTwo_of_succ_le A d B (by simp) hd0 α
    hα.le hn hfaces (fun S hS q hq => (hA S hS q (by omega)).1)
    (fun S hS q hq => (hA S hS q (by omega)).2.trans
      (Finset.le_sup (f := Ψ) (Finset.mem_range.2 (by omega))))
  refine ⟨S, hS, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (S.card : ℝ)]
  exact h

/-- If the sum of the reduced mod-two Betti numbers of every intersection of `s` members is at
most `γ * s^(d+1)`, then a positive fraction of intersecting `(d+1)`-tuples forces a point in a
positive fraction of the sets. This is the conjecture of Kalai and Meshulam in the form of
Bárány and Kalai, arXiv:2108.08804, Conjecture 2.6, for coefficients in the field with two
elements. The sum over all degrees is bounded by bounding all its finite partial sums. The number
`β` depends only on `d`, `γ` and `α`. -/
theorem shatter_fractionalHelly_totalBetti (d : ℕ) (hd0 : 0 < d) (γ : ℝ) (α : ℝ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ (ι : Type) [Fintype ι] (A : ι → Set (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ Fintype.card ι →
      (∀ S : Finset ι, S ≠ ∅ →
        (∀ q, Module.Finite (ZMod 2) (reducedIntersectionHomology A S q)) ∧
        ∀ N : ℕ, ∑ q ∈ Finset.range N,
          (Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) : ℝ) ≤
            γ * (S.card : ℝ) ^ (d + 1)) →
      α * ((Fintype.card ι).choose (d + 1) : ℝ) ≤ (intersectingFaces A d).card →
      ∃ S : Finset ι, (⋂ i ∈ S, A i).Nonempty ∧ β * (Fintype.card ι) ≤ S.card := by
  obtain ⟨β, hβ, h⟩ := shatter_fractionalHelly_growth d hd0
    (fun s => ⌊γ * (s : ℝ) ^ (d + 1)⌋₊) α hα
  refine ⟨β, hβ, fun ι _ A hn hA hfaces => h ι A hn (fun S hS q _ => ⟨(hA S hS).1 q, ?_⟩) hfaces⟩
  refine Nat.le_floor (le_trans ?_ ((hA S hS).2 (q + 1)))
  exact Finset.single_le_sum
    (f := fun q => (Module.finrank (ZMod 2) (reducedIntersectionHomology A S q) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.self_mem_range_succ q)

end TopComb.AlgebraicHelly
