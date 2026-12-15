module

public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import TopComb.Index.Connectivity

@[expose] public section

/-!
# Odd self-maps of spheres act nontrivially on top homology

A continuous odd map `g : Sⁿ → Sⁿ` with `n ≥ 1` induces a nonzero map on `Hₙ(-; ℤ)`
(`TopComb.AntipodalCoincidence.singularHomologyMap_ne_zero_of_odd`). This is the part of Borsuk's
theorem (odd self-maps of spheres have odd degree) used for the antipodal coincidence theorem.

Proof: if the induced map vanished, the homological degree of `g` would be `0`
(`ContinuousMap.sphereDegree_eq_iff_singularHomologyMap`), so `g` would be null-homotopic by the
Hopf classification (`ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero_euclideanSpace`). A
null-homotopy of an odd map extends it to an odd map `Sⁿ⁺¹ → Sⁿ`
(`TopComb.ConnectedCover.next`), which the Borsuk–Ulam theorem excludes
(`TopComb.BorsukUlam.no_odd_map`).
-/

noncomputable section

open Metric

namespace TopComb.AntipodalCoincidence

open Examples

/-- An odd self-map of `Sⁿ` is not null-homotopic. -/
theorem not_nullhomotopic_of_odd {n : ℕ} (g : C(Sphere n, Sphere n))
    (hg : ∀ x, g (-x) = -g x) : ¬ g.Nullhomotopic := by
  intro hnull
  have hinv : Function.Involutive (antipode n) := fun x => neg_neg x
  obtain ⟨F, hF⟩ := ConnectedCover.next (τ := antipode n) hinv g hg hnull
  exact BorsukUlam.no_odd_map (Nat.lt_succ_self n) F.continuous hF

/-- **Odd self-maps of spheres are homologically nontrivial.** A continuous odd map
`g : Sⁿ → Sⁿ` with `n ≥ 1` induces a nonzero map on `Hₙ(-; ℤ)`. -/
theorem singularHomologyMap_ne_zero_of_odd {n : ℕ} (hn : 1 ≤ n) (g : C(Sphere n, Sphere n))
    (hg : ∀ x, g (-x) = -g x) : ContinuousMap.singularHomologyMap ℤ n g ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h0
  have hdeg : g.sphereDegree = 0 :=
    (g.sphereDegree_eq_iff_singularHomologyMap (m := m) (by simp)).2 (by rw [h0, zero_smul])
  exact not_nullhomotopic_of_odd g hg
    ((ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero_euclideanSpace hn).2 hdeg)

end TopComb.AntipodalCoincidence
