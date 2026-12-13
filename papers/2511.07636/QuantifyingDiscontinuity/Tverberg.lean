module

public import QuantifyingDiscontinuity.TverbergDefs
public import QuantifyingDiscontinuity.ThickeningAction
public import TopComb.Discontinuity.SphereMap
public import TopComb.Tverberg.DeletedProduct
public import TopComb.MetricThickening.Barycenter

/-!
# Quantified topological Tverberg

The prime-power obstruction of Proposition 4.7, the lower bound of Lemma 4.8, and Theorems
4.2, 4.3 and 1.4 of arXiv:2511.07636. Equivariant convex approximation converts a function
with small angular modulus into a continuous sphere map, to which the obstruction applies.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Rips TopComb.Discontinuity Set
open scoped ENNReal

namespace QuantifyingDiscontinuity

/-- The regular-simplex angle in the sum-zero representation. -/
def tverbergAngle (r d : ℕ) : ℝ := Real.arccos (-1 / ((d * (r - 1) : ℕ) : ℝ))

theorem tverbergAngle_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    0 < tverbergAngle r d := by
  apply Real.arccos_pos.mpr
  have hm : 0 < ((d * (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < d) (by omega : 0 < r - 1)
  exact (div_neg_of_neg_of_pos (by norm_num) hm).trans (by norm_num)

/-- The coordinate form of the deleted-product obstruction in Proposition 4.7. -/
theorem not_exists_equivariant_nonzero_confMap {r : ℕ} (hpp : IsPrimePow r) (d : ℕ) :
    ¬ ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)), SumZero r d),
      (∀ x, g x ≠ 0) ∧ ∀ π x, g (deletedPerm π x) = SumZero.isometry π (g x) := by
  rintro ⟨g, hne, heq⟩
  let h : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)), Fin r → Fin d → ℝ) :=
    ⟨fun x => tupleCoords r d (g x),
      (continuous_tupleCoords r d).comp (continuous_subtype_val.comp g.continuous)⟩
  apply not_exists_continuousMap_X_Wne_of_isPrimePow hpp d
  refine ⟨h, fun x => ⟨mem_SumZero.mp (g x).2, ?_⟩, fun π x => ?_⟩
  · intro hz
    apply hne x
    apply Subtype.ext
    apply (tupleCoords r d).injective
    change tupleCoords r d (g x).1 = tupleCoords r d (0 : EuclideanSpace ℝ (Fin r × Fin d))
    rw [map_zero]
    exact hz
  · change tupleCoords r d (g (deletedPerm π x)) = tupAct π (tupleCoords r d (g x))
    rw [heq]
    rfl

/-- Proposition 4.7 of arXiv:2511.07636, the nonexistence direction for prime powers. -/
theorem proposition_4_7 {r d : ℕ} (hpp : IsPrimePow r) (_hd : 1 ≤ d) :
    ¬ ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
        Metric.sphere (0 : SumZero r d) 1),
      ∀ π x, (g (deletedPerm π x) : SumZero r d) = SumZero.isometry π (g x) := by
  rintro ⟨g, heq⟩
  apply not_exists_equivariant_nonzero_confMap hpp d
  refine ⟨⟨fun x => (g x : SumZero r d), continuous_subtype_val.comp g.continuous⟩,
    fun x => ?_, heq⟩
  exact AngSphere.coe_ne_zero (AngSphere.ofSphere (g x))

theorem not_exists_equivariant_angular_confMap {r : ℕ} (hpp : IsPrimePow r) (d : ℕ) :
    ¬ ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)), AngSphere (SumZero r d)),
      ∀ π x, (g (deletedPerm π x) : SumZero r d) = SumZero.isometry π (g x) := by
  rintro ⟨g, heq⟩
  exact not_exists_equivariant_nonzero_confMap hpp d
    ⟨⟨fun x => (g x : SumZero r d), AngSphere.continuous_coe.comp g.continuous⟩,
      fun x => AngSphere.coe_ne_zero (g x), heq⟩

/-- Theorem 4.3 of arXiv:2511.07636: quantified topological Tverberg. -/
theorem theorem_4_3 {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d)
    (f : Simplex ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) : ENNReal.ofReal (tverbergAngle r d) ≤ alphaR f hf := by
  by_contra! hsmall
  let := deletedAction r ((r - 1) * (d + 1)) ((r - 1) * (d + 1))
  let := deletedIsometricAction r ((r - 1) * (d + 1)) ((r - 1) * (d + 1))
  have hdim : 0 < Module.finrank ℝ (SumZero r d) := by
    rw [finrank_SumZero hpp.one_lt.le]
    exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hpp.one_lt)
  have hdisc : modDisc (normalizedConfMap f hf) <
      ENNReal.ofReal (Real.arccos (-1 / (Module.finrank ℝ (SumZero r d) : ℝ))) := by
    simpa only [finrank_SumZero hpp.one_lt.le, tverbergAngle, alphaR] using hsmall
  obtain ⟨g, hg⟩ := exists_continuous_equivariant_sphereMap (SumZero.representation r d)
    (normalizedConfMap f hf) (normalizedConfMap_perm f hf) hdim hdisc
  exact not_exists_equivariant_angular_confMap hpp d ⟨g, hg⟩

/-- Theorem 1.4 of arXiv:2511.07636, restating quantified topological Tverberg. -/
theorem theorem_1_4 {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d)
    (f : Simplex ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) : ENNReal.ofReal (tverbergAngle r d) ≤ alphaR f hf :=
  theorem_4_3 hpp hd f hf

/-- Theorem 4.2 of arXiv:2511.07636: an almost `r`-injective function in the prime-power
Tverberg dimensions cannot be continuous. -/
theorem theorem_4_2 {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d)
    (f : Simplex ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) : ¬ Continuous f := by
  intro hc
  have h := theorem_4_3 hpp hd f hf
  rw [remark_4_6 f hf hc] at h
  exact (ENNReal.ofReal_pos.mpr (tverbergAngle_pos hpp.one_lt hd)).not_ge h

/-- Lemma 4.8 of arXiv:2511.07636: below the regular-simplex angle there is no equivariant
map from the deleted product into the metric thickening. -/
theorem lemma_4_8_le {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d) {ρ : ℝ}
    (hρ : ρ < tverbergAngle r d) :
    ¬ ∃ g : C(X r ((r - 1) * (d + 1)) ((r - 1) * (d + 1)),
        MetricThickening (AngSphere (SumZero r d)) ρ),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) := by
  rintro ⟨g, heq⟩
  have hdim : 0 < Module.finrank ℝ (SumZero r d) := by
    rw [finrank_SumZero hpp.one_lt.le]
    exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hpp.one_lt)
  have hρ' : ρ < Real.arccos (-1 / (Module.finrank ℝ (SumZero r d) : ℝ)) := by
    simpa only [finrank_SumZero hpp.one_lt.le, tverbergAngle] using hρ
  let B := MetricThickening.normalizedBarycenter hdim hρ'
  apply not_exists_equivariant_angular_confMap hpp d
  refine ⟨B.comp g, fun π x => ?_⟩
  change (B (g (deletedPerm π x)) : SumZero r d) = SumZero.isometry π (B (g x))
  rw [heq]
  exact congrArg (fun z : AngSphere (SumZero r d) => (z : SumZero r d))
    (MetricThickening.normalizedBarycenter_map hdim hρ' hdim hρ'
      (SumZero.isometry π).toLinearIsometry (g x))

end QuantifyingDiscontinuity
