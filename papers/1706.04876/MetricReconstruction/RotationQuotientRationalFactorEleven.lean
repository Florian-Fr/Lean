module

public import MetricReconstruction.RationalIndecomposableProducts
public import MetricReconstruction.RotationQuotientRationalStableExact

import MetricReconstruction.RotationQuotientRationalDuality

@[expose] public section

/-! # Primitive rational cohomology classes of `Spin(11)` -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Metric Module TauCeti TopComb
  TopComb.Discontinuity
open scoped ContinuousMap MonoidalCategory

namespace MetricReconstruction

open RegularFrame

private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev β (n j : ℕ) := finrank ℚ (fieldHomology ℚ (Spin n) j)

/-- Group multiplication as a map of topological spaces. -/
def spinRationalMul (n : ℕ) :
    TopCat.of (realCliffordSpinGroupZero n) ⊗ TopCat.of (realCliffordSpinGroupZero n) ⟶
      TopCat.of (realCliffordSpinGroupZero n) :=
  TopCat.ofHom ⟨fun a => a.1 * a.2, continuous_fst.mul continuous_snd⟩

theorem spinRationalMul_left (n : ℕ) :
    leftInclusion (TopCat.of (realCliffordSpinGroupZero n)) 1 ≫ spinRationalMul n = 𝟙 _ := by
  unfold leftInclusion spinRationalMul
  ext x
  exact congrArg Subtype.val (mul_one x)

theorem spinRationalMul_right (n : ℕ) :
    rightInclusion (TopCat.of (realCliffordSpinGroupZero n)) 1 ≫ spinRationalMul n = 𝟙 _ := by
  unfold rightInclusion spinRationalMul
  ext x
  exact congrArg Subtype.val (one_mul x)

private def spinElevenQuotientIso (j : ℕ) :
    fieldHomology ℚ (Spin 11) j ≅ fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 10)) j :=
  spinRationalHomologyIsoRotation 10 j (by decide) ≪≫ rotationQuotientRationalHomologyIso 10 j

/-- Every rational homology group of `Spin(11)` is finite-dimensional. -/
theorem finite_spinElevenRationalHomology (j : ℕ) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 11)) j) := by
  let := finite_rotationQuotientRationalHomology 10 j (by decide)
  exact Module.Finite.equiv (spinElevenQuotientIso j).symm.toLinearEquiv

private theorem spinEleven_betti_le_eight (j : ℕ) (hj : j < 9) :
    β 11 j = if j = 0 ∨ j = 3 ∨ j = 7 then 1 else 0 := by
  by_cases h₈ : j = 8
  · subst j
    exact (spinElevenQuotientIso 8).toLinearEquiv.finrank_eq.trans
      (ModuleCat.finrank_eq_zero_of_isZero (isZero_rotationQuotientEighthRationalHomology 10 (by decide)))
  · obtain ⟨e₁⟩ := nonempty_spinHomology_succIso ℚ 8 j (by omega)
    obtain ⟨e₂⟩ := nonempty_spinHomology_succIso ℚ 9 j hj
    refine (e₁ ≪≫ e₂).toLinearEquiv.finrank_eq.symm.trans ?_
    change β 9 j = _
    rw [show β 9 j = _ from finrank_spinNineRationalHomology j]
    interval_cases j <;> decide

private theorem spinEleven_betti_eleven : β 11 11 = 1 :=
  (spinElevenQuotientIso 11).toLinearEquiv.finrank_eq.trans
    ((finrank_rotationQuotientTenthEleventhRationalHomology 10 (by decide)).2.trans (by decide))

/-- A degree in `{3, 7, 11}` has a nonzero rational cohomology class of
`Spin(11)` whose pullback under multiplication is the sum of its two projections. -/
theorem exists_spinEleven_nonzero_primitive (p : ℕ) (hp : p = 3 ∨ p = 7 ∨ p = 11) :
    let X := TopCat.of (realCliffordSpinGroupZero 11)
    ∃ a : ratCoh X p, a ≠ 0 ∧
      pull (spinRationalMul 11) p a = leftPull X p a + rightPull X p a := by
  let := finite_spinElevenRationalHomology
  have hβ : β 11 p = 1 := by
    rcases hp with rfl | rfl | rfl
    · exact (spinEleven_betti_le_eight 3 (by decide)).trans (by decide)
    · exact (spinEleven_betti_le_eight 7 (by decide)).trans (by decide)
    · exact spinEleven_betti_eleven
  have hdim : finrank ℚ (ratCoh (Spin 11) p) = 1 :=
    ((Spin 11).finrank_singularCohomology p).trans hβ
  let : Nontrivial (ratCoh (Spin 11) p) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (hdim.symm ▸ Nat.one_pos)
  obtain ⟨a, ha⟩ := exists_ne (0 : ratCoh (Spin 11) p)
  refine ⟨a, ha, pull_mul_eq_projection_sum_of_noMixed 1 (spinRationalMul 11)
    (spinRationalMul_left 11) (spinRationalMul_right 11) ?_ (by omega) ?_ a⟩
  · exact (spinEleven_betti_le_eight 0 (by decide)).trans (by decide)
  · intro i k hi hk hik
    change β 11 i * β 11 k = 0
    have hz (j : ℕ) (hj : j < 9) (h0 : j ≠ 0) (h3 : j ≠ 3) (h7 : j ≠ 7) :
        β 11 j = 0 := by rw [spinEleven_betti_le_eight j hj, ite_eq_right (by tauto)]
    by_cases h : i < 9 ∧ i ≠ 3 ∧ i ≠ 7
    · rw [hz i h.1 (by omega) h.2.1 h.2.2, zero_mul]
    · rw [hz k (by omega) (by omega) (by omega) (by omega), mul_zero]

private theorem rationalCupDecomposables_eq_top_of_finrank_one
    {X : TopCat.{0}} {p q n : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p + q = n)
    (a : ratCoh X p) (b : ratCoh X q) (hab : cup X h a b ≠ 0)
    (hdim : finrank ℚ (ratCoh X n) = 1) : rationalCupDecomposables X n = ⊤ := by
  have hmem : cup X h a b ∈ rationalCupDecomposables X n :=
    Submodule.subset_span ⟨p, q, h, a, b, hp, hq, rfl⟩
  apply top_unique
  rw [← (finrank_eq_one_iff_of_ne_zero (K := ℚ) (cup X h a b) hab).mp hdim]
  exact (Submodule.span_singleton_le_iff_mem ..).mpr hmem

/-- Every degree-ten rational cohomology class of `Spin(11)` is a linear
combination of cup products of classes of positive degrees. -/
theorem rationalCupDecomposables_spinEleven_ten_eq_top :
    rationalCupDecomposables (TopCat.of (realCliffordSpinGroupZero 11)) 10 = ⊤ := by
  obtain ⟨a, ha, hma⟩ := exists_spinEleven_nonzero_primitive 3 (Or.inl rfl)
  obtain ⟨b, hb, hmb⟩ := exists_spinEleven_nonzero_primitive 7 (Or.inr (Or.inl rfl))
  have hab := cup_ne_zero_of_primitive (spinRationalMul 11) (p := 3) (q := 7)
    (by decide) a b ha hb hma hmb
  refine rationalCupDecomposables_eq_top_of_finrank_one (X := Spin 11) (n := 10)
    (by decide) (by decide) rfl a b hab ?_
  exact ((Spin 11).finrank_singularCohomology 10).trans
    ((spinElevenQuotientIso 10).toLinearEquiv.finrank_eq.trans
      (finrank_rotationQuotientTenthEleventhRationalHomology 10 (by decide)).1)

end MetricReconstruction
