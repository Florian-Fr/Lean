module

public import TopComb.Index.Dihedral.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Smoothing a dihedral homotopy relative to its initial map

First reparametrize the continuous homotopy so it is constant on a time collar of `0`.
Blend a smooth equivariant approximation with the initial map in that collar. The resulting
homotopy is exactly the initial map near `0`, remains uniformly close to the reparametrization,
and is smooth wherever that initial map is smooth.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace TransversalEquipartitions

open TopComb.Dihedral

/-- Traverse the original homotopy between times `1/3` and `2/3`. -/
def homotopyTime (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

theorem continuous_homotopyTime : Continuous homotopyTime :=
  Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)

theorem homotopyTime_mem (t : ℝ) : homotopyTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem homotopyTime_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : homotopyTime t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

@[simp]
theorem homotopyTime_one : homotopyTime 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The approximation is blended with the initial map between times `1/4` and `1/3`. -/
private def initialWeight (t : ℝ) : ℝ := Real.smoothTransition (4 - 12 * t)

private theorem contDiff_initialWeight : ContDiff ℝ ∞ initialWeight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private theorem initialWeight_eq_one {t : ℝ} (ht : t ≤ 1 / 4) : initialWeight t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem initialWeight_eq_zero {t : ℝ} (ht : 1 / 3 ≤ t) : initialWeight t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth approximation on a spatial region, relative to the initial time collar. No
smoothness of the initial map is required outside that region. -/
theorem exists_collared_equivariant_approx (D : D4Act X Y) {H : ℝ × X → Y}
    (hH : Continuous H) (he : D.Equivariant H) {U : Set X}
    (hinit : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun z => H (0, z)) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ × X → Y, Continuous K ∧ D.Equivariant K ∧
      (∀ p : ℝ × X, p.2 ∈ U → ContDiffAt ℝ ∞ K p) ∧
      (∀ t ≤ (1 / 4 : ℝ), ∀ x, K (t, x) = H (0, x)) ∧
      ∀ p, ‖K p - H (homotopyTime p.1, p.2)‖ < ε := by
  let H₁ : ℝ × X → Y := fun p => H (homotopyTime p.1, p.2)
  have hH₁ : Continuous H₁ :=
    hH.comp ((continuous_homotopyTime.comp continuous_fst).prodMk continuous_snd)
  have he₁ : D.Equivariant H₁ :=
    ⟨fun t x => he.map_A₀ (homotopyTime t) x, fun t x => he.map_A₁ (homotopyTime t) x,
      fun t x => he.map_Aτ (homotopyTime t) x⟩
  obtain ⟨Q, hQ, heQ, hnear⟩ := D.exists_contDiff_equivariant_near ⊤ hH₁ he₁ hε
  let K : ℝ × X → Y := fun p =>
    initialWeight p.1 • H (0, p.2) + (1 - initialWeight p.1) • Q p
  have hw : ContDiff ℝ ∞ (fun p : ℝ × X => initialWeight p.1) :=
    contDiff_initialWeight.comp contDiff_fst
  refine ⟨K, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hleft : Continuous (fun p : ℝ × X => H (0, p.2)) :=
      hH.comp (continuous_const.prodMk continuous_snd)
    exact (hw.continuous.smul hleft).add ((continuous_const.sub hw.continuous).smul hQ.continuous)
  · intro t z
    simp only [K, he.map_A₀, heQ.map_A₀, map_add, map_smul]
  · intro t z
    simp only [K, he.map_A₁, heQ.map_A₁, map_add, map_smul]
  · intro t z
    simp only [K, he.map_Aτ, heQ.map_Aτ, map_add, map_smul]
  · intro p hp
    have hleft : ContDiffAt ℝ ∞ (fun q : ℝ × X => H (0, q.2)) p :=
      (hinit p.2 hp).comp p contDiff_snd.contDiffAt
    exact (hw.contDiffAt.smul hleft).add
      ((contDiffAt_const.sub hw.contDiffAt).smul hQ.contDiffAt)
  · intro t ht x
    simp [K, initialWeight_eq_one ht]
  · intro p
    change ‖K p - H₁ p‖ < ε
    by_cases hp : p.1 ≤ 1 / 3
    · have hH₁p : H₁ p = H (0, p.2) := by simp [H₁, homotopyTime_eq_zero hp]
      have hdiff : K p - H₁ p = (1 - initialWeight p.1) • (Q p - H₁ p) := by
        rw [smul_sub, hH₁p]
        simp only [K, sub_smul, one_smul]
        abel
      have h₀ : 0 ≤ initialWeight p.1 := Real.smoothTransition.nonneg _
      have h₁ : initialWeight p.1 ≤ 1 := Real.smoothTransition.le_one _
      rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h₀)).trans_lt (hnear p)
    · simpa [K, initialWeight_eq_zero (le_of_not_ge hp)] using hnear p

end TransversalEquipartitions
