module

public import ColorfulBU.Core
public import ColorfulBU.Masses

@[expose] public section

/-!
# The colorful ham sandwich theorem

Theorem 5.2 of arXiv:2309.14539 applies the colorful Borsuk–Ulam theorem to the matrix
of half-space mass differences. Its hypothesis says that a measure maximizing one
family's centered half-space mass cannot minimize the corresponding family entry in
another row. The conclusion includes sphere parameters at infinity; bounded supports
also give an affine hyperplane.
-/

noncomputable section

open Set MeasureTheory TopComb TopComb.Examples TopComb.MassPartition

namespace ColorfulBU

/-- A measure's centered half-space mass is maximal in its ordered family. -/
def Maximizes {d n : ℕ} (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) (i : Fin n) : Prop :=
  ∀ j, centeredMass (μ j) z b ≤ centeredMass (μ i) z b

/-- A measure's centered half-space mass is minimal in its ordered family. -/
def Minimizes {d n : ℕ} (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) (i : Fin n) : Prop :=
  ∀ j, centeredMass (μ i) z b ≤ centeredMass (μ j) z b

/-- The compatibility condition of Theorem 5.2 of arXiv:2309.14539, for affine
hyperplanes with nonzero normal. -/
def CompatibleMassFamilies {d : ℕ}
    (μ : Fin (d + 1) → Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → ∀ b : ℝ,
    ∀ a c, a ≠ c → ∀ i, Maximizes (μ a) z b i → ¬Minimizes (μ c) z b i

private theorem exists_pos_total_of_compatible {d : ℕ}
    (μ : Fin (d + 1) → Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ a i, IsFiniteMeasure (μ a i)] (hcompat : CompatibleMassFamilies μ)
    (a c : Fin (d + 1)) (hac : a ≠ c) : ∃ i, 0 < (μ a i).real univ := by
  have hd : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    subst d
    exact hac (Fin.ext (by omega))
  by_contra h
  push Not at h
  have hzero : ∀ i, (μ a i).real univ = 0 := fun i =>
    le_antisymm (h i) measureReal_nonneg
  let z : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hz : z ≠ 0 := by simp [z]
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => centeredMass (μ c i) z 0) Finset.univ_nonempty
  apply hcompat z hz 0 a c hac i
  · have hmass : ∀ j, centeredMass (μ a j) z 0 = 0 := fun j => by
      have hu := measureReal_mono (μ := μ a j) (subset_univ (upperHalf z 0))
      have hn : 0 ≤ (μ a j).real (upperHalf z 0) := measureReal_nonneg
      rw [hzero j] at hu
      simp only [centeredMass, hzero j]
      linarith
    intro j
    simp [hmass]
  · intro j
    exact hi j (Finset.mem_univ j)

private theorem rowsICF_halfDiff {d : ℕ}
    (μ : Fin (d + 1) → Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ a i, IsFiniteMeasure (μ a i)] (hμ : ∀ a i, NullHyperplanes (μ a i))
    (hcompat : CompatibleMassFamilies μ) (u : Sphere d) :
    RowsICF (fun a i => halfDiff (μ a i) (sphereNormal u) (sphereOffset u)) := by
  intro a c hac i ha hc
  dsimp only at ha hc ⊢
  by_cases hz : sphereNormal u = 0
  · have hb := sphereOffset_ne_zero_of_sphereNormal_eq_zero hz
    obtain ⟨j, hj⟩ := exists_pos_total_of_compatible μ hcompat a c hac
    obtain ⟨k, hk⟩ := exists_pos_total_of_compatible μ hcompat c a hac.symm
    have hai := ha j
    have hci := hc k
    rw [hz] at hai hci ⊢
    rcases hb.lt_or_gt with hb | hb
    · rw [halfDiff_zero_of_neg _ hb, halfDiff_zero_of_neg _ hb] at hai hci ⊢
      simp only [abs_of_nonneg measureReal_nonneg] at hai hci
      exact mul_pos (hj.trans_le hai) (hk.trans_le hci)
    · rw [halfDiff_zero_of_pos _ hb, halfDiff_zero_of_pos _ hb] at hai hci ⊢
      simp only [abs_neg, abs_of_nonneg measureReal_nonneg] at hai hci
      exact mul_pos_of_neg_of_neg (neg_lt_zero.2 (hj.trans_le hai))
        (neg_lt_zero.2 (hk.trans_le hci))
  · have hconvert : ∀ a i,
        halfDiff (μ a i) (sphereNormal u) (sphereOffset u) =
          2 * centeredMass (μ a i) (sphereNormal u) (sphereOffset u) :=
      fun a i => halfDiff_eq_twice_centered (hμ a i) (Or.inl hz)
    have hmax : ∀ a i,
        0 ≤ halfDiff (μ a i) (sphereNormal u) (sphereOffset u) →
        (∀ j, |halfDiff (μ a j) (sphereNormal u) (sphereOffset u)| ≤
          |halfDiff (μ a i) (sphereNormal u) (sphereOffset u)|) →
        Maximizes (μ a) (sphereNormal u) (sphereOffset u) i := by
      intro a i hpos hmax j
      have h := (le_abs_self _).trans (hmax j)
      rw [abs_of_nonneg hpos, hconvert a j, hconvert a i] at h
      linarith
    have hmin : ∀ a i,
        halfDiff (μ a i) (sphereNormal u) (sphereOffset u) ≤ 0 →
        (∀ j, |halfDiff (μ a j) (sphereNormal u) (sphereOffset u)| ≤
          |halfDiff (μ a i) (sphereNormal u) (sphereOffset u)|) →
        Minimizes (μ a) (sphereNormal u) (sphereOffset u) i := by
      intro a i hneg hmax j
      have h₁ := hmax j
      have h₂ := neg_abs_le (halfDiff (μ a j) (sphereNormal u) (sphereOffset u))
      rw [abs_of_nonpos hneg, hconvert a i, hconvert a j] at h₁
      rw [hconvert a j] at h₂
      linarith
    by_contra hpos
    have hprod := le_of_not_gt hpos
    rcases mul_nonpos_iff.1 hprod with h | h
    · exact hcompat _ hz _ a c hac i (hmax a i h.1 ha) (hmin c i h.2 hc)
    · exact hcompat _ hz _ c a hac.symm i (hmax c i h.2 hc) (hmin a i h.1 ha)

/-- Theorem 5.2 of arXiv:2309.14539: compatible ordered families have a sphere
parameter and a permutation selecting a maximizing measure from every row. -/
theorem theorem_5_2 {d : ℕ}
    (μ : Fin (d + 1) → Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ a i, IsFiniteMeasure (μ a i)] (hμ : ∀ a i, NullHyperplanes (μ a i))
    (hcompat : CompatibleMassFamilies μ) :
    ∃ u : Sphere d, ∃ π : Equiv.Perm (Fin (d + 1)), ∀ i,
      Maximizes (μ (π i)) (sphereNormal u) (sphereOffset u) i := by
  let f : C(Sphere d, Fin (d + 1) → Fin (d + 1) → ℝ) :=
    ⟨fun u a i => halfDiff (μ a i) (sphereNormal u) (sphereOffset u),
      continuous_pi fun a => continuous_pi fun i => continuous_halfDiff (hμ a i)⟩
  obtain ⟨u, hu⟩ := theorem_1_1 f (fun u => by ext a i; simp [f])
  rcases hu with hu | ⟨π, hπ⟩
  · exact False.elim (hu (rowsICF_halfDiff μ hμ hcompat u))
  · refine ⟨u, π, fun i j => ?_⟩
    have hi := hπ i
    have h := (le_abs_self (f u (π i) j)).trans (hi.2 j)
    rw [abs_of_nonneg hi.1] at h
    have hnonzero : sphereNormal u ≠ 0 ∨ sphereOffset u ≠ 0 := by
      by_cases hz : sphereNormal u = 0
      · exact Or.inr (sphereOffset_ne_zero_of_sphereNormal_eq_zero hz)
      · exact Or.inl hz
    change halfDiff (μ (π i) j) (sphereNormal u) (sphereOffset u) ≤
      halfDiff (μ (π i) i) (sphereNormal u) (sphereOffset u) at h
    rw [halfDiff_eq_twice_centered (hμ (π i) j) hnonzero,
      halfDiff_eq_twice_centered (hμ (π i) i) hnonzero] at h
    change 2 * centeredMass (μ (π i) j) (sphereNormal u) (sphereOffset u) ≤
      2 * centeredMass (μ (π i) i) (sphereNormal u) (sphereOffset u) at h
    change centeredMass (μ (π i) j) (sphereNormal u) (sphereOffset u) ≤ _
    linarith [h]

/-- Theorem 5.2 of arXiv:2309.14539 for bounded supports, with an affine hyperplane. -/
theorem theorem_5_2_of_bounded {d : ℕ} (hd : 0 < d)
    (μ : Fin (d + 1) → Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ a i, IsFiniteMeasure (μ a i)] (hμ : ∀ a i, NullHyperplanes (μ a i))
    (hcompat : CompatibleMassFamilies μ)
    (hbounded : ∀ a i, Bornology.IsBounded (μ a i).support) :
    ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ∃ b : ℝ,
      ∃ π : Equiv.Perm (Fin (d + 1)), ∀ i, Maximizes (μ (π i)) z b i := by
  obtain ⟨u, π, hπ⟩ := theorem_5_2 μ hμ hcompat
  obtain ⟨z, hz, b, hb⟩ := exists_hyperplane_ae_eq (μ := fun p => μ p.1 p.2)
    hd (fun p : Fin (d + 1) × Fin (d + 1) => hbounded p.1 p.2) u
  refine ⟨z, hz, b, π, fun i j => ?_⟩
  have h := hπ i j
  unfold centeredMass at h ⊢
  rw [measureReal_congr (hb (π i, j)).1, measureReal_congr (hb (π i, i)).1]
  exact h

end ColorfulBU
