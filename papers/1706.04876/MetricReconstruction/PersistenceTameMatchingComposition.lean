module

public import MetricReconstruction.PersistenceTameMatchingLimit

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Composition and approximation of persistence matchings

Composing two partial matchings adds their shift bounds. The resulting
triangle inequality passes a uniform bound on pairs of approximations to
the limits of the bar families.
-/

noncomputable section

open scoped NNReal ENNReal

namespace MetricReconstruction

theorem PersistenceBar.CanMatchAt.trans {a b c : PersistenceBar} {δ ε : ℝ≥0}
    (h : a.CanMatchAt b δ) (g : b.CanMatchAt c ε) : a.CanMatchAt c (δ + ε) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc
      a.birth ≤ b.birth + δ := h.1.1
      _ ≤ (c.birth + ε) + δ := add_le_add g.1.1 le_rfl
      _ = c.birth + (δ + ε) := by ac_rfl
  · calc
      c.birth ≤ b.birth + ε := g.1.2
      _ ≤ (a.birth + δ) + ε := add_le_add h.1.2 le_rfl
      _ = a.birth + (δ + ε) := by ac_rfl
  · calc
      a.death ≤ b.death + δ := h.2.1
      _ ≤ (c.death + ε) + δ := add_le_add g.2.1 le_rfl
      _ = c.death + ((δ + ε : ℝ≥0) : ℝ≥0∞) := by simp only [ENNReal.coe_add]; ac_rfl
  · calc
      c.death ≤ b.death + ε := g.2.2
      _ ≤ (a.death + δ) + ε := add_le_add h.2.2 le_rfl
      _ = a.death + ((δ + ε : ℝ≥0) : ℝ≥0∞) := by simp only [ENNReal.coe_add]; ac_rfl

private theorem death_le_diagonal_bound_of_canMatchAt {a b : PersistenceBar} {δ ε : ℝ≥0}
    (h : a.CanMatchAt b δ) (hb : b.death ≤ ((b.birth + (ε + ε) : ℝ≥0) : ℝ≥0∞)) :
    a.death ≤ ((a.birth + ((δ + ε) + (δ + ε)) : ℝ≥0) : ℝ≥0∞) := by
  calc
    a.death ≤ b.death + δ := h.2.1
    _ ≤ ((b.birth + (ε + ε) : ℝ≥0) : ℝ≥0∞) + δ := add_le_add hb le_rfl
    _ ≤ (((a.birth + δ) + (ε + ε) : ℝ≥0) : ℝ≥0∞) + δ :=
      add_le_add (ENNReal.coe_le_coe.mpr (add_le_add h.1.2 le_rfl)) le_rfl
    _ = _ := by simp only [ENNReal.coe_add]; ac_rfl

/-- Relational composition of partial matchings with additive cost bound. -/
def PersistencePartialMatching.trans {A B C : Type*} {barsA : A → PersistenceBar}
    {barsB : B → PersistenceBar} {barsC : C → PersistenceBar} {δ ε : ℝ≥0}
    (m : PersistencePartialMatching barsA barsB δ) (n : PersistencePartialMatching barsB barsC ε) :
    PersistencePartialMatching barsA barsC (δ + ε) where
  pairs a c := ∃ b, m.pairs a b ∧ n.pairs b c
  leftUnique := by
    rintro a a' c ⟨b, hab, hbc⟩ ⟨b', hab', hbc'⟩
    exact m.leftUnique hab (n.leftUnique hbc' hbc ▸ hab')
  rightUnique := by
    rintro a c c' ⟨b, hab, hbc⟩ ⟨b', hab', hbc'⟩
    exact n.rightUnique hbc (m.rightUnique hab' hab ▸ hbc')
  birthBounds := by
    rintro a c ⟨b, hab, hbc⟩
    exact (PersistenceBar.CanMatchAt.trans ⟨m.birthBounds hab, m.deathBounds hab⟩
      ⟨n.birthBounds hbc, n.deathBounds hbc⟩).1
  deathBounds := by
    rintro a c ⟨b, hab, hbc⟩
    exact (PersistenceBar.CanMatchAt.trans ⟨m.birthBounds hab, m.deathBounds hab⟩
      ⟨n.birthBounds hbc, n.deathBounds hbc⟩).2
  leftDiagonal a h := by
    by_cases hm : ∃ b, m.pairs a b
    · obtain ⟨b, hab⟩ := hm
      have hbn : ¬ ∃ c, n.pairs b c := fun ⟨c, hbc⟩ => h ⟨c, b, hab, hbc⟩
      exact death_le_diagonal_bound_of_canMatchAt ⟨m.birthBounds hab, m.deathBounds hab⟩
        (n.leftDiagonal b hbn)
    · exact (m.mono (le_add_right le_rfl)).leftDiagonal a hm
  rightDiagonal c h := by
    by_cases hn : ∃ b, n.pairs b c
    · obtain ⟨b, hbc⟩ := hn
      have hbm : ¬ ∃ a, m.pairs a b := fun ⟨a, hab⟩ => h ⟨a, b, hab, hbc⟩
      have hh := death_le_diagonal_bound_of_canMatchAt
        ⟨(n.birthBounds hbc).symm, (n.deathBounds hbc).symm⟩ (m.rightDiagonal b hbm)
      rwa [add_comm ε δ] at hh
    · exact (n.mono (le_add_left le_rfl)).rightDiagonal c hn

/-- The bottleneck distance satisfies the triangle inequality for arbitrary label families. -/
theorem persistenceBottleneckDistance_triangle {A B C : Type*} (barsA : A → PersistenceBar)
    (barsB : B → PersistenceBar) (barsC : C → PersistenceBar) :
    persistenceBottleneckDistance barsA barsC ≤
      persistenceBottleneckDistance barsA barsB + persistenceBottleneckDistance barsB barsC := by
  change _ ≤ (⨅ δ : ℝ≥0, ⨅ _ : Nonempty (PersistencePartialMatching barsA barsB δ), (δ : ℝ≥0∞)) +
    (⨅ ε : ℝ≥0, ⨅ _ : Nonempty (PersistencePartialMatching barsB barsC ε), (ε : ℝ≥0∞))
  apply ENNReal.le_iInf₂_add_iInf₂
  rintro δ ⟨m⟩ ε ⟨n⟩
  rw [← ENNReal.coe_add]
  exact persistenceBottleneckDistance_le_of_matching (m.trans n)

/-- If bar families admit arbitrarily close pairs of approximations whose
bottleneck cost is bounded by `d` plus their approximation errors, then the
original bottleneck distance is at most `d`. -/
theorem persistenceBottleneckDistance_le_of_approximations {A B : Type*}
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar) (d : ℝ≥0∞)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ (I J : Type) (barsI : I → PersistenceBar) (barsJ : J → PersistenceBar),
      persistenceBottleneckDistance barsA barsI ≤ (ε : ℝ≥0∞) ∧
      persistenceBottleneckDistance barsJ barsB ≤ (ε : ℝ≥0∞) ∧
      persistenceBottleneckDistance barsI barsJ ≤ (ε : ℝ≥0∞) + d + ε) :
    persistenceBottleneckDistance barsA barsB ≤ d := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  let ε := η / 4
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨I, J, barsI, barsJ, hAI, hJB, hIJ⟩ := h ε hε
  have hsum : ε + ε + (ε + ε) = η := by dsimp [ε]; ring
  calc
    _ ≤ persistenceBottleneckDistance barsA barsI + persistenceBottleneckDistance barsI barsB :=
      persistenceBottleneckDistance_triangle barsA barsI barsB
    _ ≤ (ε : ℝ≥0∞) + (persistenceBottleneckDistance barsI barsJ +
        persistenceBottleneckDistance barsJ barsB) :=
      add_le_add hAI (persistenceBottleneckDistance_triangle barsI barsJ barsB)
    _ ≤ (ε : ℝ≥0∞) + (((ε : ℝ≥0∞) + d + ε) + ε) := add_le_add le_rfl (add_le_add hIJ hJB)
    _ = d + ((ε + ε + (ε + ε) : ℝ≥0) : ℝ≥0∞) := by simp only [ENNReal.coe_add]; ac_rfl
    _ = d + η := by rw [hsum]

end MetricReconstruction
