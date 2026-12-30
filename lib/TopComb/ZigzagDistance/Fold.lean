module

public import TopComb.ZigzagDistance.Endpoints

/-!
# Folded extended-persistence coordinates

Time beyond the transition value `R` represents superlevel sets in reverse.
Converting a bar to the ordered pair of the two original function values
is nonexpansive for bottleneck distance, including the case when the two
coordinates become equal.
-/

@[expose] public section

noncomputable section

open Set TopComb.PersistenceModules
open scoped Classical NNReal ENNReal

namespace TopComb.ZigzagDistance

namespace Point

/-- Convert increasing time to the original function value. -/
def height (R t : ℝ) := min t (2 * R - t)

theorem height_cost (R s t : ℝ) : |height R s - height R t| ≤ |s - t| := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [show 2 * R - s - (2 * R - t) = t - s by linarith, abs_sub_comm t s, max_self]

variable (p q : Point)

/-- Fold and order the endpoint coordinates. -/
def fold (R : ℝ) : Point where
  birth := min (height R p.birth) (height R p.death)
  death := max (height R p.birth) (height R p.death)
  ordered := min_le_max

theorem fold_cost (R : ℝ) : (p.fold R).cost (q.fold R) ≤ p.cost q := by
  have h := max_le_max (height_cost R p.birth q.birth) (height_cost R p.death q.death)
  exact max_le ((abs_min_sub_min_le_max _ _ _ _).trans h)
    ((abs_max_sub_max_le_max _ _ _ _).trans h)

theorem fold_diagonal (R : ℝ) : (p.fold R).diagonal ≤ p.diagonal := by
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have h := height_cost R p.death p.birth
  rw [abs_of_nonneg (sub_nonneg.mpr p.ordered)] at h
  unfold fold
  dsimp only
  rcases le_total (height R p.birth) (height R p.death) with hx | hx
  · rw [max_eq_right hx, min_eq_left hx]
    exact (le_abs_self _).trans h
  rw [max_eq_left hx, min_eq_right hx, ← abs_of_nonneg (sub_nonneg.mpr hx), abs_sub_comm]
  exact h

theorem diagonal_of_cost {δ : ℝ} (h : p.cost q ≤ δ) (he : q.birth = q.death) :
    p.diagonal ≤ δ := by
  have hc := p.diagonal_min q.birth
  rw [cost, ← he] at h
  exact hc.trans h

theorem cost_symm : p.cost q = q.cost p := by
  simp only [cost, abs_sub_comm p.birth q.birth, abs_sub_comm p.death q.death]

theorem survives_univ : (p.bar ∩ Set.univ).Nonempty ↔ p.birth < p.death := by
  simp [bar]

end Point

variable {A B : Type*} {X : A → Point} {Y : B → Point} {δ : ℝ} {m : A ≃. B}

/-- A matching by endpoint cost, allowing diagonal points. -/
theorem matching_of_cost (hδ : 0 ≤ δ)
    (he : ∀ a b, b ∈ m a → (X a).cost (Y b) ≤ δ)
    (hx : ∀ a, (∀ b, b ∉ m a) → (X a).diagonal ≤ δ)
    (hy : ∀ b, (∀ a, b ∉ m a) → (Y b).diagonal ≤ δ) :
    IsBarMatching δ (fun a => (X a).bar) (fun b => (Y b).bar)
      (trim (fun a => (X a).bar) (fun b => (Y b).bar) Set.univ m) where
  isClose {a b} hab := by
    obtain ⟨h, ha, hb⟩ := mem_trim.mp hab
    exact ((X a).close_iff (Y b) ((X a).survives_univ.mp ha)
      ((Y b).survives_univ.mp hb) _).mpr (he a b h)
  isShort_left a hn := by
    rw [Point.short_iff _ hδ]
    by_cases hm : ∃ b, b ∈ m a
    · obtain ⟨b, h⟩ := hm
      rcases (X a).ordered.eq_or_lt with ha | ha
      · simpa [Point.diagonal, ha] using hδ
      apply (X a).diagonal_of_cost (Y b) (he a b h)
      exact (Y b).ordered.eq_or_lt.resolve_right (fun hb =>
        hn b (mem_trim.mpr ⟨h, (X a).survives_univ.mpr ha, (Y b).survives_univ.mpr hb⟩))
    exact hx a (not_exists.mp hm)
  isShort_right b hn := by
    rw [Point.short_iff _ hδ]
    by_cases hm : ∃ a, b ∈ m a
    · obtain ⟨a, h⟩ := hm
      rcases (Y b).ordered.eq_or_lt with hb | hb
      · simpa [Point.diagonal, hb] using hδ
      apply (Y b).diagonal_of_cost (X a) ((Y b).cost_symm (X a) ▸ he a b h)
      exact (X a).ordered.eq_or_lt.resolve_right (fun ha =>
        hn a (mem_trim.mpr ⟨h, (X a).survives_univ.mpr ha, (Y b).survives_univ.mpr hb⟩))
    exact hy b (not_exists.mp hm)

/-- A matching of increasing-time bars gives a matching of the folded points. -/
theorem distance_fold_le {δ : ℝ≥0} (R : ℝ)
    (hx : ∀ a, (X a).birth < (X a).death) (hy : ∀ b, (Y b).birth < (Y b).death)
    (hm : IsBarMatching δ (fun a => (X a).bar) (fun b => (Y b).bar) m) :
    distance (fun a => (X a).fold R) (fun b => (Y b).fold R) ≤ δ := by
  refine bottleneckDist_le (matching_of_cost (m := m) δ.2 ?_ ?_ ?_)
  · intro a b h
    exact ((X a).fold_cost (Y b) R).trans
      (((X a).close_iff (Y b) (hx a) (hy b) _).mp (hm.isClose h))
  · intro a h
    exact ((X a).fold_diagonal R).trans (((X a).short_iff δ.2).mp (hm.isShort_left a h))
  · intro b h
    exact ((Y b).fold_diagonal R).trans (((Y b).short_iff δ.2).mp (hm.isShort_right b h))

end TopComb.ZigzagDistance
