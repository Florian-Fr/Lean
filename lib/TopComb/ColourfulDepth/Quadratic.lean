module

public import TopComb.ColourfulDepth.Simplices

/-!
# A quadratic lower bound for colourful simplicial depth

T. Stephen and H. Thomas, arXiv:math/0512400. Translation reduces the problem
to the origin. The sharp bound of P. Sarrabezolles, arXiv:1402.3413, then
implies the quadratic estimate.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function Subdivisions
open scoped Classical

variable {d : ℕ} {F : Points d} {p : Point d}

/-- The number of full colourful choices whose closed simplex contains `p`. -/
def depthAt (F : Points d) (p : Point d) : ℕ :=
  (univ.filter fun x => p ∈ convexHull ℝ (Set.range (rainbow F x))).card

/-- Intersection of the `d+1` colour hulls. -/
def core (F : Points d) : Set (Point d) :=
  {p | ∀ i, p ∈ convexHull ℝ (Set.range (F i))}

theorem hit_translate (p : Point d) (a : Row d) :
    Hit (fun j => a j - p) ↔ p ∈ convexHull ℝ (Set.range a) := by
  rw [Hit, mem_convexHull_range_iff, mem_convexHull_range_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, hw.nonneg, hw.sum_eq, ?_⟩
    simpa only [smul_sub, sum_sub_distrib, ← sum_smul, hw.sum_eq, one_smul,
      sub_eq_zero] using hw.sum_smul
  rintro ⟨w, hw⟩
  refine ⟨w, hw.nonneg, hw.sum_eq, ?_⟩
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw.sum_eq, one_smul, hw.sum_smul, sub_self]

theorem depthAt_translate (F : Points d) (p : Point d) :
    depthAt F p = fullDepth (fun i j => F i j - p) := by
  apply congrArg Finset.card
  ext x
  rw [mem_filter, mem_system, and_iff_right (mem_univ _)]
  exact (hit_translate p (rainbow F x)).symm

private theorem dim_zero (F : Points 0) (p : Point 0) : depthAt F p = 1 := by
  have hh (x : Tuple 1) : p ∈ convexHull ℝ (Set.range (rainbow F x)) :=
    subset_convexHull ℝ _ ⟨0, Subsingleton.elim _ _⟩
  simp [depthAt, hh, Tuple]

theorem sharp_lower_at (h : p ∈ core F) : d^2 + 1 ≤ depthAt F p := by
  cases d with
  | zero => simp [dim_zero]
  | succ d =>
    rw [depthAt_translate]
    exact lower (by omega) fun i => (hit_translate p (F i)).mpr (h i)

private theorem compare (d : ℕ) : (d+2)^2 / 4 ≤ d^2 + 1 := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide)]
  zify
  nlinarith [sq_nonneg (3 * (d:ℤ) - 2)]

/-- Theorem 1 of arXiv:math/0512400, at every point of the core. -/
theorem quadratic_lower (h : p ∈ core F) : (d+2)^2 / 4 ≤ depthAt F p :=
  (compare d).trans (sharp_lower_at h)

/-- Minimum in equation (1) of arXiv:math/0512400. -/
def minimumDepth (d : ℕ) : ℕ :=
  sInf {m | ∃ F : Points d, (∀ i, Injective (F i)) ∧ ∃ p ∈ core F, depthAt F p = m}

/-- Theorem 1 of arXiv:math/0512400, stated for the minimum over all configurations. -/
theorem quadratic_minimum (d : ℕ) : (d+2)^2 / 4 ≤ minimumDepth d := by
  apply le_csInf
  · cases d with
    | zero =>
      exact ⟨_, 0, fun _ i j _ => Fin.ext (by unfold Idx at i j; omega), 0, fun _ =>
        subset_convexHull ℝ _ ⟨0, rfl⟩, rfl⟩
    | succ d =>
      obtain ⟨F, hi, h, _⟩ := (least_depth (d := d+1) (by omega)).1.1
      exact ⟨_, F, hi, 0, h, rfl⟩
  rintro _ ⟨F, _, p, hp, rfl⟩
  exact quadratic_lower hp

end TopComb.ColourfulDepth
