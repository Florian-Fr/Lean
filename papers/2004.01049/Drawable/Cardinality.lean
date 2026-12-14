module

public import Drawable.Convex
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.MeasurableSpace.Card

/-! # Cardinalities of drawable families

Corollary 2.3 of arXiv:2004.01049 and the cardinality comparison used in Theorem 1.3.
Arbitrary subsets of the unit circle give distinct convex sets between the open and closed disks.
-/

@[expose] public section

noncomputable section

open Set Metric Cardinal
open scoped Cardinal Topology

namespace Drawable

theorem cardinal_plane : #P = 𝔠 := by
  calc
    #P = #(Fin 2 → ℝ) := mk_congr (WithLp.equiv 2 _)
    _ = #(ℝ × ℝ) := mk_congr (finTwoArrowEquiv ℝ)
    _ = 𝔠 := by simp [mk_real]

theorem cardinal_sets_plane : #(Set P) = 2 ^ 𝔠 := by
  rw [mk_set, cardinal_plane]

private theorem cardinal_unitCircle : #(sphere (0 : P) 1) = 𝔠 := by
  apply le_antisymm ((mk_set_le _).trans_eq cardinal_plane)
  let f : Ioo (-1 : ℝ) 1 → sphere (0 : P) 1 := fun t =>
    ⟨pt t (Real.sqrt (1 - (t : ℝ) ^ 2)), by
      rw [mem_sphere, dist_zero_right]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [pt_zero, pt_one]
      rw [Real.sq_sqrt (by nlinarith [t.property.1, t.property.2])]
      ring⟩
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    have h0 := congrArg (fun x : sphere (0 : P) 1 => x.val 0) h
    simpa [f] using h0
  calc
    𝔠 = #(Ioo (-1 : ℝ) 1) := (mk_Ioo_real (by norm_num)).symm
    _ ≤ #(sphere (0 : P) 1) := mk_le_of_injective hf

private def diskWith (U : Set (sphere (0 : P) 1)) : Set P :=
  ball 0 1 ∪ Subtype.val '' U

private theorem diskWith_subset (U : Set (sphere (0 : P) 1)) :
    diskWith U ⊆ closedBall (0 : P) 1 := by
  rintro x (hx | ⟨y, _, rfl⟩)
  · exact ball_subset_closedBall hx
  · exact sphere_subset_closedBall y.property

private theorem convex_diskWith (U : Set (sphere (0 : P) 1)) : Convex ℝ (diskWith U) := by
  apply convex_iff_pairwise_pos.mpr
  intro x hx y hy hxy a b ha hb hab
  have hmem := strictConvex_closedBall ℝ (0 : P) 1
    (diskWith_subset U hx) (diskWith_subset U hy) hxy ha hb hab
  rw [interior_closedBall (0 : P) one_ne_zero] at hmem
  exact Or.inl hmem

private theorem sphere_mem_diskWith (U : Set (sphere (0 : P) 1))
    (x : sphere (0 : P) 1) : x.val ∈ diskWith U ↔ x ∈ U := by
  constructor
  · rintro (hx | ⟨y, hy, hyx⟩)
    · have hdist := x.property
      rw [mem_sphere] at hdist
      rw [mem_ball, hdist] at hx
      exact (lt_irrefl _ hx).elim
    · exact (Subtype.ext hyx : y = x) ▸ hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

/-- The cardinality of convex planar sets used in Corollary 2.3 of arXiv:2004.01049. -/
theorem cardinal_convex : #{C : Set P // Convex ℝ C} = 2 ^ 𝔠 := by
  apply le_antisymm ((mk_subtype_le _).trans_eq cardinal_sets_plane)
  let f : Set (sphere (0 : P) 1) → {C : Set P // Convex ℝ C} :=
    fun U => ⟨diskWith U, convex_diskWith U⟩
  have hf : Function.Injective f := by
    intro U V h
    ext x
    have heq : diskWith U = diskWith V := congrArg Subtype.val h
    rw [← sphere_mem_diskWith U x, heq, sphere_mem_diskWith V x]
  simpa [mk_set, cardinal_unitCircle] using mk_le_of_injective hf

/-- The Borel bound in Corollary 2.3 of arXiv:2004.01049. -/
theorem cardinal_drawable_le_continuum : #{D : Set P // Drawable D} ≤ 𝔠 := by
  apply (mk_subtype_le_of_subset (fun {_} h => theorem_2_2 h)).trans
  rw [(inferInstance : BorelSpace P).measurable_eq,
    (TopologicalSpace.isBasis_countableBasis P).borel_eq_generateFrom]
  apply MeasurableSpace.cardinal_measurableSet_le_continuum
  exact (TopologicalSpace.countable_countableBasis P).le_aleph0.trans aleph0_le_continuum

/-- Corollary 2.3 of arXiv:2004.01049: there are fewer drawable sets than convex sets. -/
theorem corollary_2_3 : #{D : Set P // Drawable D} < #{C : Set P // Convex ℝ C} := by
  rw [cardinal_convex]
  exact cardinal_drawable_le_continuum.trans_lt (cantor 𝔠)

/-- The cardinality of closed-disk drawable sets in Theorem 1.3 of arXiv:2004.01049. -/
theorem cardinal_drawableLe : #{D : Set P // DrawableLe D} = 2 ^ 𝔠 := by
  apply le_antisymm ((mk_subtype_le _).trans_eq cardinal_sets_plane)
  rw [← cardinal_convex]
  exact mk_subtype_le_of_subset (fun {_} h => theorem_2_4 h)

end Drawable
