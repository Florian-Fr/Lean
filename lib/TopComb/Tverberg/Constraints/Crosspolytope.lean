module

public import PaperLib.Combinatorics.Configuration.BorsukUlam
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Tactic

@[expose] public section

/-!
# Borsuk–Ulam on the boundary of a crosspolytope

Radial normalization transfers the proved cube-boundary Borsuk–Ulam theorem
to the boundary defined by the sum of absolute coordinates.
-/

noncomputable section

open Set
open scoped BigOperators

namespace TopComb

/-- The boundary of the `(d + 1)`-dimensional crosspolytope. -/
def CrosspolytopeBoundary (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | ∑ i, |x i| = 1}

private abbrev CubeBoundary (d : ℕ) := {x : Fin (d + 1) → ℝ // ‖x‖ = 1}

private theorem abs_sum_pos {d : ℕ} {x : Fin (d + 1) → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, |x i| := by
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  intro h
  apply hx
  ext i
  have hi : |x i| ≤ 0 := by
    have hs : |x i| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    simpa only [← h] using hs
  exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))

private def cubeToCrosspolytope (d : ℕ) :
    C(CubeBoundary d, CrosspolytopeBoundary d) := by
  have hxne (x : CubeBoundary d) : x.val ≠ 0 := by
    intro h
    simpa [h] using x.property
  have hspos (x : CubeBoundary d) : 0 < ∑ i, |x.val i| := abs_sum_pos (hxne x)
  refine ⟨fun x => ⟨fun i => x.val i / (∑ j, |x.val j|), ?_⟩, ?_⟩
  · change ∑ i, |x.val i / (∑ j, |x.val j|)| = 1
    simp only [abs_div, abs_of_pos (hspos x), ← Finset.sum_div]
    exact div_self (ne_of_gt (hspos x))
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.div
    · exact (continuous_apply i).comp continuous_subtype_val
    · apply continuous_finsetSum
      intro j _
      exact ((continuous_apply j).comp continuous_subtype_val).abs
    · exact fun x => ne_of_gt (hspos x)

private theorem cubeToCrosspolytope_neg {d : ℕ} (x : CubeBoundary d)
    (hn : ‖-x.val‖ = 1) :
    (cubeToCrosspolytope d ⟨-x.val, hn⟩).val = -(cubeToCrosspolytope d x).val := by
  ext i
  simp [cubeToCrosspolytope, neg_div]

/-- Borsuk–Ulam for the boundary of a crosspolytope, represented by its
actual `ℓ¹` equation. No continuity away from the boundary is required. -/
theorem borsuk_ulam_crosspolytope {d : ℕ}
    (f : (Fin (d + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (CrosspolytopeBoundary d)) :
    ∃ x, (∑ i, |x i| = 1) ∧ f x = f (-x) := by
  let fB : C(CrosspolytopeBoundary d, Fin d → ℝ) := ⟨fun x => f x.val, hf.domRestrict⟩
  let negB : C(CrosspolytopeBoundary d, CrosspolytopeBoundary d) :=
    ⟨fun x => ⟨-x.val, by simpa [CrosspolytopeBoundary] using x.property⟩,
      by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.neg⟩
  let F : C(CubeBoundary d, Fin d → ℝ) :=
    fB.comp (cubeToCrosspolytope d) - fB.comp (negB.comp (cubeToCrosspolytope d))
  obtain ⟨g, hg⟩ := F.exists_restrict_eq (isClosed_eq continuous_norm continuous_const)
  have heq (x : Fin (d + 1) → ℝ) (hx : ‖x‖ = 1) : g x = F ⟨x, hx⟩ :=
    DFunLike.congr_fun hg ⟨x, hx⟩
  obtain ⟨x, hx, hzero⟩ := PaperLib.Configuration.borsuk_ulam g.continuous (by
    intro x hx
    have hn : ‖-x‖ = 1 := by simpa using hx
    rw [heq _ hn, heq _ hx]
    change f (cubeToCrosspolytope d ⟨-x, hn⟩).val -
        f (-(cubeToCrosspolytope d ⟨-x, hn⟩).val) =
      -(f (cubeToCrosspolytope d ⟨x, hx⟩).val -
        f (-(cubeToCrosspolytope d ⟨x, hx⟩).val))
    rw [cubeToCrosspolytope_neg ⟨x, hx⟩ hn, neg_neg, neg_sub])
  refine ⟨(cubeToCrosspolytope d ⟨x, hx⟩).val,
    (cubeToCrosspolytope d ⟨x, hx⟩).property, ?_⟩
  have hz := (heq x hx).symm.trans hzero
  exact sub_eq_zero.mp hz

end TopComb
