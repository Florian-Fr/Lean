module

public import TopComb.ColourfulDepth.Depth
public import Mathlib.Data.Fintype.Option

/-!
# Sharpness of the colourful depth bound

Use `d` colour classes on the coordinate axes. In each class there is one positive
point and `d` copies of a negative point. The remaining class is a simplex, with one
vertex in the negative orthant and the other vertices having one positive coordinate
each. The construction is perturbed to remove coincidences.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function Subdivisions
open scoped Classical

variable {d : ℕ}

/-- One exceptional value `d`, with all remaining values equal to `-1`. -/
def entry (b j : Idx d) : ℝ := (if j = b then (d : ℝ) + 1 else 0) - 1

/-- The configuration supported on coordinate axes and one simplex. -/
def axes (d : ℕ) : Points d :=
  Fin.cases (fun j k => entry k.succ j)
    (fun i j k => if i = k then entry 0 j else 0)

theorem sum_axes (i : Idx d) : ∑ j, axes d i j = 0 := by
  have he (b : Idx d) : ∑ j, entry b j = 0 := by
    simp [entry, sum_sub_distrib, Idx]
  funext k
  rw [Finset.sum_apply]
  cases i using Fin.cases with
  | zero => exact he k.succ
  | succ i =>
    by_cases hi : i = k
    · simp [axes, hi, he]
    simp [axes, hi]

theorem hit_axes (i : Idx d) : Hit (axes d i) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  refine mem_convexHull_range_iff.mpr
    ⟨fun _ => ((d : ℝ)+1)⁻¹, fun _ => by positivity, ?_, ?_⟩
  · simp [Idx, hd]
  rw [← smul_sum, sum_axes, smul_zero]

theorem signs (hd : 1 ≤ d) {x : Tuple (d+1)} (hx : Hit (rainbow (axes d) x)) :
    ∀ k : Fin d, x k.succ ≠ 0 ↔ x 0 = k.succ := by
  obtain ⟨s, hs⟩ := mem_convexHull_range_iff.mp hx
  have h (k : Fin d) : s 0 * entry k.succ (x 0) + s k.succ * entry 0 (x k.succ) = 0 := by
    have he := congrFun hs.sum_smul k
    rw [Fin.sum_univ_succ] at he
    simpa [rainbow, axes, Finset.sum_apply, mul_ite] using he
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < s 0 := by
    refine lt_of_le_of_ne (hs.nonneg 0) fun h0 => ?_
    have hz : s = 0 := by
      funext i
      cases i using Fin.cases with
      | zero => exact h0.symm
      | succ k =>
        specialize h k
        rw [← h0, zero_mul, zero_add] at h
        apply (mul_eq_zero.mp h).resolve_right
        by_cases he : x k.succ = 0
        · simpa [entry, he] using hd'.ne'
        simp [entry, he]
    have := hs.sum_eq
    simp [hz] at this
  intro k
  specialize h k
  have hn := hs.nonneg k.succ
  by_cases hi : x 0 = k.succ <;> by_cases hj : x k.succ = 0 <;>
    simp [entry, hi, hj] at h ⊢
  · nlinarith
  · linarith

/-- The all-zero choice or a pair of exceptional labels. -/
def candidate (d : ℕ) : Option (Fin d × Fin d) → Tuple (d+1)
  | none => fun _ => 0
  | some (i,j) => Fin.cases i.succ (fun k => if k = i then j.succ else 0)

theorem upper_axes (hd : 1 ≤ d) : fullDepth (axes d) ≤ d^2 + 1 := by
  have hs : edges (system (axes d)) ⊆ univ.image (candidate d) := by
    intro x hx
    have he := signs hd (mem_system.mp hx)
    cases hx0 : x 0 using Fin.cases with
    | zero =>
      refine mem_image.mpr ⟨none, mem_univ _, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact hx0.symm
      | succ k => exact (not_ne_iff.mp fun hn => (Fin.succ_ne_zero k)
          (((he k).mp hn).symm.trans hx0)).symm
    | succ i =>
      have hn := (he i).mpr hx0
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hn
      refine mem_image.mpr ⟨some (i,j), mem_univ _, ?_⟩
      funext l
      cases l using Fin.cases with
      | zero => exact hx0.symm
      | succ k =>
        by_cases hk : k = i
        · simp [candidate, hk, hj]
        have hz : x k.succ = 0 := by
          by_contra h
          exact hk (Fin.succ_injective d (((he k).mp h).symm.trans hx0))
        simp [candidate, hk, hz]
  exact (card_le_card hs).trans (card_image_le.trans (by simp [sq]))

theorem regular_example (hd : 1 ≤ d) :
    ∃ q : Data d, Regular q ∧ Balanced q ∧ fullDepth (rows q) = d^2 + 1 := by
  obtain ⟨q,hq,hb,hs⟩ := perturb (axes d) hit_axes
  exact ⟨q, hq, hb, le_antisymm ((card_le_card hs).trans (upper_axes hd))
    (lower hd hb.hit)⟩

end TopComb.ColourfulDepth
