module

public import TopComb.FairDivision.Basic
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Surjectivity of face-preserving simplex maps

A continuous self-map of a finite standard simplex preserving every face is
surjective. We derive this from the proved compact-convex Brouwer theorem.
For a target `p`, apply Brouwer to the normalized positive part of `x + p - f x`.
At a fixed point, preservation of zero coordinates removes the positive-part
operation, and summing the coordinates gives `f x = p`.
-/

@[expose] public section

-- The paper uses Mathlib's set-valued simplex API.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set
open scoped BigOperators

namespace TopComb.FairDivision

theorem simplex_surjective {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContinuousOn f (stdSimplex ℝ ι))
    (hmap : MapsTo f (stdSimplex ℝ ι) (stdSimplex ℝ ι))
    (hface : ∀ x ∈ stdSimplex ℝ ι, ∀ i, x i = 0 → f x i = 0)
    {p : ι → ℝ} (hp : p ∈ stdSimplex ℝ ι) :
    ∃ x ∈ stdSimplex ℝ ι, f x = p := by
  classical
  let r : (ι → ℝ) → ι → ℝ := fun x i => max 0 (x i + p i - f x i)
  let s : (ι → ℝ) → ℝ := fun x => ∑ i, r x i
  have hsum (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι) :
      ∑ i, (x i + p i - f x i) = 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hx.2, hp.2, (hmap hx).2]
    norm_num
  have hs (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι) : 0 < s x := by
    have : 1 ≤ s x := by
      rw [← hsum x hx]
      exact Finset.sum_le_sum fun i _ => le_max_right _ _
    linarith
  have hrcont (i : ι) : ContinuousOn (fun x => r x i) (stdSimplex ℝ ι) := by
    exact continuousOn_const.sup
      (((continuous_apply i).continuousOn.add continuousOn_const).sub
        ((continuous_apply i).comp_continuousOn hf))
  have hscont : ContinuousOn s (stdSimplex ℝ ι) := by
    exact continuousOn_finsetSum _ fun i _ => hrcont i
  let g : (ι → ℝ) → (ι → ℝ) := fun x i => r x i / s x
  have hgcont : ContinuousOn g (stdSimplex ℝ ι) := by
    exact continuousOn_pi.mpr fun i =>
      (hrcont i).div hscont (fun x hx => ne_of_gt (hs x hx))
  have hgmap : MapsTo g (stdSimplex ℝ ι) (stdSimplex ℝ ι) := by
    intro x hx
    constructor
    · intro i
      exact div_nonneg (le_max_left _ _) (le_of_lt (hs x hx))
    · change ∑ i, r x i / s x = 1
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (hs x hx))
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_stdSimplex ℝ ι) (convex_stdSimplex ℝ ι) simplex_nonempty hgcont hgmap
  have hfixi (i : ι) : r x i / s x = x i := congrFun hfix i
  have hraw (i : ι) : 0 ≤ x i + p i - f x i := by
    by_cases hi : x i = 0
    · rw [hi, hface x hx i hi, zero_add, sub_zero]
      exact hp.1 i
    · have hpos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
      by_contra! hneg
      have hrzero : r x i = 0 := max_eq_left (le_of_lt hneg)
      have hz := hfixi i
      rw [hrzero, zero_div] at hz
      linarith
  have hsone : s x = 1 := by
    change (∑ i, max 0 (x i + p i - f x i)) = 1
    simp_rw [max_eq_right (hraw _)]
    exact hsum x hx
  refine ⟨x, hx, funext fun i => ?_⟩
  have hi := hfixi i
  change max 0 (x i + p i - f x i) / s x = x i at hi
  rw [hsone, div_one, max_eq_right (hraw i)] at hi
  linarith

end TopComb.FairDivision
