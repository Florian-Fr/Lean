module

public import TopComb.OddMaps.LatticeCodes
public import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Projective codes in larger dimensions

An isometric linear inclusion preserves the separation of a projective code. Thus the optimal
separation is monotone in the dimension, and equally spaced lines on a great circle give
`π / m ≤ p_m(ℝP^d)` for `d ≥ 1` and `m ≥ 2`. Positivity supplies the non-antipodality clause of
Theorem 10 of arXiv:2106.14677.
-/

noncomputable section

namespace TopComb.OddMaps

open Rips

/-- Projective separation does not decrease under an isometric inclusion into a larger
dimension. The projective-code invariant is that of arXiv:2106.14677, Section 1. -/
theorem projCode_mono_dim {d e m : ℕ} (hde : d ≤ e) (hm : 2 ≤ m) :
    projCode d m ≤ projCode e m := by
  obtain ⟨L⟩ : Nonempty
      (EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (e + 1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  let ι : S d → S e := fun x => ⟨L x.val, by simp⟩
  have hθ (x y : S d) : θ (ι x) (ι y) = θ x y := by
    simp only [angle_formula]
    exact congrArg Real.arccos (L.inner_map_map x.val y.val)
  obtain ⟨x, hx⟩ := exists_lifted_code d hm
  refine le_projCode_of_lifted_code hm (fun i => ι (x i)) fun i j hij => ?_
  simpa only [sep, neg_right, hθ] using hx i j hij

/-- Equally spaced lines on a great circle give a positive separation in every positive
projective dimension, as used in Theorem 10 of arXiv:2106.14677. -/
theorem pi_div_le_projCode {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) :
    Real.pi / m ≤ projCode d m :=
  (projCode_circle hm).trans (projCode_mono_dim hd hm)

/-- Every projective code with at least two points has positive optimal separation in positive
dimension. This implies the non-antipodality clause of Theorem 10 of arXiv:2106.14677. -/
theorem projCode_pos {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) : 0 < projCode d m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  exact (div_pos Real.pi_pos hm').trans_le (pi_div_le_projCode hd hm)

private theorem sep_zero_dim (x y : S 0) : sep x y = 0 := by
  have hx : (x.val 0) ^ 2 = 1 := by
    simpa using (EuclideanSpace.real_norm_sq_eq x.val).symm
  have hy : (y.val 0) ^ 2 = 1 := by
    simpa using (EuclideanSpace.real_norm_sq_eq y.val).symm
  have hxy : x = y ∨ x = -y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy.symm) with h | h
    · left
      ext i
      simpa only [Fin.eq_zero i] using h
    · right
      ext i
      change x.val i = -y.val i
      simpa only [Fin.eq_zero i] using h
  apply le_antisymm ?_ (sep_nonneg x y)
  rcases hxy with h | h
  · rw [h]
    exact (min_le_left (θ y y) (θ y (-y))).trans_eq (self y)
  · rw [h, sep_neg]
    exact (min_le_left (θ y y) (θ y (-y))).trans_eq (self y)

/-- In dimension zero all projective points coincide, so every code with at least two entries
has separation zero. This is the degenerate case of the invariant in arXiv:2106.14677, §1. -/
theorem projCode_zero_dim {m : ℕ} (hm : 2 ≤ m) : projCode 0 m = 0 := by
  obtain ⟨x, hx⟩ := exists_lifted_code 0 hm
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  exact le_antisymm ((hx i j hij).trans_eq (sep_zero_dim _ _)) (projCode_nonneg 0 m)

end TopComb.OddMaps
