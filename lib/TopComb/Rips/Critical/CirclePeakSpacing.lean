module

public import TopComb.Rips.Critical.CircleCosineForm
public import TopComb.Rips.Critical.CirclePolynomialRoots
public import TopComb.Rips.Critical.CirclePeakCrossing

@[expose] public section

/-!
# Separation of extrema of real binary forms on the circle

The difference from a comparison cosine is another homogeneous form of the
same degree. Its projective root bound excludes the extra crossings caused
by a peak and a trough separated by less than π/D.
-/

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Real
open TopComb.Rips (circlePoint)

theorem continuous_circleMoment (d : ℕ) : Continuous (circleMoment d) := by
  unfold circleMoment
  apply (PiLp.continuous_toLp ..).comp
  apply continuous_pi
  intro i
  fun_prop

theorem continuous_circlePoint : Continuous circlePoint := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp ..).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simpa [circlePoint] using (show _ from (by first | exact continuous_cos | exact continuous_sin))

private theorem moment_gap_ordered {D : ℕ} (hD : 0<D)
    (L : EuclideanSpace ℝ (Fin (D+1)) →ₗ[ℝ] ℝ) {M u v : ℝ} (hM : 0<M)
    (bound : ∀ t, |L (circleMoment D (circlePoint t).val)|≤M)
    (hu : L (circleMoment D (circlePoint u).val)=M)
    (hv : L (circleMoment D (circlePoint v).val) = -M) (ordered : u<v) :
    π/(D:ℝ) ≤ v-u := by
  by_contra! short
  let F (t : ℝ) := L (circleMoment D (circlePoint t).val)
  have cont : Continuous F := L.continuous_of_finiteDimensional.comp
    ((continuous_circleMoment D).comp (continuous_subtype_val.comp continuous_circlePoint))
  obtain ⟨a,A,C,number,roots,nozero⟩ :=
    exists_many_cosine_crossings hD F cont hM bound hu hv ordered short
  obtain ⟨P,hP⟩ := exists_cosine_form D a
  let Q := L-A • P
  have card := card_circle_poly_roots (L := Q) (a := a) C (fun t ht => (roots t ht).1)
    (fun t ht => by change L _ - A*P _ = 0; rw [hP]; exact sub_eq_zero.mpr (roots t ht).2)
    ⟨circlePoint a,by change L _ - A*P _ ≠ 0; rw [hP]; exact sub_ne_zero.mpr nozero⟩
  omega

/-- Maxima and minima of a nonzero odd homogeneous form of degree D are
separated on the circle by at least π/D. -/
theorem moment_peak_spacing {D : ℕ} (hd : Odd D) (L : EuclideanSpace ℝ (Fin (D+1)) →ₗ[ℝ] ℝ)
    (nonzero : L ≠ 0) {x y : Rips.S 1}
    (peak : ∀ z : Rips.S 1, L (circleMoment D z.val) ≤ L (circleMoment D x.val))
    (trough : ∀ z : Rips.S 1, L (circleMoment D y.val) ≤ L (circleMoment D z.val)) :
    π/(D:ℝ) ≤ Rips.θ x y := by
  let G (z : Rips.S 1) := L (circleMoment D z.val)
  have odd (z : Rips.S 1) : G (-z) = -G z := by
    change L (circleMoment D (-z.val)) = -L _
    rw [circleMoment_neg hd,map_neg]
  have bounds (z : Rips.S 1) : |G z| ≤ G x := abs_le.mpr
    ⟨by have lower := peak (-z); change G (-z) ≤ G x at lower; rw [odd] at lower; linarith,peak z⟩
  have pos : 0<G x := by
    obtain ⟨z,hz⟩ := exists_nonzero_circleMoment L nonzero
    exact (abs_pos.mpr hz).trans_le (bounds z)
  have opposite : G y = -G x := by
    have h₁ := trough (-x)
    change G y ≤ G (-x) at h₁
    rw [odd] at h₁
    exact h₁.antisymm (abs_le.mp (bounds y)).1
  obtain ⟨u,v,hu,hv,dist⟩ := exists_short_arc_lifts x y
  rw [← dist]
  by_cases h : u<v
  · rw [abs_of_pos (sub_pos.mpr h)]
    apply moment_gap_ordered hd.pos L pos (fun t => bounds (circlePoint t))
      (by rw [hu]) (by simpa only [hv] using opposite) h
  · have hvu : v<u := by
      have ne : v≠u := by
        intro e
        have he : x=y := hu ▸ hv ▸ congrArg circlePoint e.symm
        rw [← he] at opposite
        linarith
      exact lt_of_le_of_ne (le_of_not_gt h) ne
    rw [abs_of_neg (sub_neg.mpr hvu),neg_sub]
    apply moment_gap_ordered hd.pos (-L) pos ?_ ?_ ?_ hvu
    · intro t
      simpa only [LinearMap.neg_apply,abs_neg] using bounds (circlePoint t)
    · change -L _ = _
      rw [hv]
      change -G y = G x
      simp [opposite]
    · simp only [LinearMap.neg_apply,hu]; rfl

end TopComb.Rips
