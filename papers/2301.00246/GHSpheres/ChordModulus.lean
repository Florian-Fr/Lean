module

public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Rips.Critical.Modulus
public import PaperLib.Topology.MetricSpace.Correspondence

@[expose] public section

/-! # Modulus of discontinuity and chordal distance -/

noncomputable section
open Set Filter Topology Metric TopComb TopComb.Examples
open scoped Real ENNReal

namespace GHSpheres

open TopComb.Rips

/-- Switching the target sphere to the chordal metric transforms a lower
bound `c` on the angular modulus into the lower bound `2 sin (c/2)`. -/
theorem chord_modDisc_of_angular {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → Sphere n) {c : ℝ} (hc : 0 ≤ c) (hπ : c ≤ π)
    (h : ENNReal.ofReal c ≤ modDisc (fun x => GeoSphere.ofSphere (f x))) :
    ENNReal.ofReal (2 * Real.sin (c/2)) ≤ modDisc f := by
  apply le_iInf
  intro b
  apply le_iInf
  intro loc
  by_contra! small
  have fin : b ≠ ⊤ := (lt_trans small ENNReal.ofReal_lt_top).ne
  have hs : 0 ≤ Real.sin (c/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have lt : b.toReal < 2 * Real.sin (c/2) := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hs)] using
      (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mpr small
  have ha : 0 ≤ Real.arcsin (b.toReal/2) :=
    Real.arcsin_nonneg.mpr (by positivity)
  have shrink : Real.arcsin (b.toReal/2) < c/2 := by
    calc
      Real.arcsin (b.toReal/2) < Real.arcsin (Real.sin (c/2)) :=
        Real.arcsin_lt_arcsin (by linarith [ENNReal.toReal_nonneg (a := b)]) (by linarith)
          (Real.sin_le_one _)
      _ = c/2 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)
  have hgeo := modDisc_le_of_local (fun x => GeoSphere.ofSphere (f x))
    (δ := ENNReal.ofReal (2 * Real.arcsin (b.toReal/2))) (by
      intro x
      obtain ⟨U,hU,hb⟩ := loc x
      refine ⟨U,hU,ediam_image_le_iff.mpr ?_⟩
      intro a ha b' hb'
      have bound := ediam_image_le_iff.mp hb a ha b' hb'
      rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal fin,
        GeoSphere.chord_eq_two_mul_sin] at bound
      have hn : 0 ≤ Rips.θ (f a) (f b') := InnerProductGeometry.angle_nonneg _ _
      have hp : Rips.θ (f a) (f b') ≤ π := InnerProductGeometry.angle_le_pi _ _
      have th : Rips.θ (f a) (f b') / 2 ≤ Real.arcsin (b.toReal/2) := by
        calc
          _ = Real.arcsin (Real.sin (Rips.θ (f a) (f b') / 2)) :=
            (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)).symm
          _ ≤ _ := Real.arcsin_le_arcsin (by linarith)
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      change Rips.θ (f a) (f b') ≤ _
      linarith)
  have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two ha)).mp (h.trans hgeo)
  linarith

/-- The local modulus of any map of pseudometric spaces is at most its distortion. -/
theorem modDisc_le_mapEDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : modDisc f ≤ mapEDistortion f := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he hfin
  apply modDisc_le_of_local
  intro x
  have hε : 0 < (ε : ℝ) := he
  refine ⟨ball x ((ε:ℝ)/2), ball_mem_nhds x (half_pos hε), ediam_image_le_iff.mpr ?_⟩
  intro a ha b hb
  have deviation : |dist a b - dist (f a) (f b)| ≤ (mapEDistortion f).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    simpa only [edist_dist, Real.dist_eq] using edist_dist_le_mapEDistortion f a b
  have near : dist a b < (ε:ℝ) := by
    have aa := mem_ball.mp ha
    have bb := mem_ball.mp hb
    linarith [dist_triangle_right a b x]
  calc
    edist (f a) (f b) = ENNReal.ofReal (dist (f a) (f b)) := edist_dist _ _
    _ ≤ ENNReal.ofReal ((mapEDistortion f).toReal + (ε:ℝ)) := ENNReal.ofReal_le_ofReal
      (by linarith [(abs_le.mp deviation).1])
    _ = mapEDistortion f + ε := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
        ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_coe_nnreal]

end GHSpheres
