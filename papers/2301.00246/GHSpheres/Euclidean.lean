module

public import GHSpheres.EuclideanHelmet
public import GHSpheres.ChordModulus
public import TopComb.Rips.Critical.ModulusBounds
public import GHSpheres.GHBridge

@[expose] public section

/-! # Euclidean spheres and their Gromov–Hausdorff distance -/

noncomputable section
open Metric TopComb TopComb.Examples GromovHausdorff
open scoped Real ENNReal

namespace GHSpheres

open TopComb.Rips

/-- Corollary 7.11. The Euclidean modulus of an odd map between unit spheres
is at least the chord length at the critical angular scale. -/
theorem two_sin_le_modDisc {n k : ℕ} (f : Sphere k → Sphere n) (hf : ∀ x, f (-x) = - f x) :
    ENNReal.ofReal (2 * Real.sin (cnk n k / 2)) ≤ modDisc f := by
  apply chord_modDisc_of_angular f (cnk_nonneg n k) (cnk_le_pi n k)
  let g : GeoSphere k → GeoSphere n := fun x => GeoSphere.ofSphere (f x.toSphere)
  exact cnk_le_modDisc g (fun x => congrArg GeoSphere.ofSphere (hf x.toSphere))

/-- Proposition 7.12. Twice the Gromov–Hausdorff distance between chordal unit
spheres is bounded below in terms of their critical angular scale. -/
theorem two_sub_two_cos_le (n k : ℕ) :
    2 - 2 * Real.cos (cnk n k / 2) ≤ 2 * ghDist (Sphere n) (Sphere k) := by
  let _ : Nonempty (Sphere n) := sphere_nonempty n
  let _ : Nonempty (Sphere k) := sphere_nonempty k
  apply two_ghDist_ge_of_maps
  intro f
  let D := (mapEDistortion f).toReal
  let t := cnk n k / 2
  have hn : 0 ≤ t := by dsimp [t]; linarith [cnk_nonneg n k]
  have hπ : t ≤ π / 2 := by dsimp [t]; linarith [cnk_le_pi n k]
  have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hπ⟩
  have upper := mapEDistortion_le_two f
  have fin : mapEDistortion f ≠ ⊤ := (upper.trans_lt ENNReal.ofReal_lt_top).ne
  have hD : D ≤ 2 := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  have h0 : 0 ≤ D := ENNReal.toReal_nonneg
  let g := oddify Neg.neg Neg.neg f
  have eqv (x : Sphere k) : g (-x) = -g x :=
    oddify_equivariant neg_neg neg_neg (projectiveDoubleCover k).free f x
  have amp : 2 * Real.sin t ≤ Real.sqrt (D * (4 - D)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp
    exact (two_sin_le_modDisc g eqv).trans ((modDisc_le_mapEDistortion g).trans
      (euclideanOddify_distortion f))
  have sq := (sq_le_sq₀ (mul_nonneg zero_le_two hs) (Real.sqrt_nonneg _)).mpr amp
  rw [Real.sq_sqrt (mul_nonneg h0 (by linarith))] at sq
  have gap : 2 - D ≤ 2 * Real.cos t :=
    (sq_le_sq₀ (by linarith) (mul_nonneg zero_le_two hc)).mp (by
      nlinarith [Real.sin_sq_add_cos_sq t])
  exact (ENNReal.ofReal_le_iff_le_toReal fin).mpr (by change 2 - 2 * Real.cos t ≤ D; linarith)

end GHSpheres
