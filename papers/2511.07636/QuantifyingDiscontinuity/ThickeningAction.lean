module

public import QuantifyingDiscontinuity.Representation
public import TopComb.Discontinuity.AngularSphere
public import TopComb.MetricThickening.Isometry

@[expose] public section

/-!
# Permutations on metric thickenings of the sum-zero sphere

The orthogonal permutation action on `W_r^{⊕d}` preserves angular distance and therefore
acts isometrically on its metric thickenings, as in Lemma 4.8 of arXiv:2511.07636.
-/

noncomputable section

open TopComb TopComb.Discontinuity

namespace QuantifyingDiscontinuity

/-- Push forward a finite law by the permutation action on the angular sum-zero sphere. -/
def thickeningPerm {r d : ℕ} {ρ : ℝ} (π : Equiv.Perm (Fin r)) :
    MetricThickening (AngSphere (SumZero r d)) ρ → MetricThickening (AngSphere (SumZero r d)) ρ :=
  MetricThickening.map (AngSphere.map (SumZero.isometry π).toLinearIsometry)
    (fun x y => ((AngSphere.isometry_map (SumZero.isometry π).toLinearIsometry).dist_eq x y).le)

theorem isometry_thickeningPerm {r d : ℕ} {ρ : ℝ} (π : Equiv.Perm (Fin r)) :
    Isometry (thickeningPerm (d := d) (ρ := ρ) π) :=
  MetricThickening.isometry_map _ (AngSphere.isometry_map (SumZero.isometry π).toLinearIsometry)

@[simp] theorem thickeningPerm_one {r d : ℕ} {ρ : ℝ}
    (μ : MetricThickening (AngSphere (SumZero r d)) ρ) : thickeningPerm 1 μ = μ := by
  have hid : AngSphere.map (SumZero.isometry (1 : Equiv.Perm (Fin r))).toLinearIsometry =
      (id : AngSphere (SumZero r d) → AngSphere (SumZero r d)) := by
    funext x
    apply AngSphere.ext
    apply Subtype.ext
    ext ij
    rcases ij with ⟨i, j⟩
    rfl
  apply MetricThickening.ext
  simp only [thickeningPerm, MetricThickening.weights_map, hid, Finsupp.mapDomain_id]

end QuantifyingDiscontinuity
