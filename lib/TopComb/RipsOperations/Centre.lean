module

public import TopComb.RipsOperations.Sample
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Centers of small simplices

The canonical projection in §4.3.2 of arXiv:2503.17130 normalizes a
barycentric average. The construction applies to simplices in an open spherical cap.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

/-- Euclidean ambient space. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The unit sphere, with its usual topology. -/
abbrev Surface (n : ℕ) := ↥(sphere (0 : Ambient n) 1)

variable {n : ℕ} {X : Type} [MetricSpace X] {r : ℝ}

theorem unit_norm (v : Surface n) : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property

theorem unit_self (v : Surface n) : ⟪v.val, v.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, unit_norm, one_pow]

theorem unit_bound (v w : Surface n) : |⟪v.val, w.val⟫| ≤ 1 := by
  simpa [unit_norm] using abs_real_inner_le_norm v.val w.val

/-- Radial projection of a nonzero vector. -/
def radial (v : Ambient n) (h : v ≠ 0) : Surface n :=
  ⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

theorem radial_unit (v : Surface n) (h : v.val ≠ 0) : radial v.val h = v :=
  Subtype.ext (normalize_eq_self_of_norm_eq_one (unit_norm v))

theorem radial_neg (v : Ambient n) (h : v ≠ 0) :
    radial (-v) (neg_ne_zero.mpr h) = -radial v h :=
  Subtype.ext (normalize_neg v)

theorem continuous_radial {T : Type*} [TopologicalSpace T] {f : T → Ambient n}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    Continuous (fun t => radial (f t) (hn t)) :=
  ((hf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hn t))).smul hf).subtype_mk _

/-- Average with the barycentric coordinates of a Rips point. -/
def avg (v : Vert X r → Surface n) (z : VR X r) :=
  ∑ i ∈ z.val.support, z.val i • (v i).val

theorem avg_face (v : Vert X r → Surface n) (z : VR X r) {s : Finset (Vert X r)}
    (hs : z.val.support ⊆ s) : avg v z = ∑ i ∈ s, z.val i • (v i).val :=
  Finset.sum_subset hs (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul])

theorem continuous_avg (v : Vert X r → Surface n) : Continuous (avg v) := by
  apply continuous_iff_faceInclusion.mpr
  intro σ
  refine (continuous_finsetSum σ.val (fun i _ =>
    (Box.continuous_coord ((K X r).continuous_faceInclusion σ) i).smul
      (continuous_const (y := (v i).val)))).congr ?_
  intro z
  exact (avg_face v _ (show ((K X r).faceInclusion σ z).val.support ⊆ σ.val by
    rw [faceInclusion_val]; exact StandardSimplex.support_subset z)).symm

theorem avg_inner (v : Vert X r → Surface n) (z : VR X r) (u : Surface n) {a : ℝ}
    (h : ∀ i ∈ z.val.support, a < ⟪u.val, (v i).val⟫) : a < ⟪u.val, avg v z⟫ := by
  rw [avg, inner_sum]
  calc
    a = ∑ i ∈ z.val.support, z.val i * a := by
      rw [← Finset.sum_mul, Box.sum_one, one_mul]
    _ < _ := by
      apply Finset.sum_lt_sum_of_nonempty (support_nonempty z)
      intro i hi
      rw [real_inner_smul_right]
      exact mul_lt_mul_of_pos_left (h i hi) (lt_of_le_of_ne
        (Realization.nonneg (K X r) z i) (Ne.symm (Finsupp.mem_support_iff.mp hi)))

theorem avg_norm (v : Vert X r → Surface n) (z : VR X r) : ‖avg v z‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simp only [norm_smul, unit_norm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Realization.nonneg (K X r) z _)]
  exact (Box.sum_one z).le

theorem avg_ne (v : Vert X r → Surface n) (z : VR X r) (u : Surface n)
    (h : ∀ i ∈ z.val.support, 0 < ⟪u.val, (v i).val⟫) : avg v z ≠ 0 := by
  intro e
  have hh := avg_inner v z u h
  rw [e, inner_zero_right] at hh
  exact lt_irrefl _ hh

theorem radial_inner (v : Vert X r → Surface n) (z : VR X r) (u : Surface n)
    (hz : avg v z ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ z.val.support, a < ⟪u.val, (v i).val⟫) :
    a < ⟪u.val, (radial (avg v z) hz).val⟫ := by
  change a < ⟪u.val, ‖avg v z‖⁻¹ • avg v z⟫
  rw [real_inner_smul_right, lt_inv_mul_iff₀ (norm_pos_iff.mpr hz)]
  exact (mul_le_of_le_one_left ha (avg_norm v z)).trans_lt (avg_inner v z u h)

end TopComb.RipsOperations
