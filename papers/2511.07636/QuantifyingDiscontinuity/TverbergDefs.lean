module

public import QuantifyingDiscontinuity.Defs
public import QuantifyingDiscontinuity.Representation

/-!
# Moduli and thickness on deleted products

Definitions 4.1, 4.4, 4.5 and 4.9 of arXiv:2511.07636. Functions on a simplex have the simplex
as their domain, so all continuity and discontinuity statements use its subspace topology.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Rips TopComb.Discontinuity Set
open scoped BigOperators ENNReal

namespace QuantifyingDiscontinuity

/-- A coordinate of a deleted-product configuration, regarded as a point of the simplex. -/
def deletedSimplexPoint {r N k : ℕ} (x : X r N k) (i : Fin r) : Simplex N :=
  ⟨x.1 i, (x.2.1 i).1⟩

theorem continuous_deletedSimplexPoint {r N k : ℕ} (i : Fin r) :
    Continuous (fun x : X r N k => deletedSimplexPoint x i) :=
  ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

@[simp] theorem deletedSimplexPoint_perm {r N k : ℕ} (π : Equiv.Perm (Fin r))
    (x : X r N k) (i : Fin r) : deletedSimplexPoint (deletedPerm π x) i =
      deletedSimplexPoint x (π.symm i) := rfl

/-- Definition 4.1 of arXiv:2511.07636: no tuple in pairwise disjoint faces is identified. -/
def AlmostRInjective {N d : ℕ} (r : ℕ) (f : Simplex N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x : X r N N, ¬ ∀ i j, f (deletedSimplexPoint x i) = f (deletedSimplexPoint x j)

/-- The tuple of images, with the Euclidean product norm. -/
def imageTuple {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (x : X r N N) : EuclideanSpace ℝ (Fin r × Fin d) :=
  WithLp.toLp 2 (fun ij => f (deletedSimplexPoint x ij.1) ij.2)

@[simp] theorem imageTuple_apply {r N d : ℕ}
    (f : Simplex N → EuclideanSpace ℝ (Fin d)) (x : X r N N) (i : Fin r) (j : Fin d) :
    imageTuple f x (i, j) = f (deletedSimplexPoint x i) j := rfl

theorem imageTuple_perm {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (π : Equiv.Perm (Fin r)) (x : X r N N) :
    imageTuple f (deletedPerm π x) = rowIsometry π (imageTuple f x) := rfl

theorem continuous_imageTuple {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hc : Continuous f) : Continuous (imageTuple (r := r) f) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij =>
    (PiLp.continuous_apply _ _ ij.2).comp (hc.comp (continuous_deletedSimplexPoint ij.1)))

/-- The centered configuration map of Section 4.1 of arXiv:2511.07636. -/
def confMap {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d)) :
    X r N N → SumZero r d := fun x => rowCenter (imageTuple f x)

theorem confMap_perm {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (π : Equiv.Perm (Fin r)) (x : X r N N) :
    confMap f (deletedPerm π x) = SumZero.isometry π (confMap f x) :=
  rowCenter_rowIsometry π (imageTuple f x)

theorem confMap_eq_zero_iff {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (x : X r N N) : confMap f x = 0 ↔
      ∀ i j, f (deletedSimplexPoint x i) = f (deletedSimplexPoint x j) := by
  rw [confMap, rowCenter_eq_zero_iff]
  constructor
  · intro h i j
    ext a
    exact congrFun (h i j) a
  · intro h i j
    exact congrArg (WithLp.ofLp (p := 2)) (h i j)

theorem confMap_ne_zero {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) (x : X r N N) : confMap f x ≠ 0 :=
  fun h => hf x ((confMap_eq_zero_iff f x).mp h)

theorem continuous_confMap {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hc : Continuous f) : Continuous (confMap (r := r) f) :=
  continuous_rowCenter.comp (continuous_imageTuple f hc)

/-- The radial projection of the centered configuration map in Definition 4.5. -/
def normalizedConfMap {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) : X r N N → AngSphere (SumZero r d) :=
  fun x => AngSphere.normalize (confMap f x) (confMap_ne_zero f hf x)

theorem normalizedConfMap_perm {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) (π : Equiv.Perm (Fin r)) (x : X r N N) :
    (normalizedConfMap f hf (deletedPerm π x) : SumZero r d) =
      SumZero.isometry π (normalizedConfMap f hf x) := by
  change ‖confMap f (deletedPerm π x)‖⁻¹ • confMap f (deletedPerm π x) =
    SumZero.isometry π (‖confMap f x‖⁻¹ • confMap f x)
  rw [confMap_perm, (SumZero.isometry π).norm_map, (SumZero.isometry π).map_smul]

/-- Definition 4.5 of arXiv:2511.07636: the scale-invariant `r`-fold modulus. -/
def alphaR {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) : ℝ≥0∞ := modDisc (normalizedConfMap f hf)

/-- Remark 4.6 of arXiv:2511.07636: a continuous almost `r`-injective function has
vanishing scale-invariant modulus. -/
theorem remark_4_6 {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (hf : AlmostRInjective r f) (hc : Continuous f) : alphaR f hf = 0 := by
  have hconf : Continuous (confMap (r := r) f) := continuous_confMap f hc
  have hvec : Continuous (fun x : X r N N => ‖confMap f x‖⁻¹ • confMap f x) :=
    (hconf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (confMap_ne_zero f hf x))).smul hconf
  have hnorm : Continuous (normalizedConfMap f hf) := by
    change Continuous (fun x : X r N N =>
      (⟨‖confMap f x‖⁻¹ • confMap f x, _⟩ : Metric.sphere (0 : SumZero r d) 1))
    exact hvec.subtype_mk _
  exact (modDisc_eq_zero_iff_continuous (normalizedConfMap f hf)).mpr hnorm

/-- The pointwise thickness of a configuration in Definition 4.9 of arXiv:2511.07636. -/
def tupleThickness {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (x : X r N N) : ℝ :=
  (1 / r) * Real.sqrt (∑ i, ∑ j, ‖f (deletedSimplexPoint x i) - f (deletedSimplexPoint x j)‖ ^ 2)

/-- Definition 4.9 of arXiv:2511.07636: the `r`-fold thickness. -/
def kappaR {N d : ℕ} (r : ℕ) (f : Simplex N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ x : X r N N, tupleThickness f x

theorem tupleThickness_nonneg {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d))
    (x : X r N N) : 0 ≤ tupleThickness f x := by
  unfold tupleThickness
  positivity

theorem kappaR_nonneg {r N d : ℕ} (f : Simplex N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ kappaR r f := Real.iInf_nonneg (tupleThickness_nonneg f)

theorem kappaR_le_tupleThickness {r N d : ℕ}
    (f : Simplex N → EuclideanSpace ℝ (Fin d)) (x : X r N N) :
    kappaR r f ≤ tupleThickness f x :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact tupleThickness_nonneg f y⟩ x

theorem kappaR_eq_zero_of_not_almostRInjective {r N d : ℕ}
    (f : Simplex N → EuclideanSpace ℝ (Fin d)) (hf : ¬ AlmostRInjective r f) :
    kappaR r f = 0 := by
  classical
  obtain ⟨x, hx⟩ := not_forall.mp hf
  have hx' : ∀ i j, f (deletedSimplexPoint x i) = f (deletedSimplexPoint x j) := not_not.mp hx
  have hz : ∀ i j, ‖f (deletedSimplexPoint x i) - f (deletedSimplexPoint x j)‖ ^ 2 = 0 := by
    intro i j
    rw [hx' i j, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  apply le_antisymm _ (kappaR_nonneg f)
  exact (kappaR_le_tupleThickness f x).trans_eq (by simp [tupleThickness, hz])

end QuantifyingDiscontinuity
