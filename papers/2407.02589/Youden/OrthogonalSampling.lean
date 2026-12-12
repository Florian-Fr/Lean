module

public import Youden.Defs
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Probability.Distributions.Gaussian.Rank

/-! # Random rotations of Gaussian families

An independent Haar rotation still recovers the Gaussian law after any measurable choice of
initial rotation based on the observed sample. Applying this to each of two marginals supports
a coupling in which both families use the same final rotation. -/

@[expose] public section

noncomputable section
namespace Youden
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Pointwise

abbrev OrthogonalMatrix (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

def orthogonalGroupCompact (n : ℕ) : PositiveCompacts (OrthogonalMatrix n) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Normalized right Haar measure, including the trivial orthogonal group in rank zero. -/
def rotationLaw (n : ℕ) : Measure (OrthogonalMatrix n) := (Measure.haarMeasure (orthogonalGroupCompact n)).inv

instance (n : ℕ) : IsProbabilityMeasure (rotationLaw n) where
  measure_univ := by
    rw [rotationLaw, Measure.inv_apply, inv_univ]
    exact Measure.haarMeasure_self (K₀ := orthogonalGroupCompact n)

instance (n : ℕ) : (rotationLaw n).IsMulRightInvariant := by
  unfold rotationLaw
  infer_instance

instance isProbabilityMeasure_gaussPts (k n : ℕ) : IsProbabilityMeasure (gaussPts k n) := by
  unfold gaussPts
  infer_instance

/-- Simultaneous rotation of every member of a finite Euclidean family. -/
def rotateRows {k n : ℕ} (g : OrthogonalMatrix n) (x : Fin k → Pt n) (i : Fin k) : Pt n :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv g (x i)

theorem measurable_rotateRows {k n : ℕ} :
    Measurable (fun z : OrthogonalMatrix n × (Fin k → Pt n) => rotateRows z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  have hg : Continuous fun z : OrthogonalMatrix n × (Fin k → Pt n) =>
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv z.1).toContinuousLinearEquiv : Pt n →L[ℝ] Pt n) :=
    Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp continuous_fst
  have hx : Continuous fun z : OrthogonalMatrix n × (Fin k → Pt n) => z.2 i :=
    (continuous_apply i).comp continuous_snd
  exact (hg.clm_apply hx).measurable

theorem rotateRows_mul {k n : ℕ} (g h : OrthogonalMatrix n) (x : Fin k → Pt n) :
    rotateRows (g*h) x = rotateRows g (rotateRows h x) := by
  funext i
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply _ _ _

/-- Independent standard Gaussian rows are unchanged by a fixed orthogonal transformation. -/
theorem map_isometryRows {k n : ℕ} (Q : Pt n ≃ₗᵢ[ℝ] Pt n) :
    (gaussPts k n).map (fun x i => Q (x i)) = gaussPts k n := by
  unfold gaussPts
  rw [Measure.pi_map_pi (fun _ => Q.continuous.measurable.aemeasurable)]
  simp_rw [stdGaussian_map Q]

theorem map_rotateRows {k n : ℕ} (g : OrthogonalMatrix n) :
    (gaussPts k n).map (rotateRows g) = gaussPts k n :=
  map_isometryRows (Matrix.UnitaryGroup.toLinearIsometryEquiv g)

/-- Simultaneous Haar rotation preserves the Gaussian family law, even after an arbitrary
sample-dependent preliminary rotation. The preliminary rotation and the family may depend on
all the data in the probability space. -/
theorem measurePreserving_rotated_family {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k n : ℕ} {X : Ω → Fin k → Pt n} (hX : MeasurePreserving X μ (gaussPts k n))
    {C : Ω → OrthogonalMatrix n} (hC : Measurable C) :
    MeasurePreserving (fun z : Ω × OrthogonalMatrix n => rotateRows z.2 (rotateRows (C z.1) (X z.1)))
      (μ.prod (rotationLaw n)) (gaussPts k n) := by
  let P := gaussPts k n
  let H := rotationLaw n
  have hmul : Measurable (fun z : OrthogonalMatrix n × OrthogonalMatrix n => z.1*z.2) := by
    apply Measurable.subtype_mk
    exact (measurable_subtype_coe.comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)
  have first : MeasurePreserving (fun z : Ω × OrthogonalMatrix n => (X z.1, z.2 * C z.1))
      (μ.prod H) (P.prod H) := hX.skew_product (g := fun a g => g * C a) (hmul.comp (measurable_snd.prodMk (hC.comp measurable_fst)))
        (ae_of_all _ fun a => map_mul_right_eq_self H (C a))
  have second : MeasurePreserving (fun z : OrthogonalMatrix n × (Fin k → Pt n) => (z.1, rotateRows z.1 z.2))
      (H.prod P) (H.prod P) := (MeasurePreserving.id H).skew_product measurable_rotateRows
        (ae_of_all _ fun g => map_rotateRows g)
  have free : MeasurePreserving (fun z : (Fin k → Pt n) × OrthogonalMatrix n => rotateRows z.2 z.1)
      (P.prod H) P := (measurePreserving_snd.comp second).comp Measure.measurePreserving_swap
  simpa only [Function.comp_def, rotateRows_mul] using free.comp first

private theorem map_gaussianEntries (n : ℕ) :
    (stdGaussian (Pt n)).map WithLp.ofLp = Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
    (PiLp.continuous_toLp 2 _).measurable]
  exact Measure.map_id

/-- Up to the ambient dimension, any number of independent Gaussian rows have full rank. -/
theorem ae_gaussianRows_linearIndependent {k n : ℕ} (hkn : k ≤ n) :
    ∀ᵐ w ∂gaussPts k n, LinearIndependent ℝ w := by
  let entries (w : Fin k → Pt n) (i : Fin k) := (w i).ofLp
  have hent : Measurable entries := Measurable.of_eval fun i =>
    (PiLp.continuous_ofLp 2 _).measurable.comp (measurable_pi_apply i)
  have hmap : (gaussPts k n).map entries =
      Measure.pi (fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    unfold gaussPts entries
    rw [Measure.pi_map_pi (fun _ => (PiLp.continuous_ofLp 2 _).measurable.aemeasurable)]
    simp_rw [map_gaussianEntries]
  have h := TauCeti.Probability.ae_rank_eq_min_pi_gaussianReal (0 : Matrix (Fin k) (Fin n) ℝ)
    (fun _ _ => 1) (fun _ _ => one_ne_zero)
  change ∀ᵐ A ∂Measure.pi (fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1), _ at h
  rw [← hmap] at h
  filter_upwards [ae_of_ae_map hent.aemeasurable h] with w hw
  have hind : LinearIndependent ℝ (entries w) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
    change Fintype.card (Fin k) = Module.finrank ℝ (Submodule.span ℝ (range (Matrix.of (entries w)).row))
    rw [← Matrix.rank_eq_finrank_span_row, hw]
    simp [hkn]
  exact hind.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

/-- Measurable compressions onto mutually orthogonal coordinate spaces give a coupling of the
original Gaussian families. Both marginals retain their complete joint laws. -/
theorem orthogonal_coupling_of_compressions (p q : ℕ)
    (L : (Fin p → Pt (p+q)) → OrthogonalMatrix (p+q))
    (R : (Fin q → Pt (p+q)) → OrthogonalMatrix (p+q)) (hL : Measurable L) (hR : Measurable R)
    (hLR : ∀ x y i j, inner ℝ (rotateRows (L x) x i) (rotateRows (R y) y j) = 0) :
    ∃ π : Measure ((Fin p → Pt (p+q)) × (Fin q → Pt (p+q))), IsProbabilityMeasure π ∧
      π.map Prod.fst = gaussPts p (p+q) ∧ π.map Prod.snd = gaussPts q (p+q) ∧
      ∀ᵐ z ∂π, (∀ i j, inner ℝ (z.1 i) (z.2 j) = 0) ∧
        LinearIndependent ℝ z.1 ∧ LinearIndependent ℝ z.2 := by
  let A := Fin p → Pt (p+q)
  let B := Fin q → Pt (p+q)
  let G := OrthogonalMatrix (p+q)
  let μ := (gaussPts p (p+q)).prod (gaussPts q (p+q))
  let Λ := μ.prod (rotationLaw (p+q))
  let X (z : (A × B) × G) := rotateRows z.2 (rotateRows (L z.1.1) z.1.1)
  let Y (z : (A × B) × G) := rotateRows z.2 (rotateRows (R z.1.2) z.1.2)
  have hX : MeasurePreserving X Λ (gaussPts p (p+q)) :=
    measurePreserving_rotated_family measurePreserving_fst (hL.comp measurable_fst)
  have hY : MeasurePreserving Y Λ (gaussPts q (p+q)) :=
    measurePreserving_rotated_family measurePreserving_snd (hR.comp measurable_snd)
  let pair (z : (A × B) × G) := (X z, Y z)
  have hp : Measurable pair := hX.measurable.prodMk hY.measurable
  let π := Λ.map pair
  have hf : π.map Prod.fst = gaussPts p (p+q) := by
    rw [show π = Λ.map pair from rfl, Measure.map_map measurable_fst hp]
    exact hX.map_eq
  have hs : π.map Prod.snd = gaussPts q (p+q) := by
    rw [show π = Λ.map pair from rfl, Measure.map_map measurable_snd hp]
    exact hY.map_eq
  refine ⟨π, inferInstanceAs (IsProbabilityMeasure (Λ.map pair)), hf, hs, ?_⟩
  have hA : ∀ᵐ z ∂π, LinearIndependent ℝ z.1 := by
    apply ae_of_ae_map (μ := π) (p := fun x : A => LinearIndependent ℝ x) measurable_fst.aemeasurable
    rw [hf]
    exact ae_gaussianRows_linearIndependent (by omega)
  have hB : ∀ᵐ z ∂π, LinearIndependent ℝ z.2 := by
    apply ae_of_ae_map (μ := π) (p := fun y : B => LinearIndependent ℝ y) measurable_snd.aemeasurable
    rw [hs]
    exact ae_gaussianRows_linearIndependent (by omega)
  have hmeas : MeasurableSet {z : A × B | ∀ i j, inner ℝ (z.1 i) (z.2 j) = 0} := by
    simp only [ofPred_forall]
    refine .iInter fun i => .iInter fun j => ?_
    have hx : Continuous fun z : A × B => z.1 i := (continuous_apply i).comp continuous_fst
    have hy : Continuous fun z : A × B => z.2 j := (continuous_apply j).comp continuous_snd
    exact measurableSet_eq_fun ((hx.inner (𝕜 := ℝ) hy).measurable) measurable_const
  have hO : ∀ᵐ z ∂π, ∀ i j, inner ℝ (z.1 i) (z.2 j) = 0 := by
    apply (ae_map_iff hp.aemeasurable hmeas).2
    apply ae_of_all
    intro z i j
    exact ((Matrix.UnitaryGroup.toLinearIsometryEquiv z.2).inner_map_map _ _).trans (hLR _ _ i j)
  filter_upwards [hO, hA, hB] with z ho ha hb using ⟨ho, ha, hb⟩

end Youden
