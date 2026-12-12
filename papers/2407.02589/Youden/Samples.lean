module

public import Youden.Events
public import Youden.Rows
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

@[expose] public section

/-! # The direction and signs of centered Gaussian observations -/

noncomputable section

namespace Youden

open MeasureTheory ProbabilityTheory Set Metric WithLp TauCeti TauCeti.Probability
open scoped ENNReal Pointwise

/-- Each observation differs from the sample mean almost surely when there are at least two observations. -/
theorem ae_samples_no_ties {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ z ∂gaussSamples n, ∀ i, z i ≠ (∑ j, z j) / (n : ℝ) := by
  have ac : gaussSamples n ≪ volume := Measure.AbsolutelyContinuous.pi fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nlarge : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply ae_all_iff.mpr
  intro i
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (∑ j : Fin n, LinearMap.proj j) - (n : ℝ) • LinearMap.proj i
  have applyL (z : Fin n → ℝ) : L z = (∑ j, z j) - n * z i := by simp [L, LinearMap.sum_apply]
  have proper : LinearMap.ker L ≠ ⊤ := by
    intro heq
    have hi : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := heq ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, applyL] at hi
    simp [Pi.single_apply] at hi
    linarith
  have hnul := ac (Measure.addHaar_submodule volume (LinearMap.ker L) proper)
  have hker : ∀ᵐ z ∂gaussSamples n, z ∉ LinearMap.ker L :=
    ae_iff.mpr (measure_mono_null (fun _ hz => not_not.mp hz) hnul)
  filter_upwards [hker] with z hz h
  apply hz
  rw [LinearMap.mem_ker, applyL, sub_eq_zero, mul_comm]
  exact ((eq_div_iff npos.ne').mp h).symm

/-- Reflection reverses the two sides because ties have zero probability. -/
theorem ae_above_neg {n : ℕ} (hn : 2 ≤ n) : ∀ᵐ z ∂gaussSamples n, above (-z) = (above z)ᶜ := by
  filter_upwards [ae_samples_no_ties hn] with z hz
  ext i
  simp only [above, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Pi.neg_apply,
    Finset.sum_neg_distrib, neg_div, neg_lt_neg_iff, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hz i)⟩

/-- Reflection of all sample values preserves their joint law. -/
theorem map_neg_gaussSamples (n : ℕ) : (gaussSamples n).map (fun z => -z) = gaussSamples n := by
  unfold gaussSamples
  change (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => -z i) = _
  rw [Measure.pi_map_pi (f := fun (_ : Fin n) (x : ℝ) => -x) (fun _ => measurable_neg.aemeasurable)]
  simp only [gaussianReal_map_neg, neg_zero]

/-- David's probabilities for complementary counts agree. -/
theorem youden_symm {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) : youden n (n-k) = youden n k := by
  unfold youden
  conv_lhs => rw [← map_neg_gaussSamples n, Measure.map_apply measurable_neg (measurableSet_card_above n _)]
  apply measure_congr
  filter_upwards [ae_above_neg hn] with z hz
  change (above (-z)).card = n-k ↔ (above z).card = k
  rw [hz, Finset.card_compl, Fintype.card_fin]
  have hcard := (above z).card_le_univ
  rw [Fintype.card_fin] at hcard
  omega

/-- Almost surely at least one observation exceeds the mean. -/
theorem youden_zero {n : ℕ} (hn : 2 ≤ n) : youden n 0 = 0 := by
  have npos : 0 < n := by omega
  have nreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr npos.ne'
  have h : ∀ᵐ z ∂gaussSamples n, (above z).card ≠ 0 := by
    filter_upwards [ae_samples_no_ties hn] with z hz empty
    have below (i : Fin n) : z i < (∑ j, z j) / (n : ℝ) := by
      have hi : i ∉ above z := by rw [Finset.card_eq_zero.mp empty]; simp
      exact lt_of_le_of_ne (not_lt.mp (by simpa [above] using hi)) (hz i)
    have s := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,npos⟩⟩) (fun i _ => below i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    linarith [mul_div_cancel₀ (∑ j, z j) nreal]
  simpa [youden] using ae_iff.mp h

/-- A proper linear subspace cuts out a null subset of the uniform unit sphere. -/
theorem uniformSphere_submodule_null {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E) (hK : K ≠ ⊤) :
    uniformSphereMeasure E {u : sphere (0 : E) 1 | u.val ∈ K} = 0 := by
  let S := {u : sphere (0 : E) 1 | u.val ∈ K}
  have hs : MeasurableSet S := K.isClosed_of_finiteDimensional.measurableSet.preimage measurable_subtype_coe
  have sub : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆ (K : Set E) := by
    rintro _ ⟨a, _, _, ⟨u, hu, rfl⟩, rfl⟩
    exact K.smul_mem a hu
  change uniformSphereMeasure E S = 0
  rw [uniformSphereMeasure_def, smul_apply, Measure.toSphere_apply' _ hs,
    measure_mono_null sub (Measure.addHaar_submodule volume K hK), mul_zero, smul_zero]

/-- Coordinates of the centered sample in the fixed Euclidean model of the zero-sum hyperplane. -/
def sampleProjection (d : ℕ) (z : Fin (d+2) → ℝ) : Pt (d+1) := projectRow d (toLp 2 z)

theorem sampleProjection_hasLaw (d : ℕ) : HasLaw (sampleProjection d) (stdGaussian (Pt (d+1))) (gaussSamples (d+2)) := by
  apply (HasLaw.mk (X := projectRow d) (continuous_projectRow d).aemeasurable (map_projectRow d)).comp
  exact ⟨(PiLp.continuous_toLp 2 _).aemeasurable, map_toLp_gaussSamples _⟩

/-- Any pole at the origin gives the same law for the normalized centered sample. -/
def samplePole (d : ℕ) : sphere (0 : Pt (d+1)) 1 :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp [EuclideanSpace.single, PiLp.norm_single])⟩

def sampleDirection (d : ℕ) (z : Fin (d+2) → ℝ) : sphere (0 : Pt (d+1)) 1 :=
  sphereDirection (samplePole d) (sampleProjection d z)

theorem sampleDirection_hasLaw (d : ℕ) :
    HasLaw (sampleDirection d) (uniformSphereMeasure (Pt (d+1))) (gaussSamples (d+2)) :=
  (sampleProjection_hasLaw d).sphereDirection_stdGaussian (samplePole d)

theorem map_sampleDirection (d : ℕ) :
    (gaussSamples (d+2)).map (sampleDirection d) = uniformSphereMeasure (Pt (d+1)) := (sampleDirection_hasLaw d).map_eq

/-- The original `i`-th centered coordinate is the original coordinate of the unit direction times its radius. -/
theorem sampleDirection_coordinate (d : ℕ) (z : Fin (d+2) → ℝ) (i : Fin (d+2)) :
    ‖sampleProjection d z‖ * liftRow d (sampleDirection d z).val i = z i - (∑ j, z j) / (d+2 : ℕ) := by
  calc
    _ = liftRow d (‖sampleProjection d z‖ • (sampleDirection d z).val) i := by rw [liftRow_smul]; rfl
    _ = liftRow d (sampleProjection d z) i :=
      congrArg (fun v : Pt (d+1) => liftRow d v i) (norm_smul_sphereDirection (samplePole d) (sampleProjection d z))
    _ = _ := liftRow_projectRow_apply d (toLp 2 z) i

private theorem ae_sample_signs (d : ℕ) : ∀ᵐ z ∂gaussSamples (d+2),
    ∀ i, ((∑ j, z j) / ((d+2 : ℕ) : ℝ) < z i ↔ 0 < liftRow d (sampleDirection d z).val i) ∧
      liftRow d (sampleDirection d z).val i ≠ 0 := by
  filter_upwards [ae_samples_no_ties (n := d+2) (by omega)] with z hz i
  have h := sampleDirection_coordinate d z i
  have hprod := mul_ne_zero_iff.mp (h ▸ sub_ne_zero.mpr (hz i))
  refine ⟨?_, hprod.2⟩
  rw [← sub_pos, ← h, mul_pos_iff_of_pos_left (lt_of_le_of_ne (norm_nonneg _) hprod.1.symm)]

/-- The positive coordinates of the spherical direction are exactly the observations above the mean. -/
theorem ae_positive (d : ℕ) : ∀ᵐ z ∂gaussSamples (d+2),
    above z = Finset.univ.filter fun i => 0 < liftRow d (sampleDirection d z).val i := by
  filter_upwards [ae_sample_signs d] with z hz
  ext i
  simpa only [above, Finset.mem_filter, Finset.mem_univ, true_and] using (hz i).1

theorem ae_nonzero (d : ℕ) : ∀ᵐ z ∂gaussSamples (d+2), ∀ i, liftRow d (sampleDirection d z).val i ≠ 0 :=
  (ae_sample_signs d).mono fun _ h i => (h i).2

theorem ae_uniform_liftRow_ne_zero (d : ℕ) :
    ∀ᵐ u ∂uniformSphereMeasure (Pt (d+1)), ∀ i, liftRow d u.val i ≠ 0 := by
  apply ((sampleDirection_hasLaw d).ae_iff ?_).mp (ae_nonzero d)
  apply Measurable.forall
  intro i
  exact (Measurable.eq (by fun_prop) measurable_const).not

end Youden
