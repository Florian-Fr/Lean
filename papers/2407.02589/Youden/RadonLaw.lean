module

public import Youden.Direction
public import Youden.RadonDirection
public import Youden.Samples

@[expose] public section

/-! # The sign-pattern law of the Gaussian Radon partition -/

noncomputable section

namespace Youden

open MeasureTheory Metric Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

/-- Every measurable unsigned event of the Radon direction has its uniform
sphere probability. The source is the original Gaussian configuration. -/
theorem measure_radonDirection_even (d : ℕ) (e : sphere (0 : Pt (d+1)) 1)
    {S : Set (sphere (0 : Pt (d+1)) 1)} (hs : MeasurableSet S)
    (even : ∀ u, -u ∈ S ↔ u ∈ S) :
    gaussPts (d+2) d (radonDirection d e ⁻¹' S) = uniformSphereMeasure (Pt (d+1)) S := by
  let face (w : Fin d → Pt (d+1)) := sphereDirection e (cross w)
  have meas : Measurable face := (measurable_sphereDirection e).comp (continuous_cross d).measurable
  change gaussPts (d+2) d (centeredRows d ⁻¹' (face ⁻¹' S)) = _
  rw [← Measure.map_apply (continuous_centeredRows d).measurable (meas hs), map_centeredRows]
  exact measure_crossDirection_even d e hs even

theorem ae_radonDirection_nonzero (d : ℕ) (e : sphere (0 : Pt (d+1)) 1) :
    ∀ᵐ x ∂gaussPts (d+2) d, ∀ i, liftRow d (radonDirection d e x).val i ≠ 0 := by
  let bad : Set (sphere (0 : Pt (d+1)) 1) := ⋃ i : Fin (d+2), {u | liftRow d u.val i = 0}
  have bad_iff (u) : u ∈ bad ↔ ∃ i, liftRow d u.val i = 0 := mem_iUnion
  have m : MeasurableSet bad :=
    MeasurableSet.iUnion fun i => (isClosed_eq (continuous_liftCoord d i) continuous_const).measurableSet
  have even (u) : -u ∈ bad ↔ u ∈ bad := by
    simp only [bad_iff, coe_neg_sphere, liftRow_neg, PiLp.neg_apply, neg_eq_zero]
  have null : uniformSphereMeasure (Pt (d+1)) bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_uniform_liftRow_ne_zero d] with u hu h
    obtain ⟨i,hi⟩ := (bad_iff u).mp h
    exact hu i hi
  have zero := (measure_radonDirection_even d e m even).trans null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with x hx i hi
  exact hx ((bad_iff _).mpr ⟨i,hi⟩)

theorem ae_centered_cross_ne_zero (d : ℕ) :
    ∀ᵐ x ∂gaussPts (d+2) d, cross (centeredRows d x) ≠ 0 := by
  have full := ae_cross_ne_zero d
  rw [← map_centeredRows d] at full
  exact ae_of_ae_map (continuous_centeredRows d).measurable.aemeasurable full

/-- Almost surely each of the subfamilies of size d+1 is affinely independent. -/
theorem ae_genPos (d : ℕ) : ∀ᵐ x ∂gaussPts (d+2) d, GenPos x := by
  let e := sampleDirection d 0
  filter_upwards [ae_radonDirection_nonzero d e, ae_centered_cross_ne_zero d] with x nz full
  exact genPos_of_span nz (radonDirection_spans d e x full).2

/-- On one full-measure set the same direction characterizes all Radon sides. -/
theorem ae_radon_iff_direction (d : ℕ) (e : sphere (0 : Pt (d+1)) 1) :
    ∀ᵐ x ∂gaussPts (d+2) d, ∀ A, IsRadonPartition x A ↔
      A = directionPositive d (radonDirection d e x) ∨ A = directionNegative d (radonDirection d e x) := by
  filter_upwards [ae_radonDirection_nonzero d e, ae_centered_cross_ne_zero d] with x nz full A
  obtain ⟨rel,spans⟩ := radonDirection_spans d e x full
  exact radon_iff_sign_of_span rel nz spans

/-- The Gaussian configuration has a unique unordered Radon partition almost surely. -/
theorem ae_radon_unique (d : ℕ) :
    ∀ᵐ x ∂gaussPts (d+2) d, ∀ A B, IsRadonPartition x A → IsRadonPartition x B → B=A ∨ B=Aᶜ := by
  filter_upwards [ae_genPos d] with x hx A B hA hB
  exact radon_unique hx hA hB

/-- Lemma 9 in the sign-pattern form for an arbitrary family of sides. This
retains the law of the entire unordered partition, including dependencies
between different side events. -/
theorem partition_law (d : ℕ) (F : Set (Finset (Fin (d+2)))) :
    gaussPts (d+2) d {x | ∃ A ∈ F, IsRadonPartition x A} =
    gaussSamples (d+2) {z | above z ∈ F ∨ (above z)ᶜ ∈ F} := by
  let e := sampleDirection d 0
  let S : Set (sphere (0 : Pt (d+1)) 1) := directionPositive d ⁻¹' F ∪ directionNegative d ⁻¹' F
  have fm : MeasurableSet F := F.toFinite.measurableSet
  have sm : MeasurableSet S := ((measurable_directionPositive d) fm).union ((measurable_directionNegative d) fm)
  have even (u) : -u ∈ S ↔ u ∈ S := by
    change (_ ∈ F ∨ _ ∈ F) ↔ (_ ∈ F ∨ _ ∈ F)
    rw [directionPositive_neg, directionNegative_neg, or_comm]
  calc
    _ = gaussPts (d+2) d (radonDirection d e ⁻¹' S) := by
      apply measure_congr
      filter_upwards [ae_radon_iff_direction d e] with x hx
      change (∃ A ∈ F, IsRadonPartition x A) ↔ _ ∈ F ∨ _ ∈ F
      simp_rw [hx]
      exact ⟨fun ⟨_,h,h'⟩ => h'.elim (fun he => Or.inl (he ▸ h)) (fun he => Or.inr (he ▸ h)),
        fun h => h.elim (fun hp => ⟨_,hp,Or.inl rfl⟩) (fun hn => ⟨_,hn,Or.inr rfl⟩)⟩
    _ = uniformSphereMeasure (Pt (d+1)) S := measure_radonDirection_even d e sm even
    _ = gaussSamples (d+2) (sampleDirection d ⁻¹' S) :=
      ((sampleDirection_hasLaw d).measure_eq (p:=fun u => u ∈ S) sm).symm
    _ = _ := by
      apply measure_congr
      filter_upwards [ae_positive d, ae_nonzero d] with z pos nz
      change (directionPositive _ _ ∈ F ∨ directionNegative _ _ ∈ F) ↔ _
      change above z = directionPositive d (sampleDirection d z) at pos
      rw [directionNegative_eq_compl _ _ nz, ← pos]

/-- For any particular subset, its Radon probability equals the probability
that it is the above-mean set or its complement. -/
theorem radon_law {d : ℕ} (A : Finset (Fin (d+2))) :
    gaussPts (d+2) d {x | IsRadonPartition x A} =
    gaussSamples (d+2) {z | above z = A ∨ above z = Aᶜ} := by
  have eq (B : Finset (Fin (d+2))) : Bᶜ = A ↔ B = Aᶜ := by
    constructor
    · intro h
      rw [← h, compl_compl]
    · intro h
      rw [h, compl_compl]
  simpa only [mem_singleton_iff, exists_eq_left, eq] using partition_law d {A}

/-- The smaller Radon side has the same law as the smaller Youden side. -/
theorem smallSide_law (d k : ℕ) : gaussPts (d+2) d (smallSideEq d k) =
    gaussSamples (d+2) {z | min (above z).card (d+2-(above z).card) = k} := by
  let F : Set (Finset (Fin (d+2))) := {A | min A.card (d+2-A.card) = k}
  have point (A : Finset (Fin (d+2))) : Aᶜ ∈ F ↔ A ∈ F := by
    have size := A.card_le_univ
    simp only [Fintype.card_fin] at size
    simp only [F, mem_ofPred_eq, Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self size, min_comm]
  simpa only [F, smallSideEq, and_comm, mem_ofPred_eq, point, or_self] using partition_law d F

end Youden
