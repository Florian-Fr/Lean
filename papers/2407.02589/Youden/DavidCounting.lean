module

public import Youden.Samples
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! # Comparing an oriented block probability with the exact above-mean count -/

noncomputable section
namespace Youden
open MeasureTheory ProbabilityTheory Set

/-- Probability that each of the first `n-k` observations is below the mean.
The other `k` observations are unrestricted. -/
def lowerBlockProb (n k : ℕ) : ℝ :=
  (gaussSamples n).real {z | ∀ i : Fin n, i.val < n-k → z i < (∑ j, z j)/(n:ℝ)}

/-- Sum of the oriented block probabilities over all choices of the unrestricted block. -/
def lowerBlockCount (n k : ℕ) : ℝ := (n.choose k : ℝ) * lowerBlockProb n k

theorem lowerBlockCount_nonneg (n k : ℕ) : 0 ≤ lowerBlockCount n k :=
  mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

theorem lowerBlockProb_add (m k : ℕ) :
    lowerBlockProb (m+k) k = (gaussSamples (m+k)).real
      {z | ∀ i : Fin m, z (Fin.castAdd k i) < (∑ j, z j) / ((m+k:ℕ):ℝ)} := by
  unfold lowerBlockProb
  congr 1
  ext z
  change (∀ i : Fin (m+k), i.val < m+k-k → _) ↔ _
  rw [Nat.add_sub_cancel]
  exact ⟨fun h i => h (Fin.castAdd k i) i.isLt,
    fun h i hi => h ⟨i.val,hi⟩⟩

private def freeBlock (n k : ℕ) : Finset (Fin n) :=
  (Finset.univ.map (Fin.castLEEmb (Nat.sub_le n k)))ᶜ

private theorem card_freeBlock {n k : ℕ} (hk : k ≤ n) : (freeBlock n k).card = k := by
  simp only [freeBlock, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

private theorem mem_freeBlock {n k : ℕ} (i : Fin n) :
    i ∈ freeBlock n k ↔ ¬ i.val < n-k := by
  rw [freeBlock, Finset.mem_compl]
  apply not_congr
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact j.isLt
  · exact fun hi => ⟨⟨i.val,hi⟩,Finset.mem_univ _,Fin.ext rfl⟩

private theorem measurable_above (n : ℕ) : Measurable (@above n) := by
  apply measurable_finset_iff.mpr
  intro i
  have hm : Measurable (fun z : Fin n → ℝ => (∑ j,z j)/(n:ℝ)) := by fun_prop
  simpa only [above, Finset.mem_filter, Finset.mem_univ, true_and] using hm.lt (measurable_pi_apply i)

private def covered {n : ℕ} (B : Finset (Fin n)) : Set (Fin n → ℝ) := {z | above z ⊆ B}

private theorem measurable_covered {n : ℕ} (B : Finset (Fin n)) : MeasurableSet (covered B) :=
  measurable_above n ({A : Finset (Fin n) | A ⊆ B}.toFinite.measurableSet)

/-- Coordinate exchangeability applies both to an exact sign pattern and to containment in a block. -/
private theorem block_mass_eq {n : ℕ} (A B : Finset (Fin n)) (hc : A.card = B.card) :
    (gaussSamples n).real {z | above z = A} = (gaussSamples n).real {z | above z = B} ∧
      (gaussSamples n).real (covered A) = (gaussSamples n).real (covered B) := by
  classical
  obtain ⟨e,rfl⟩ := Equiv.Perm.exists_map_finset_eq A B hc
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hp : MeasurePreserving T (gaussSamples n) (gaussSamples n) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) e
  have coord (z : Fin n → ℝ) (i : Fin n) : T z (e i) = z i :=
    MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have mean (z : Fin n → ℝ) : ∑ i, T z i = ∑ i, z i := by
    rw [← Equiv.sum_comp e (T z)]
    simp only [coord]
  have transport (z : Fin n → ℝ) : above (T z) = (above z).map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [above, mean, coord]
  have eq : T ⁻¹' {z | above z = A.map e.toEmbedding} = {z | above z = A} := by
    ext z
    change above (T z) = _ ↔ _
    rw [transport, Finset.map_inj]
    rfl
  have sub : T ⁻¹' covered (A.map e.toEmbedding) = covered A := by
    ext z
    change above (T z) ⊆ _ ↔ _
    rw [transport, Finset.map_subset_map]
    rfl
  exact ⟨congrArg ENNReal.toReal (eq ▸ hp.measure_preimage (measurableSet_above_eq _).nullMeasurableSet),
    congrArg ENNReal.toReal (sub ▸ hp.measure_preimage (measurable_covered _).nullMeasurableSet)⟩

private theorem covered_mass {n k : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n)) (hc : B.card = k) :
    (gaussSamples n).real (covered B) = lowerBlockProb n k := by
  have hkn : k ≤ n := by simpa [hc] using B.card_le_univ
  rw [(block_mass_eq B (freeBlock n k) (hc.trans (card_freeBlock hkn).symm)).2]
  apply measureReal_congr
  filter_upwards [ae_samples_no_ties hn] with z hz
  change (above z ⊆ freeBlock n k) ↔ ∀ i : Fin n, i.val < n-k → _
  have spec (i : Fin n) : i ∈ above z ↔ (∑ j,z j)/(n:ℝ) < z i := by simp [above]
  constructor
  · intro sub i hi
    exact lt_of_le_of_ne (not_lt.mp fun h => (mem_freeBlock i).mp (sub ((spec i).mpr h)) hi) (hz i)
  · intro below i hi
    exact (mem_freeBlock i).mpr fun h => (below i h).not_gt ((spec i).mp hi)

/-- The count event is the disjoint union of all relabelings of an exact sign pattern. -/
theorem youden_eq_choose_mul_mass {n k : ℕ} (B : Finset (Fin n)) (hc : B.card = k) :
    (youden n k).toReal = (n.choose k : ℝ) * (gaussSamples n).real {z | above z = B} := by
  classical
  have : IsProbabilityMeasure (gaussSamples n) := by unfold gaussSamples; infer_instance
  let blocks := (Finset.univ : Finset (Fin n)).powersetCard k
  have mem (A : Finset (Fin n)) : A ∈ blocks ↔ A.card = k := by
    simp [blocks,Finset.mem_powersetCard]
  have fibers : {z : Fin n → ℝ | (above z).card = k} = above ⁻¹' (blocks : Set _) :=
    Set.ext fun z => (mem (above z)).symm
  change (gaussSamples n).real _ = _
  rw [fibers, ← sum_measureReal_preimage_singleton blocks (fun A _ => measurableSet_above_eq A)]
  calc
    _ = ∑ _A ∈ blocks, (gaussSamples n).real {z | above z = B} :=
      Finset.sum_congr rfl fun A hA => (block_mass_eq A B (((mem A).mp hA).trans hc.symm)).1
    _ = _ := by simp [blocks,Finset.card_powersetCard]

/-- Every exact configuration contributes to its unrestricted block. -/
theorem youden_le_lowerBlockCount {n k : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n) :
    (youden n k).toReal ≤ lowerBlockCount n k := by
  have : IsProbabilityMeasure (gaussSamples n) := by unfold gaussSamples; infer_instance
  let B := freeBlock n k
  have hc : B.card = k := card_freeBlock hkn
  rw [youden_eq_choose_mul_mass B hc, lowerBlockCount, ← covered_mass hn B hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact measureReal_mono (fun z (h : above z = B) => h.le)

private theorem covered_le_exact_add {n k : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n)) (hc : B.card = k) :
    (gaussSamples n).real (covered B) ≤
      (gaussSamples n).real {z | above z = B} + k * lowerBlockProb n (k-1) := by
  classical
  have : IsProbabilityMeasure (gaussSamples n) := by unfold gaussSamples; infer_instance
  let strict := ⋃ i ∈ B, covered (B.erase i)
  have inc : covered B ⊆ {z | above z = B} ∪ strict := by
    intro z hz
    by_cases eq : above z = B
    · exact Or.inl eq
    · obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp (fun h : B ⊆ above z => eq (Finset.Subset.antisymm hz h))
      refine Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,?_⟩⟩)
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hj), hz hj⟩
  have bound : (gaussSamples n).real strict ≤ k * lowerBlockProb n (k-1) := calc
    _ ≤ ∑ i ∈ B, (gaussSamples n).real (covered (B.erase i)) := measureReal_biUnion_finset_le B _
    _ = ∑ _i ∈ B, lowerBlockProb n (k-1) :=
      Finset.sum_congr rfl fun i hi => covered_mass hn _ (by rw [Finset.card_erase_of_mem hi,hc])
    _ = _ := by simp [hc]
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add_right bound _))

/-- The overcount from a block of size `k` is covered by deleting one of its members.
The factor `n-k+1` counts the extensions of a block of size `k-1`. -/
theorem lowerBlockCount_sub_youden_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    lowerBlockCount n k - (youden n k).toReal ≤ ((n-k+1:ℕ):ℝ) * lowerBlockCount n (k-1) := by
  let B := freeBlock n k
  have hc : B.card = k := card_freeBlock hkn
  have bound := covered_le_exact_add hn B hc
  rw [covered_mass hn B hc] at bound
  have factor : (n.choose k : ℝ) * k = ((n-k+1:ℕ):ℝ) * n.choose (k-1) := by
    have h := Nat.choose_succ_right_eq n (k-1)
    rw [show k-1+1 = k by omega, show n-(k-1) = n-k+1 by omega, Nat.mul_comm _ (n-k+1)] at h
    exact_mod_cast h
  have scaled := mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ n.choose k by positivity)
  rw [lowerBlockCount, youden_eq_choose_mul_mass B hc, lowerBlockCount]
  rw [mul_add, ← mul_assoc, factor] at scaled
  linarith only [scaled, mul_assoc ((n-k+1:ℕ):ℝ) (n.choose (k-1):ℝ) (lowerBlockProb n (k-1))]

/-- The empty unrestricted block has zero mass, since some observation exceeds the mean. -/
theorem lowerBlockCount_zero {n : ℕ} (hn : 2 ≤ n) : lowerBlockCount n 0 = 0 := by
  rw [lowerBlockCount, ← covered_mass (k := 0) hn (∅ : Finset (Fin n)) rfl]
  have h : covered (∅ : Finset (Fin n)) = {z | (above z).card = 0} := by
    ext z
    simp [covered]
  rw [h]
  change (n.choose 0 : ℝ) * (youden n 0).toReal = 0
  simp [youden_zero hn]

/-- With one unrestricted observation the comparison is exact. -/
theorem lowerBlockCount_one {n : ℕ} (hn : 2 ≤ n) :
    lowerBlockCount n 1 = (youden n 1).toReal := by
  have h := lowerBlockCount_sub_youden_le hn (k := 1) (by decide) (by omega)
  rw [show 1-1=0 by decide, lowerBlockCount_zero hn, mul_zero, sub_nonpos] at h
  exact le_antisymm h (youden_le_lowerBlockCount hn (by omega))

end Youden
