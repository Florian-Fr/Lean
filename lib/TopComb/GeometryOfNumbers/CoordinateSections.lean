module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TopComb.GeometryOfNumbers.FullyShiftedBodies

/-!
# Coordinate sections of anti-blocking bodies

For a finite set `S` of coordinates of `ℝ^ι` and a set `B` in `ℝ^ι` let `B_S` be the section of `B`
with the coordinate subspace `ℝ^S`.

* `coordSection S B`, `sectionVolume S B`: the section as a subset of `ℝ^S` and its volume;
* `IsAntiBlocking.coordSection`, `IsFullyShifted.coordSection`: the sections of an anti-blocking
  (fully shifted) body have the same property;
* `intercept_mul_sectionVolume_le`: `a_j * vol B_S ≤ (|S| + 1) * vol B_{S ∪ j}`, the volume of a
  pyramid over `B_S` with the apex `a_j e_j`;
* `IsAntiBlocking.sectionVolume_mul_prod_le`: **the comparison of the volumes of a section and of
  the body**;
* `volume_inter_coord_le_one`: the part of `B` with `x j ≤ 1` has at most the volume of the section
  with `x j = 0`.

## References

* J. Wang, F. Xue, *Bounds for lattice points in terms of volume and successive minima*
  (arXiv:2610.41125), Lemma 4.3.
-/

@[expose] public section

open Set Function MeasureTheory
open scoped ENNReal Pointwise

namespace TopComb.GeometryOfNumbers

variable {ι : Type*} {B : Set (ι → ℝ)}

section DecidableEq

variable [DecidableEq ι] {S : Finset ι} {j : ι}

/-- The extension of a vector in `ℝ^S` by `0`. -/
def extendZero (S : Finset ι) (y : S → ℝ) : ι → ℝ := fun i => if h : i ∈ S then y ⟨i, h⟩ else 0

/-- The section of `B` with the coordinate subspace of `S`, as a subset of `ℝ^S`: the vectors `y`
whose extension by `0` belongs to `B`. -/
def coordSection (S : Finset ι) (B : Set (ι → ℝ)) : Set (S → ℝ) := {y | extendZero S y ∈ B}

/-- The volume of the section of `B` with the coordinate subspace of `S`. -/
noncomputable def sectionVolume (S : Finset ι) (B : Set (ι → ℝ)) : ℝ :=
  volume.real (coordSection S B)

theorem extendZero_apply (y : S → ℝ) (i : ι) :
    extendZero S y i = if h : i ∈ S then y ⟨i, h⟩ else 0 := rfl

theorem updateFinset_zero (y : S → ℝ) : updateFinset (0 : ι → ℝ) S y = extendZero S y := by
  ext i; simp [updateFinset, extendZero]

theorem extendZero_linear (a b : ℝ) (y z : S → ℝ) :
    extendZero S (a • y + b • z) =
      a • extendZero S y + b • extendZero S z := by
  ext i
  simp only [extendZero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem continuous_extendZero (S : Finset ι) :
    Continuous fun y : S → ℝ => extendZero S y := by
  refine continuous_pi fun i => ?_
  simp only [extendZero_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem extendZero_single (i : S) (r : ℝ) :
    extendZero S (Pi.single i r) = Pi.single (i : ι) r := by
  ext k
  rw [extendZero_apply]
  by_cases hk : k = i
  · subst hk; simp
  · by_cases hkS : k ∈ S
    · have : (⟨k, hkS⟩ : S) ≠ i := fun h => hk (congrArg Subtype.val h)
      simp [hkS, hk, this]
    · simp [hkS, hk]

/-- **The sections of an anti-blocking body are anti-blocking bodies.** -/
theorem IsAntiBlocking.coordSection [Fintype ι] (hB : IsAntiBlocking B) (S : Finset ι) :
    IsAntiBlocking (coordSection S B) := by
  have hcl : IsClosed (GeometryOfNumbers.coordSection S B) :=
    hB.isCompact.isClosed.preimage (continuous_extendZero S)
  have hconv : Convex ℝ (GeometryOfNumbers.coordSection S B) := fun y hy z hz a b ha hb hab => by
    change extendZero S _ ∈ B
    rw [extendZero_linear]
    exact hB.convex hy hz ha hb hab
  have hmem (y : S → ℝ) (hy : y ∈ GeometryOfNumbers.coordSection S B) (i : S) :
      extendZero S y i = y i := by simp [extendZero_apply]
  have hnonneg : ∀ y ∈ GeometryOfNumbers.coordSection S B, 0 ≤ y := fun y hy i => by
    have := hB.nonneg _ hy i
    rwa [hmem y hy i] at this
  have hle : ∀ y ∈ GeometryOfNumbers.coordSection S B, ∀ z, 0 ≤ z → z ≤ y →
      z ∈ GeometryOfNumbers.coordSection S B := fun y hy z hz hzy => by
    refine hB.mem_of_le _ hy _ (fun i => ?_) fun i => ?_
    all_goals
      simp only [extendZero_apply, Pi.zero_apply]
      split_ifs with h
    · exact hz ⟨i, h⟩
    · exact le_rfl
    · exact hzy ⟨i, h⟩
    · exact le_rfl
  refine ⟨hconv, ?_, ?_, hnonneg, hle⟩
  · obtain ⟨R, hR⟩ := hB.isCompact.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded hcl
      (isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => ?_⟩)
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hy)
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_
    rw [← hmem y hy i]
    exact (norm_le_pi_norm _ _).trans (hR _ hy)
  · obtain ⟨x, hx⟩ := hB.interior_nonempty
    obtain ⟨h1, ε, hε, h2⟩ := hB.mem_interior_iff.1 hx
    refine ⟨fun i => x i, mem_interior.2 ⟨Set.univ.pi fun i => Ioo 0 (x i + ε), fun y hy => ?_,
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, fun i _ => ⟨h1 i, by linarith⟩⟩⟩
    refine hB.mem_of_le _ h2 _ (fun i => ?_) fun i => ?_
    all_goals
      simp only [extendZero_apply, Pi.zero_apply]
      split_ifs with h
    · exact (hy ⟨i, h⟩ trivial).1.le
    · exact le_rfl
    · exact (hy ⟨i, h⟩ trivial).2.le
    · linarith [h1 i]

/-- The intercepts of a section are intercepts of the body. -/
theorem IsAntiBlocking.intercept_coordSection [Fintype ι] (hB : IsAntiBlocking B) (i : S) :
    intercept (GeometryOfNumbers.coordSection S B) i = intercept B i := by
  have hS := hB.coordSection S
  refine eq_of_forall_le_iff fun r => ?_
  rcases lt_or_ge r 0 with hr | hr
  · exact iff_of_true (hr.le.trans (hS.intercept_nonneg i)) (hr.le.trans (hB.intercept_nonneg i))
  · rw [← hS.single_mem_iff hr, ← hB.single_mem_iff hr, ← extendZero_single]
    rfl

/-! ### Volumes of sections -/

/-- The integral over the coordinates in `S` of the indicator function of `B` at the point `x` is
the volume of a parallel section. -/
theorem lmarginal_indicator (hB : MeasurableSet B) (S : Finset ι) (x : ι → ℝ) :
    (∫⋯∫⁻_S, B.indicator 1 ∂fun _ => volume) x = volume {y : S → ℝ | updateFinset x S y ∈ B} := by
  have h : MeasurableSet {y : S → ℝ | updateFinset x S y ∈ B} :=
    hB.preimage measurable_updateFinset
  rw [← lintegral_indicator_one h]
  rfl

theorem sectionVolume_empty (h0 : 0 ∈ B) : sectionVolume ∅ B = 1 := by
  have h : coordSection ∅ B = univ := eq_univ_of_forall fun y => by
    change extendZero ∅ y ∈ B
    rwa [← updateFinset_zero, updateFinset_empty]
  rw [sectionVolume, h, Measure.real, volume_pi, Measure.pi_of_empty]
  simp

section Fintype

variable [Fintype ι]

theorem sectionVolume_univ (hB : MeasurableSet B) :
    sectionVolume Finset.univ B = volume.real B := by
  have h := lmarginal_indicator hB Finset.univ 0
  rw [lmarginal_univ, ← volume_pi, lintegral_indicator_one hB] at h
  simp only [updateFinset_zero] at h
  rw [sectionVolume, Measure.real, Measure.real, h]
  rfl

omit [Fintype ι] in
private theorem volume_coordSection_insert (hB : MeasurableSet B) (hj : j ∉ S) :
    volume (coordSection (insert j S) B) =
      ∫⁻ t, volume {y : S → ℝ | updateFinset (update (0 : ι → ℝ) j t) S y ∈ B} := by
  have h := lmarginal_insert (μ := fun _ => volume) (B.indicator 1)
    (measurable_one.indicator hB) hj 0
  rw [lmarginal_indicator hB] at h
  simp only [lmarginal_indicator hB, updateFinset_zero] at h
  exact h

private theorem lintegral_pow_one_sub {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫⁻ t in Icc 0 a, ENNReal.ofReal ((1 - t / a) ^ k) = ENNReal.ofReal (a / (k + 1)) := by
  have h1 : ∫ t in Icc 0 a, (1 - t / a) ^ k = a / (k + 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le]
    have h2 := intervalIntegral.integral_comp_sub_div (a := 0) (b := a) (fun u : ℝ => u ^ k)
      ha.ne' 1
    rw [h2]
    simp [ha.ne', div_eq_mul_inv]
  rw [← h1, ofReal_integral_eq_lintegral_ofReal]
  · exact (by fun_prop : Continuous fun t : ℝ => (1 - t / a) ^ k).continuousOn.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have : t / a ≤ 1 := (div_le_one ha).2 ht.2
    exact pow_nonneg (by linarith) k

/-- **The volume of a pyramid** over the section `B_S` with the apex `a_j e_j`, where `a_j` is the
`j`-th intercept: `a_j * vol B_S ≤ (|S| + 1) * vol B_{S ∪ j}`. -/
theorem IsAntiBlocking.intercept_mul_sectionVolume_le (hB : IsAntiBlocking B) (hj : j ∉ S) :
    intercept B j * sectionVolume S B ≤ (S.card + 1) * sectionVolume (insert j S) B := by
  have ha := hB.intercept_pos j
  set a := intercept B j
  have hBm := hB.isCompact.measurableSet
  have hfin (T : Finset ι) : volume (GeometryOfNumbers.coordSection T B) ≠ ∞ :=
    (hB.coordSection T).isCompact.measure_lt_top.ne
  have h1 : ENNReal.ofReal (a / (S.card + 1)) * volume (GeometryOfNumbers.coordSection S B) ≤
      volume (GeometryOfNumbers.coordSection (insert j S) B) := by
    rw [volume_coordSection_insert hBm hj, ← lintegral_pow_one_sub ha, ← lintegral_mul_const']
    swap
    · exact hfin S
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans
        (setLIntegral_le_lintegral _ _)
    have h2 : 0 ≤ 1 - t / a := by
      have : t / a ≤ 1 := (div_le_one ha).2 ht.2
      linarith
    have h3 : (1 - t / a) • GeometryOfNumbers.coordSection S B ⊆
        {y : S → ℝ | updateFinset (update (0 : ι → ℝ) j t) S y ∈ B} := by
      rintro _ ⟨y, hy, rfl⟩
      have h4 := hB.convex hy (hB.isGreatest_intercept j).1.2 h2 (b := t / a)
        (div_nonneg ht.1 ha.le) (by ring)
      change updateFinset (update (0 : ι → ℝ) j t) S _ ∈ B
      convert h4 using 1
      ext i
      by_cases hi : i ∈ S
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [updateFinset, extendZero, hi, hij]
      · by_cases hij : i = j
        · subst hij; simp [updateFinset, extendZero, hi, a, ha.ne']
        · simp [updateFinset, extendZero, hi, hij]
    refine le_trans (le_of_eq ?_) (measure_mono h3)
    rw [Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      abs_of_nonneg (pow_nonneg h2 _)]
  have h2 := ENNReal.toReal_mono (hfin _) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at h2
  rw [sectionVolume, sectionVolume, mul_comm ((S.card : ℝ) + 1)]
  exact h2

/-- **Comparison of the volumes of a section and of the body**:
`|S|! * vol B_S * ∏_{j ∉ S} a_j ≤ n! * vol B`. -/
theorem IsAntiBlocking.sectionVolume_mul_prod_le (hB : IsAntiBlocking B) (S : Finset ι) :
    (S.card.factorial : ℝ) * sectionVolume S B * ∏ j ∈ Sᶜ, intercept B j ≤
      (Fintype.card ι).factorial * volume.real B := by
  have key (T : Finset ι) (hT : Disjoint S T) :
      (S.card.factorial : ℝ) * sectionVolume S B * ∏ j ∈ T, intercept B j ≤
        (S ∪ T).card.factorial * sectionVolume (S ∪ T) B := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have h1 := Finset.disjoint_insert_right.1 hT
      have h2 : j ∉ S ∪ T := by simp [hj, h1.1]
      rw [Finset.prod_insert hj, Finset.union_insert, Finset.card_insert_of_notMem h2]
      calc _ = intercept B j * (S.card.factorial * sectionVolume S B * ∏ j ∈ T, intercept B j) := by
            ring
        _ ≤ intercept B j * ((S ∪ T).card.factorial * sectionVolume (S ∪ T) B) :=
            mul_le_mul_of_nonneg_left (ih h1.2) (hB.intercept_nonneg j)
        _ = (S ∪ T).card.factorial * (intercept B j * sectionVolume (S ∪ T) B) := by ring
        _ ≤ (S ∪ T).card.factorial *
            (((S ∪ T).card + 1) * sectionVolume (insert j (S ∪ T)) B) :=
            mul_le_mul_of_nonneg_left (hB.intercept_mul_sectionVolume_le h2) (Nat.cast_nonneg _)
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  have h := key Sᶜ disjoint_compl_right
  rwa [Finset.union_compl, sectionVolume_univ hB.isCompact.measurableSet, Finset.card_univ] at h

/-- The part of `B` with `x j ≤ 1` has at most the volume of the section with `x j = 0`. -/
theorem IsAntiBlocking.volume_inter_coord_le_one (hB : IsAntiBlocking B) (j : ι) :
    volume.real (B ∩ {x | x j ≤ 1}) ≤ sectionVolume (Finset.univ.erase j) B := by
  have hBm : MeasurableSet (B ∩ {x | x j ≤ 1}) :=
    hB.isCompact.measurableSet.inter (measurableSet_le (measurable_pi_apply j) measurable_const)
  have hj : j ∉ (Finset.univ : Finset ι).erase j := by simp
  have h1 := volume_coordSection_insert hBm hj
  rw [Finset.insert_erase (Finset.mem_univ j)] at h1
  have h2 : volume (GeometryOfNumbers.coordSection Finset.univ (B ∩ {x | x j ≤ 1})) ≤
      volume (GeometryOfNumbers.coordSection (Finset.univ.erase j) B) := by
    rw [h1]
    calc _ ≤ ∫⁻ t, (Icc (0 : ℝ) 1).indicator
          (fun _ => volume (GeometryOfNumbers.coordSection (Finset.univ.erase j) B)) t := by
          refine lintegral_mono fun t => ?_
          by_cases ht : t ∈ Icc (0 : ℝ) 1
          · rw [indicator_of_mem ht]
            refine measure_mono fun y hy => ?_
            refine hB.mem_of_le _ hy.1 _ (fun i => ?_) fun i => ?_
            all_goals
              have h3 := hB.nonneg _ hy.1 i
              by_cases hi : i = j
              · subst hi; simp [updateFinset, extendZero, ht.1]
              · simp only [updateFinset, extendZero, Finset.mem_erase, ne_eq, hi, not_false_eq_true,
                  Finset.mem_univ, and_self, dite_true, Pi.zero_apply] at h3 ⊢
                first | exact h3 | exact le_rfl
          · rw [indicator_of_notMem ht, nonpos_iff_eq_zero]
            refine measure_mono_null (fun y hy => ht ?_) measure_empty
            have h3 := hB.nonneg _ hy.1 j
            have h4 := hy.2
            simp only [updateFinset, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
              dite_false, update_self, Pi.zero_apply, Set.mem_ofPred_eq] at h3 h4
            exact ⟨h3, h4⟩
      _ = _ := by rw [lintegral_indicator measurableSet_Icc]; simp
  rw [← sectionVolume_univ hBm]
  exact ENNReal.toReal_mono (hB.coordSection _).isCompact.measure_lt_top.ne h2

end Fintype

end DecidableEq

/-- **The sections of a fully shifted body are fully shifted.** -/
theorem IsFullyShifted.coordSection [LinearOrder ι] [Fintype ι] (hB : IsFullyShifted B)
    (S : Finset ι) : IsFullyShifted (coordSection S B) := by
  refine ⟨hB.toIsAntiBlocking.coordSection S, fun y hy i j hij τ h0 hτ => ?_⟩
  have h := hB.transfer_mem _ hy i j hij τ h0 (by simpa [extendZero_apply] using hτ)
  change extendZero S _ ∈ B
  convert h using 1
  ext k
  by_cases hk : k ∈ S
  · simp [extendZero_apply, hk, Pi.single_apply, Subtype.ext_iff]
  · have h1 : k ≠ i := fun h => hk (h ▸ i.2)
    have h2 : k ≠ j := fun h => hk (h ▸ j.2)
    simp [extendZero_apply, hk, h1, h2]

end TopComb.GeometryOfNumbers
