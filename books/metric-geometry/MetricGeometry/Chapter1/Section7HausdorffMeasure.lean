module

public import MetricGeometry.Chapter1.Section4LipschitzMaps
public import MetricGeometry.Chapter1.Section5CompleteSpaces
public import MetricGeometry.Chapter1.Section6CompactSpaces
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Chapter 1, Section 7: measures and Hausdorff measure

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 1.7.1–1.7.3, pp. 17–22.

* `coveringMeasure d ε S`: the infimum `μ_{d,ε}(S)` of the `d`-weights `∑ (diam Sᵢ) ^ d` of the
  finite or countable coverings of `S` by sets of diameter less than `ε`. As in the book, a set of
  diameter `0` has the weight `1` if `d = 0`.
* The `d`-dimensional Hausdorff measure of the book is `C(d) · lim_{ε → 0} μ_{d,ε}`. The measure
  `μH[d]` of Mathlib is this limit, with the constant `1`. For an integer `n` the measure `μHE[n]`
  of Mathlib has the constant `C(n)` of the book: the unit cube of `ℝⁿ` has measure `1`. Statements
  that do not depend on the constant are given for `μH[d]`.
-/

@[expose] public section

open Set Filter MeasureTheory Measure
open scoped ENNReal NNReal Topology Function

namespace MetricGeometry

/-! ### Measures -/

/-- **Definition 1.7.1** (p. 17): a set `𝒜` of subsets of `X` that contains `∅` and `X`,
differences, and finite or countable unions is the set of the measurable sets of a
`MeasurableSpace`, and conversely. -/
theorem definition_1_7_1 {X : Type*} (𝒜 : Set (Set X)) :
    (∃ m : MeasurableSpace X, ∀ A, MeasurableSet[m] A ↔ A ∈ 𝒜) ↔ (∅ ∈ 𝒜 ∧ univ ∈ 𝒜) ∧
      (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A \ B ∈ 𝒜) ∧
        ∀ (I : Set ℕ) (A : ℕ → Set X), (∀ i ∈ I, A i ∈ 𝒜) → ⋃ i ∈ I, A i ∈ 𝒜 := by
  constructor
  · rintro ⟨m, hm⟩
    simp only [← hm]
    exact ⟨⟨.empty, .univ⟩, fun A hA B hB => hA.diff hB, fun I A hA =>
      .biUnion I.to_countable hA⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    refine ⟨{ MeasurableSet' := (· ∈ 𝒜)
              measurableSet_empty := h0
              measurableSet_compl := fun A hA => ?_
              measurableSet_iUnion := fun A hA => ?_ }, fun A => Iff.rfl⟩
    · rw [compl_eq_univ_sdiff]
      exact h2 _ h1 _ hA
    · simpa using h3 univ A fun i _ => hA i

/-- **Remark 1.7.2** (p. 17): a σ-algebra contains the intersections of countable collections of its
elements. -/
theorem remark_1_7_2 {X : Type*} [MeasurableSpace X] {A : ℕ → Set X}
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet (⋂ i, A i) :=
  .iInter hA

/-- **Definition 1.7.3** (p. 17): a nonnegative function `μ` on a σ-algebra with `μ(∅) = 0` that is
additive for sequences of disjoint sets is the restriction of a unique `Measure`. -/
theorem definition_1_7_3 {X : Type*} [MeasurableSpace X] (μ : {A : Set X // MeasurableSet A} → ℝ≥0∞)
    (h0 : μ ⟨∅, .empty⟩ = 0)
    (h1 : ∀ (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i)), Pairwise (Disjoint on A) →
      μ ⟨⋃ i, A i, .iUnion hA⟩ = ∑' i, μ ⟨A i, hA i⟩) :
    ∃! ν : Measure X, ∀ (A : Set X) (hA : MeasurableSet A), ν A = μ ⟨A, hA⟩ := by
  refine ⟨Measure.ofMeasurable (fun A hA => μ ⟨A, hA⟩) h0 h1, fun A hA =>
    Measure.ofMeasurable_apply A hA, fun ν hν => Measure.ext fun A hA => ?_⟩
  rw [hν A hA, Measure.ofMeasurable_apply A hA]

section Continuity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- **Exercise 1.7.4** (a) (p. 18): continuity of measures from below. -/
theorem exercise_1_7_4_a {A : ℕ → Set X} (h : ∀ i, A i ⊆ A (i + 1)) :
    Monotone (fun i => μ (A i)) ∧ Tendsto (fun i => μ (A i)) atTop (𝓝 (μ (⋃ i, A i))) :=
  have hm : Monotone A := monotone_nat_of_le_succ h
  ⟨fun _ _ hij => measure_mono (hm hij), tendsto_measure_iUnion_atTop hm⟩

/-- **Exercise 1.7.4** (b) (p. 18): continuity of measures from above, if `μ(A₁) < ∞`. -/
theorem exercise_1_7_4_b {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ i, A (i + 1) ⊆ A i) (h0 : μ (A 0) < ∞) :
    Antitone (fun i => μ (A i)) ∧ Tendsto (fun i => μ (A i)) atTop (𝓝 (μ (⋂ i, A i))) :=
  have hm : Antitone A := antitone_nat_of_succ_le h
  ⟨fun _ _ hij => measure_mono (hm hij),
    tendsto_measure_iInter_atTop (fun i => (hA i).nullMeasurableSet) hm ⟨0, h0.ne⟩⟩

/-- **Exercise 1.7.4** (c) (p. 18): the assumption `μ(A₁) < ∞` is essential: the half-lines `[i, ∞)`
have infinite measure and their intersection is empty. -/
theorem exercise_1_7_4_c : (∀ i : ℕ, Ici ((i + 1 : ℕ) : ℝ) ⊆ Ici (i : ℝ)) ∧
    ¬Tendsto (fun i : ℕ => volume (Ici (i : ℝ))) atTop (𝓝 (volume (⋂ i : ℕ, Ici (i : ℝ)))) := by
  refine ⟨fun i => (exercise_1_5_4_example.1 i).2.2, fun h => ?_⟩
  simp only [exercise_1_5_4_example.2, measure_empty, Real.volume_Ici, tendsto_const_nhds_iff] at h
  exact ENNReal.top_ne_zero h

end Continuity

/-- Section 1.7.1 (p. 18): for a collection `𝒮` of subsets of `X` there is a unique minimal
σ-algebra that contains `𝒮`. -/
theorem existsUnique_minimal_measurableSpace {X : Type*} (𝒮 : Set (Set X)) :
    ∃! m : MeasurableSpace X, IsLeast {m | ∀ A ∈ 𝒮, MeasurableSet[m] A} m :=
  ⟨.generateFrom 𝒮, ⟨fun _ hA => .basic _ hA, fun _ hm => MeasurableSpace.generateFrom_le hm⟩,
    fun _ hm => hm.unique ⟨fun _ hA => .basic _ hA, fun _ hm => MeasurableSpace.generateFrom_le hm⟩⟩

/-! ### Lebesgue measure -/

/-- The unit cube `[0, 1]ⁿ` in `ℝⁿ`. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Icc 0 1}

theorem unitCube_eq_preimage (n : ℕ) :
    unitCube n = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi]

theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  rw [unitCube_eq_preimage]
  exact (PiLp.homeomorph 2 fun _ : Fin n => ℝ).isCompact_preimage.2
    (isCompact_univ_pi fun _ => isCompact_Icc)

theorem interior_unitCube_nonempty (n : ℕ) : (interior (unitCube n)).Nonempty := by
  have h : IsOpen (WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1) :
      Set (EuclideanSpace ℝ (Fin n))) :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  refine ⟨WithLp.toLp 2 fun _ => 1 / 2, mem_interior.2 ⟨_, ?_, h, ?_⟩⟩
  · rw [unitCube_eq_preimage]
    exact preimage_mono (pi_mono fun _ _ => Ioo_subset_Icc_self)
  · intro i _
    norm_num

theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp

/-- The remark after **Theorem 1.7.5** (p. 18): a Borel measure on `ℝⁿ` that is invariant under
translations and has a finite value on the unit cube is a multiple of the Lebesgue measure. -/
theorem theorem_1_7_5_multiple {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ v A, μ ((v + ·) '' A) = μ A) (h : μ (unitCube n) ≠ ∞) :
    μ = μ (unitCube n) • volume := by
  have hinv : μ.IsAddLeftInvariant := ⟨fun v => Measure.ext fun A hA => by
    have h1 := hμ v ((v + ·) ⁻¹' A)
    rw [image_preimage_eq _ (add_left_surjective v)] at h1
    rw [Measure.map_apply (measurable_const_add v) hA, h1]⟩
  have hfin : IsFiniteMeasureOnCompacts μ := ⟨fun K hK =>
    measure_lt_top_of_isCompact_of_isAddLeftInvariant' (interior_unitCube_nonempty n) h hK⟩
  let K : TopologicalSpace.PositiveCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨unitCube n, isCompact_unitCube n⟩, interior_unitCube_nonempty n⟩
  have h1 : volume = addHaarMeasure K :=
    ((addHaarMeasure_eq_iff K volume).2 (volume_unitCube n)).symm
  rw [h1]
  exact addHaarMeasure_unique μ K

/-- **Theorem 1.7.5** (p. 18): there is a unique Borel measure on `ℝⁿ` that is invariant under
parallel translations and has the value `1` on the unit cube, the Lebesgue measure. -/
theorem theorem_1_7_5 (n : ℕ) : ∃! μ : Measure (EuclideanSpace ℝ (Fin n)),
    (∀ v A, μ ((v + ·) '' A) = μ A) ∧ μ (unitCube n) = 1 := by
  refine ⟨volume, ⟨fun v A => ?_, volume_unitCube n⟩, fun μ hμ => ?_⟩
  · simp
  · rw [theorem_1_7_5_multiple μ hμ.1 (by rw [hμ.2]; exact ENNReal.one_ne_top), hμ.2, one_smul]

/-- **Exercise 1.7.6** 1. (p. 18): the Lebesgue measure is invariant under isometries of `ℝⁿ`. -/
theorem exercise_1_7_6_1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Isometry f) (A : Set (EuclideanSpace ℝ (Fin n))) : volume (f '' A) = volume A := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hf.euclideanHausdorffMeasure_image]

/-- **Exercise 1.7.6** 2. (p. 18): a linear map `L` multiplies the Lebesgue measure by `|det L|`. -/
theorem exercise_1_7_6_2 {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume (L '' A) = ENNReal.ofReal |LinearMap.det L| * volume A :=
  Measure.addHaar_image_linearMap volume L A

/-- **Exercise 1.7.6** 2. (p. 18): a homothety with coefficient `C` multiplies the Lebesgue measure
by `Cⁿ`. -/
theorem exercise_1_7_6_2_homothety {n : ℕ} {C : ℝ} (hC : 0 < C)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((C • ·) '' A) = ENNReal.ofReal (C ^ n) * volume A := by
  rw [image_smul, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hC n)]

/-! ### Hausdorff measure -/

section Hausdorff

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- **Definition 1.7.7** (p. 19): the infimum `μ_{d,ε}(S)` of the `d`-weights of the finite or
countable coverings `(Aᵢ)`, `i ∈ I`, of `S` by sets of diameter less than `ε`. -/
noncomputable def coveringMeasure (d : ℝ) (ε : ℝ≥0∞) (S : Set X) : ℝ≥0∞ :=
  ⨅ (I : Set ℕ) (A : ℕ → Set X) (_ : S ⊆ ⋃ i ∈ I, A i) (_ : ∀ i ∈ I, Metric.ediam (A i) < ε),
    ∑' i : I, Metric.ediam (A i) ^ d

/-- **Definition 1.7.7** (p. 19): the function `μ_{d,ε}` is nonincreasing in `ε`. -/
theorem coveringMeasure_antitone (d : ℝ) (S : Set X) :
    Antitone fun ε => coveringMeasure d ε S := fun _ _ hε =>
  iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ => iInf_mono' fun h =>
    ⟨fun i hi => (h i hi).trans_le hε, le_rfl⟩

theorem coveringMeasure_empty (d : ℝ) (ε : ℝ≥0∞) : coveringMeasure d ε (∅ : Set X) = 0 := by
  refine le_antisymm (iInf₂_le_of_le ∅ (fun _ => ∅) (iInf₂_le_of_le (empty_subset _)
    (fun i hi => hi.elim) ?_)) zero_le
  simp

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem iSup_coveringMeasure (d : ℝ) (S : Set X) :
    ⨆ (ε : ℝ≥0∞) (_ : 0 < ε), coveringMeasure d ε S = μH[d] S := by
  rw [hausdorffMeasure_apply]
  refine le_antisymm (iSup₂_le fun ε hε => ?_) (iSup₂_le fun ε hε => ?_)
  · obtain ⟨δ, hδ0, hδ⟩ := exists_between hε
    refine le_iSup₂_of_le δ hδ0 (le_iInf₂ fun t ht => le_iInf fun htd => ?_)
    refine iInf₂_le_of_le {n | (t n).Nonempty} t (iInf₂_le_of_le (fun x hx => ?_)
      (fun i _ => (htd i).trans_lt hδ) ?_)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
      exact mem_iUnion₂.2 ⟨n, ⟨x, hn⟩, hn⟩
    · rw [tsum_subtype {n | (t n).Nonempty} fun n => Metric.ediam (t n) ^ d]
      refine tsum_le_tsum fun n => ?_
      by_cases h : (t n).Nonempty <;> simp [h]
  · refine le_iSup₂_of_le ε hε (le_iInf₂ fun I A => le_iInf₂ fun hA hd => ?_)
    classical
    refine iInf₂_le_of_le (fun n => if n ∈ I then A n else ∅) (fun x hx => ?_) (iInf_le_of_le
      (fun n => ?_) ?_)
    · obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 (hA hx)
      exact mem_iUnion.2 ⟨n, by simpa [hn] using hx⟩
    · by_cases hn : n ∈ I
      · simpa [hn] using (hd n hn).le
      · simp [hn]
    · rw [tsum_subtype I fun n => Metric.ediam (A n) ^ d]
      refine tsum_le_tsum fun n => ?_
      by_cases hn : n ∈ I <;> simp [hn]

/-- **Definition 1.7.7** (p. 19): the measure `μH[d]` of Mathlib is the limit of `μ_{d,ε}` for
`ε → 0`. -/
theorem definition_1_7_7 (d : ℝ) (S : Set X) :
    Tendsto (fun ε => coveringMeasure d ε S) (𝓝[>] 0) (𝓝 (μH[d] S)) := by
  rw [← iSup_coveringMeasure]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ε, hε⟩ := lt_iSup_iff.1 ha
    obtain ⟨hε0, hε⟩ := lt_iSup_iff.1 hε
    filter_upwards [Ioo_mem_nhdsGT hε0] with δ hδ
    exact hε.trans_le (coveringMeasure_antitone d S hδ.2.le)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (le_iSup₂ (f := fun (ε : ℝ≥0∞) (_ : 0 < ε) => coveringMeasure d ε S) δ hδ).trans_lt ha

/-- The remark after **Definition 1.7.7** (p. 20): the Hausdorff measure of a subset is the
Hausdorff measure of the subspace. -/
theorem definition_1_7_7_subspace {d : ℝ} (hd : 0 ≤ d) (S : Set X) :
    μH[d] (univ : Set S) = μH[d] S := by
  rw [← isometry_subtype_coe.hausdorffMeasure_image (.inl hd), image_univ, Subtype.range_coe]

/-- **Proposition 1.7.8** (1) (p. 20). -/
theorem proposition_1_7_8_1 (d : ℝ) {A B : Set X} (h : A ⊆ B) : μH[d] A ≤ μH[d] B :=
  measure_mono h

/-- **Proposition 1.7.8** (2) (p. 20). -/
theorem proposition_1_7_8_2 (d : ℝ) {ι : Type*} [Countable ι] (A : ι → Set X) :
    μH[d] (⋃ i, A i) ≤ ∑' i, μH[d] (A i) :=
  measure_iUnion_le A

/-- **Proposition 1.7.8** (3) (p. 20): the measure is additive for sets with `dist(A, B) > 0`. -/
theorem proposition_1_7_8_3 (d : ℝ) {A B : Set X} (h : 0 < setEDist A B) :
    μH[d] (A ∪ B) = μH[d] A + μH[d] B := by
  have hd : Disjoint (closure A) B := by
    refine disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨y, hyA, hxy⟩ := EMetric.mem_closure_iff.1 hxA _ h
    rw [edist_comm] at hxy
    exact (setEDist_le hyA hxB).not_gt hxy
  rw [← measure_inter_add_sdiff (A ∪ B) isClosed_closure.measurableSet (t := closure A)]
  congr 2
  · rw [union_inter_distrib_right, inter_eq_left.2 subset_closure, hd.symm.inter_eq, union_empty]
  · rw [union_sdiff_distrib, sdiff_eq_empty.2 subset_closure, hd.symm.sdiff_eq_left, empty_union]

/-- **Proposition 1.7.8** (4) (p. 20): a Lipschitz map with constant `C` multiplies the measure at
most by `C ^ d`. -/
theorem proposition_1_7_8_4 {d : ℝ} (hd : 0 ≤ d) {f : X → Y} {C : ℝ≥0} (hf : LipschitzWith C f) :
    μH[d] (range f) ≤ (C : ℝ≥0∞) ^ d * μH[d] (univ : Set X) := by
  rw [← image_univ]
  exact hf.hausdorffMeasure_image_le hd univ

/-- **Proposition 1.7.8** (5) (p. 20): a `C`-homothety multiplies the measure by `C ^ d`. -/
theorem proposition_1_7_8_5 {d : ℝ} (hd : 0 ≤ d) {f : X → Y} {C : ℝ≥0} (hC : 0 < C)
    (hf : ∀ x₁ x₂, edist (f x₁) (f x₂) = C * edist x₁ x₂) :
    μH[d] (range f) = (C : ℝ≥0∞) ^ d * μH[d] (univ : Set X) := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  refine le_antisymm (proposition_1_7_8_4 hd fun x y => (hf x y).le) ?_
  have ha : AntilipschitzWith C⁻¹ f := fun x y => by
    rw [hf, ENNReal.coe_inv hC.ne', ← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.coe_ne_top,
      one_mul]
  have h := ha.le_hausdorffMeasure_image hd univ
  rw [image_univ, ENNReal.coe_inv hC.ne', ENNReal.inv_rpow] at h
  refine (mul_le_mul_right h _).trans (le_of_eq ?_)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 hC0)
    ENNReal.coe_ne_top).ne' (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.coe_ne_top), one_mul]

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Theorem 1.7.9** (p. 20): the limit of `μ_{d,ε}` for `ε → 0` is a measure on the Borel
σ-algebra. -/
theorem theorem_1_7_9 (d : ℝ) : ∃ μ : @Measure X (borel X), ∀ S,
    Tendsto (fun ε => coveringMeasure d ε S) (𝓝[>] 0) (𝓝 (μ S)) := by
  borelize X
  exact ⟨μH[d], definition_1_7_7 d⟩

/-- **Exercise 1.7.10** (p. 20): the `0`-dimensional Hausdorff measure of a set is its number of
points, which is `∞` for infinite sets. -/
theorem exercise_1_7_10 (S : Set X) : μH[0] S = S.encard := by
  have hfin (T : Finset X) : μH[0] (T : Set X) = T.card := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T hx ih =>
      rw [Finset.coe_insert, insert_eq, measure_union (by simpa using hx) T.measurableSet, ih,
        hausdorffMeasure_zero_singleton, Finset.card_insert_of_notMem hx]
      push_cast
      ring
  rcases S.finite_or_infinite with hS | hS
  · obtain ⟨T, rfl⟩ := hS.exists_finset_coe
    rw [hfin, encard_coe_eq_coe_finsetCard]
    simp
  · rw [hS.encard_eq]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    obtain ⟨T, hTS, hT⟩ := hS.exists_subset_card_eq n
    calc (r : ℝ≥0∞) ≤ n := by exact_mod_cast hn
      _ = μH[0] (T : Set X) := by rw [hfin, hT]
      _ ≤ _ := measure_mono hTS

/-- **Exercise 1.7.11** (p. 20): let `X` have a countable base and let the dilatation of `f` be at
most `C` at each point. Then `μ_d(f(X)) ≤ C ^ d μ_d(X)`. For `C = 0` it is assumed that `μ_d(X)` is
finite, because the product `0 · ∞` has no meaning in the statement. -/
theorem exercise_1_7_11 [SecondCountableTopology X] {d : ℝ} (hd : 0 ≤ d) {f : X → Y} {C : ℝ≥0}
    (hf : ∀ x, dilAt f x ≤ C) (hC : 0 < C ∨ μH[d] (univ : Set X) ≠ ∞) :
    μH[d] (range f) ≤ (C : ℝ≥0∞) ^ d * μH[d] (univ : Set X) := by
  have key (K : ℝ≥0) (hK : C < K) :
      μH[d] (range f) ≤ (K : ℝ≥0∞) ^ d * μH[d] (univ : Set X) := by
    choose U hU hUL using fun x => exists_lipschitzOnWith_of_dilAt_lt
      ((hf x).trans_lt (ENNReal.coe_lt_coe.2 hK))
    obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds
      fun x => interior_mem_nhds.2 (hU x)
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · simp [range_eq_empty]
    have hne : s.Nonempty := by
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hsU ▸ mem_univ x₀ : x₀ ∈ ⋃ x ∈ s, interior (U x))
      exact ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := hs.exists_eq_range hne
    let D := disjointed fun n => interior (U (u n))
    have hDm (n : ℕ) : MeasurableSet (D n) :=
      .disjointed (fun n => isOpen_interior.measurableSet) n
    have hDU : ⋃ n, D n = univ := by
      rw [iUnion_disjointed, ← hsU, biUnion_range]
    calc μH[d] (range f) = μH[d] (⋃ n, f '' D n) := by rw [← image_iUnion, hDU, image_univ]
      _ ≤ ∑' n, μH[d] (f '' D n) := measure_iUnion_le _
      _ ≤ ∑' n, (K : ℝ≥0∞) ^ d * μH[d] (D n) := tsum_le_tsum fun n =>
          ((hUL (u n)).mono ((disjointed_subset _ n).trans
            interior_subset)).hausdorffMeasure_image_le hd
      _ = (K : ℝ≥0∞) ^ d * μH[d] (univ : Set X) := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed _) hDm, hDU]
  have hlim : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ d * μH[d] (univ : Set X)) (𝓝[>] C)
      (𝓝 ((C : ℝ≥0∞) ^ d * μH[d] (univ : Set X))) := by
    refine ENNReal.Tendsto.mul_const ?_ (hC.imp (fun hC => (ENNReal.rpow_pos
      (by exact_mod_cast hC) ENNReal.coe_ne_top).ne') id)
    exact ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).tendsto C).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with K hK using key K hK)

/-- **Exercise 1.7.11** (p. 20) for compact spaces, case (a). -/
theorem exercise_1_7_11_compact [CompactSpace X] {d : ℝ} (hd : 0 ≤ d) {f : X → Y} {C : ℝ≥0}
    (hf : ∀ x, dilAt f x ≤ C) (hC : 0 < C ∨ μH[d] (univ : Set X) ≠ ∞) :
    μH[d] (range f) ≤ (C : ℝ≥0∞) ^ d * μH[d] (univ : Set X) :=
  have : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
  exercise_1_7_11 hd hf hC

end Hausdorff

/-! ### Hausdorff measure in `ℝⁿ` -/

/-- **Theorem 1.7.12**, **Exercise 1.7.13** (p. 20): `0 < μₙ([0, 1]ⁿ) < ∞`. -/
theorem theorem_1_7_12 (n : ℕ) :
    0 < μH[n] (unitCube n) ∧ μH[n] (unitCube n) < ∞ := by
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (unitCube n))
    (EuclideanSpace.volume_eq_smul_hausdorffMeasure n)
  simp only [volume_unitCube, _root_.smul_apply, smul_eq_mul] at h
  refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, lt_top_iff_ne_top.2 fun h0 => ?_⟩
  · rw [h0, mul_zero] at h
    exact one_ne_zero h
  · rw [h0, ENNReal.mul_top fun h1 => ?_] at h
    · exact ENNReal.one_ne_top h
    · rw [h1, zero_mul] at h
      exact one_ne_zero h

/-- The remark after **Theorem 1.7.12** (p. 21): with the normalization `μₙ([0, 1]ⁿ) = 1` the
Hausdorff measure on `ℝⁿ` is the Lebesgue measure. -/
theorem theorem_1_7_12_normalized (n : ℕ) :
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) = volume ∧
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (unitCube n) = 1 := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact ⟨rfl, volume_unitCube n⟩

/-- **Theorem 1.7.14** (p. 21), Vitali's covering theorem. The balls of `ℬ` are given by their
centers and radii, and the radii are positive. The set `X` need not be bounded. -/
theorem theorem_1_7_14 {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (ℬ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (hpos : ∀ B ∈ ℬ, 0 < B.2)
    (h : ∀ x ∈ X, ∀ ε > 0, ∃ B ∈ ℬ, x ∈ Metric.closedBall B.1 B.2 ∧
      Metric.diam (Metric.closedBall B.1 B.2) < ε) :
    ∃ 𝒰 ⊆ ℬ, 𝒰.Countable ∧ 𝒰.PairwiseDisjoint (fun B => Metric.closedBall B.1 B.2) ∧
      μHE[n] (X \ ⋃ B ∈ 𝒰, Metric.closedBall B.1 B.2) = 0 := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨∅, empty_subset _, countable_empty, pairwiseDisjoint_empty, by simp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨B, hB, hxB, -⟩ := h x hx 1 one_pos
    refine ⟨{B}, singleton_subset_iff.2 hB, countable_singleton B,
      pairwiseDisjoint_singleton _ _, ?_⟩
    rw [biUnion_singleton, sdiff_eq_empty.2 fun y _ => Subsingleton.elim x y ▸ hxB, measure_empty]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let t : Set ((EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin n)) :=
    {a | a.1 ∈ ℬ ∧ a.2 ∈ Metric.closedBall a.1.1 a.1.2}
  obtain ⟨u, hut, huc, hud, hu⟩ := Vitali.exists_disjoint_covering_ae volume X t (6 ^ n)
    (fun a => 2 * a.1.2) (fun a => a.2) (fun a => Metric.closedBall a.1.1 a.1.2)
    (fun a ha y hy => by
      have h1 := Metric.mem_closedBall.1 hy
      have h2 := Metric.mem_closedBall.1 ha.2
      have h3 := dist_triangle_right y a.2 a.1.1
      exact Metric.mem_closedBall.2 (by linarith))
    (fun a ha => by
      have h0 := (hpos _ ha.1).le
      rw [Measure.addHaar_closedBall volume _ (by positivity),
        Measure.addHaar_closedBall volume _ h0, ← mul_assoc, finrank_euclideanSpace_fin,
        ← mul_assoc, show ((3 : ℝ) * 2 * a.1.2) ^ n = 6 ^ n * a.1.2 ^ n by rw [← mul_pow]; norm_num,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num)
    (fun a ha => (Metric.nonempty_ball.2 (hpos _ ha.1)).mono Metric.ball_subset_interior_closedBall)
    (fun a _ => Metric.isClosed_closedBall) fun x hx ε hε => by
      obtain ⟨B, hB, hxB, hd⟩ := h x hx ε hε
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [finrank_euclideanSpace_fin])
      rw [Metric.diam_closedBall_eq _ (hpos _ hB).le] at hd
      exact ⟨(B, x), ⟨hB, hxB⟩, hd.le, rfl⟩
  refine ⟨Prod.fst '' u, image_subset_iff.2 fun a ha => (hut ha).1, huc.image _, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hud ha hb fun h => hab (congrArg Prod.fst h)
  · rwa [biUnion_image]

/-- **Corollary 1.7.15** (p. 22): the normalization constant of the `n`-dimensional Hausdorff
measure is the volume of the ball of diameter `1` in `ℝⁿ`. -/
theorem corollary_1_7_15 (n : ℕ) {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[n] : Measure X) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) • μH[n] := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]
  congr 1
  have h := Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n))
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [h, finrank_euclideanSpace_fin, one_div, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.div_eq_inv_mul]
  simp

end MetricGeometry
