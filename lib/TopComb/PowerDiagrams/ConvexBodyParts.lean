module

public import TopComb.PowerDiagrams.ConvexConvergence
public import TopComb.PowerDiagrams.EqualMeasurePartition

/-!
# Partitions of convex bodies into convex bodies of equal measure

Let `μ` be a measure with a density on a finite-dimensional Euclidean space `E`. The parts of a
convex body `C` in a partition into convex pieces of equal measure are convex bodies, and they
depend continuously on the partition in the **Hausdorff distance**. The assumption on the measure
is that `C` is contained in the support of `μ`: the density may vanish at some points, but not on
an open set.

* `EqualMeasurePartition.interBody`: the convex bodies `K ∩ P i` for a partition `P` of the space
  with parts of equal measure, where `μ` is a finite measure with support `K`;
  `EqualMeasurePartition.continuous_interBody`: **they depend continuously on the partition**, for
  the distance `∑ i, μ (P i ∆ Q i)` of partitions and the Hausdorff distance of convex bodies;
* `FullBody μ`: the convex bodies with interior points in the support of `μ`;
* `FullBody.equalPart`: **the `i`-th part of `C` in the power diagram for the given sites with
  parts of equal measure**, again an element of `FullBody μ`, so that the construction can be
  repeated;
* `FullBody.continuous_equalPart`: **the parts depend continuously on the pair of the body and the
  sites**; `FullBody.equalPart_permuteSites`: they are equivariant;
  `FullBody.eq_equalPart`: they do not depend on the choice of the weights.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77 (arXiv:1202.5504).
* A. Akopyan, S. Avvakumov, R. Karasev, *Convex fair partitions into an arbitrary number of pieces*
  (arXiv:1804.03057).
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology symmDiff ENNReal

namespace TopComb

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-! ### Partitions of the space and a convex body -/

namespace EqualMeasurePartition

theorem measure_inter_cell {K : Set E} (hK : μ Kᶜ = 0) (P : EqualMeasurePartition μ ι) (i : ι) :
    μ (K ∩ P.cell i) = μ univ / Fintype.card ι := by
  rw [inter_comm, measure_inter_conull hK, P.measure_cell]

/-- **The parts of a convex body `K`** given by a partition `P` of the space with parts of equal
measure: the convex bodies `K ∩ P i`. Here `μ` is zero outside of `K`. -/
def interBody (K : ConvexBody E) (hK : μ (K : Set E)ᶜ = 0) (hμ₀ : μ ≠ 0)
    (P : EqualMeasurePartition μ ι) (i : ι) : ConvexBody E where
  carrier := K ∩ P.cell i
  convex' := K.convex.inter (P.convex_cell i)
  isCompact' := K.isCompact.inter_right (P.isClosed_cell i)
  nonempty' := nonempty_of_measure_ne_zero (μ := μ) (by
    rw [P.measure_inter_cell hK, ← P.measure_cell i]
    exact P.measure_cell_ne_zero hμ₀ i)

@[simp]
theorem coe_interBody (K : ConvexBody E) (hK : μ (K : Set E)ᶜ = 0) (hμ₀ : μ ≠ 0)
    (P : EqualMeasurePartition μ ι) (i : ι) :
    (P.interBody K hK hμ₀ i : Set E) = (K : Set E) ∩ P.cell i := rfl

theorem interBody_smul (K : ConvexBody E) (hK : μ (K : Set E)ᶜ = 0) (hμ₀ : μ ≠ 0)
    (σ : Equiv.Perm ι) (P : EqualMeasurePartition μ ι) (i : ι) :
    (σ • P).interBody K hK hμ₀ i = P.interBody K hK hμ₀ (σ⁻¹ i) := rfl

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The parts have interior points. -/
theorem interior_interBody_nonempty (hμ : μ ≪ volume) (K : ConvexBody E)
    (hK : μ (K : Set E)ᶜ = 0) (hμ₀ : μ ≠ 0) (P : EqualMeasurePartition μ ι) (i : ι) :
    (interior (P.interBody K hK hμ₀ i : Set E)).Nonempty := by
  refine ConvexConvergence.interior_nonempty_of_measure_ne_zero hμ (ConvexBody.convex _) ?_
  rw [coe_interBody, P.measure_inter_cell hK, ← P.measure_cell i]
  exact P.measure_cell_ne_zero hμ₀ i

/-- **The parts `K ∩ P i` of a convex body `K` depend continuously on the partition in the
Hausdorff distance**, for a finite measure with a density whose support is `K`. So a continuous
function of convex bodies gives a continuous function of the partitions, as in Theorem 1.3 of P. V.
M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*, Israel
J. Math. 200 (2014). -/
theorem continuous_interBody [IsFiniteMeasure μ] (hμ : μ ≪ volume) (K : ConvexBody E)
    (hK : μ (K : Set E)ᶜ = 0) (hKμ : (K : Set E) ⊆ μ.support) (hμ₀ : μ ≠ 0) (i : ι) :
    Continuous fun P : EqualMeasurePartition μ ι => P.interBody K hK hμ₀ i := by
  refine continuous_iff_continuousAt.2 fun Q =>
    (ConvexConvergence.tendsto_convexBody_iff hμ K.isCompact hKμ
      (.of_forall fun P => inter_subset_left) inter_subset_left
      (Q.interior_interBody_nonempty hμ K hK hμ₀ i)).2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff.1 (tendsto_id (x := 𝓝 Q)) i) (fun _ => zero_le) fun P => measure_mono ?_
  simp only [coe_interBody, ← inter_symmDiff_distrib_left, id]
  exact inter_subset_right

end EqualMeasurePartition

/-! ### The parts of a varying convex body -/

/-- **The convex bodies with interior points in the support of `μ`**, with the Hausdorff distance.
If `μ` is the Lebesgue measure, then these are all convex bodies with interior points. -/
abbrev FullBody (μ : Measure E) : Type _ :=
  {C : ConvexBody E // (interior (C : Set E)).Nonempty ∧ (C : Set E) ⊆ μ.support}

namespace FullBody

open PowerDiagrams

/-- The measure of a full body is not zero. -/
theorem measure_ne_zero (C : FullBody μ) : μ (C.1 : Set E) ≠ 0 := by
  obtain ⟨x, hx⟩ := C.2.1
  exact ((Measure.mem_support_iff_forall x).1 (C.2.2 (interior_subset hx)) _
    (mem_interior_iff_mem_nhds.1 hx)).ne'

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ]

theorem measure_inter_powerCell (hμ : μ ≪ volume) (C : ConvexBody E)
    (x : {x : ι → E // Function.Injective x}) (i : ι) :
    μ ((C : Set E) ∩ powerCell x.1 (equalWeights (μ.restrict C) x.1) i) =
      μ (C : Set E) / Fintype.card ι := by
  have : IsFiniteMeasure (μ.restrict (C : Set E)) := ⟨by simpa using C.isCompact.measure_lt_top⟩
  have h := measure_powerCell_equalWeights (μ := μ.restrict (C : Set E))
    (Measure.restrict_le_self.absolutelyContinuous.trans hμ) x.2 i
  rwa [Measure.restrict_apply (measurableSet_powerCell i), Measure.restrict_apply_univ,
    inter_comm] at h

theorem measure_inter_powerCell_ne_zero (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) (i : ι) :
    μ ((C.1 : Set E) ∩ powerCell x.1 (equalWeights (μ.restrict C.1) x.1) i) ≠ 0 := by
  rw [measure_inter_powerCell hμ]
  exact ENNReal.div_ne_zero.2 ⟨C.measure_ne_zero, ENNReal.natCast_ne_top _⟩

/-- **The `i`-th part of a convex body `C` for the sites `x`**: the intersection of `C` with the
`i`-th cell of the power diagram whose cells divide `C` into parts of equal measure. It is again a
convex body with interior points in the support of `μ`. -/
noncomputable def equalPart (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) (i : ι) : FullBody μ :=
  ⟨{ carrier := (C.1 : Set E) ∩ powerCell x.1 (equalWeights (μ.restrict C.1) x.1) i
     convex' := C.1.convex.inter (convex_powerCell i)
     isCompact' := C.1.isCompact.inter_right (isClosed_powerCell i)
     nonempty' := nonempty_of_measure_ne_zero (C.measure_inter_powerCell_ne_zero hμ x i) },
    ConvexConvergence.interior_nonempty_of_measure_ne_zero hμ
      (C.1.convex.inter (convex_powerCell i)) (C.measure_inter_powerCell_ne_zero hμ x i),
    inter_subset_left.trans C.2.2⟩

theorem coe_equalPart (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) (i : ι) :
    ((C.equalPart hμ x i).1 : Set E) =
      (C.1 : Set E) ∩ powerCell x.1 (equalWeights (μ.restrict C.1) x.1) i := rfl

theorem equalPart_subset (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) (i : ι) :
    ((C.equalPart hμ x i).1 : Set E) ⊆ C.1 := inter_subset_left

/-- **All parts have the same measure.** -/
theorem measure_equalPart (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) (i : ι) :
    μ ((C.equalPart hμ x i).1 : Set E) = μ (C.1 : Set E) / Fintype.card ι :=
  measure_inter_powerCell hμ C.1 x i

/-- The parts cover the body. -/
theorem iUnion_equalPart [Nonempty ι] (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) :
    ⋃ i, ((C.equalPart hμ x i).1 : Set E) = C.1 := by
  simp only [coe_equalPart, ← inter_iUnion, iUnion_powerCell, inter_univ]

/-- The interiors of different parts are disjoint. -/
theorem disjoint_interior_equalPart (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) {i j : ι} (hij : i ≠ j) :
    Disjoint (interior ((C.equalPart hμ x i).1 : Set E))
      (interior ((C.equalPart hμ x j).1 : Set E)) :=
  (disjoint_interior_powerCell x.2 hij).mono (interior_mono inter_subset_right)
    (interior_mono inter_subset_right)

/-- **The parts are equivariant**: permuting the sites permutes the parts. -/
theorem equalPart_permuteSites (hμ : μ ≪ volume) (C : FullBody μ) (σ : Equiv.Perm ι)
    (x : {x : ι → E // Function.Injective x}) (i : ι) :
    C.equalPart hμ (permuteSites σ x) i = C.equalPart hμ x (σ⁻¹ i) := by
  refine Subtype.ext (ConvexBody.ext ?_)
  rw [coe_equalPart, coe_equalPart]
  exact congrArg _ (powerCell_equalWeights_comp (μ.restrict (C.1 : Set E)) σ⁻¹ x.1 i)

/-- **The parts depend continuously on the body and the sites**, in the Hausdorff distance: if
`C k` converges to `C` and the sites `x k` to different sites `x`, then every part of `C k`
converges to the corresponding part of `C`. This is the continuity claim in Section 5 of
A. Akopyan, S. Avvakumov and R. Karasev, *Convex fair partitions into an arbitrary number of pieces*
(arXiv:1804.03057), here for every dimension and every measure with a density. -/
theorem continuous_equalPart (hμ : μ ≪ volume) (i : ι) :
    Continuous fun p : FullBody μ × {x : ι → E // Function.Injective x} =>
      p.1.equalPart hμ p.2 i := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 ?_)
  rintro ⟨C, x⟩
  have hC : Tendsto (fun p : FullBody μ × {x : ι → E // Function.Injective x} => p.1.1)
      (𝓝 (C, x)) (𝓝 C.1) :=
    (continuous_subtype_val.comp continuous_fst).tendsto (C, x)
  have hx : Tendsto (fun p : FullBody μ × {x : ι → E // Function.Injective x} => p.2.1)
      (𝓝 (C, x)) (𝓝 x.1) :=
    (continuous_subtype_val.comp continuous_snd).tendsto (C, x)
  have hsub : ∀ᶠ p : FullBody μ × {x : ι → E // Function.Injective x} in 𝓝 (C, x),
      (p.1.1 : Set E) ⊆ cthickening 1 (C.1 : Set E) := by
    filter_upwards [hC (ball_mem_nhds C.1 one_pos)] with p hp y hy
    obtain ⟨z, hz, hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy
      (show hausdorffDist (p.1.1 : Set E) C.1 < 1 from hp) ConvexBody.hausdorffEDist_ne_top
    exact mem_cthickening_of_dist_le y z 1 _ hz hyz.le
  refine ConvexConvergence.tendsto_convexBody_of_subset_support hμ C.1.isCompact.cthickening
    (hsub.mono fun p hp => (p.1.equalPart_subset hμ p.2 i).trans hp)
    ((C.equalPart_subset hμ x i).trans (self_subset_cthickening _))
    (.of_forall fun p => (p.1.equalPart hμ p.2 i).2.2) (C.equalPart hμ x i).2.2
    (C.equalPart hμ x i).2.1 ?_
  refine tendsto_measure_symmDiff_inter_powerCell hμ C.1.isCompact.measure_lt_top.ne x.2 hx
    ((ConvexConvergence.tendsto_measure_symmDiff hμ C.1).comp hC)
    (C.measure_inter_powerCell_ne_zero hμ x) (fun j => ?_) i
  simp only [measure_inter_powerCell hμ]
  exact ENNReal.Tendsto.div_const ((ConvexConvergence.tendsto_measure_convexBody hμ C.1).comp hC)
    (.inl C.measure_ne_zero)

/-- **The parts do not depend on the weights**: for all weights that divide `C` into parts of equal
measure the parts are the bodies `C.equalPart hμ x i`. -/
theorem eq_equalPart (hμ : μ ≪ volume) (C : FullBody μ)
    (x : {x : ι → E // Function.Injective x}) {w : ι → ℝ}
    (hw : ∀ i, μ ((C.1 : Set E) ∩ powerCell x.1 w i) = μ (C.1 : Set E) / Fintype.card ι) (i : ι) :
    (C.1 : Set E) ∩ powerCell x.1 w i = (C.equalPart hμ x i).1 := by
  have hr (v : ι → ℝ) (i : ι) :
      μ.restrict (C.1 : Set E) (powerCell x.1 v i) = μ ((C.1 : Set E) ∩ powerCell x.1 v i) := by
    rw [Measure.restrict_apply (measurableSet_powerCell i), inter_comm]
  have : IsFiniteMeasure (μ.restrict (C.1 : Set E)) :=
    ⟨by simpa using C.1.isCompact.measure_lt_top⟩
  have h := measure_symmDiff_powerCell_eq_zero (μ := μ.restrict (C.1 : Set E)) (w := w)
    (w' := equalWeights (μ.restrict C.1) x.1)
    (Measure.restrict_le_self.absolutelyContinuous.trans hμ) x.2
    (fun i => by rw [hr, hr, hw, measure_inter_powerCell hμ]) i
  rw [Measure.restrict_apply ((measurableSet_powerCell i).symmDiff (measurableSet_powerCell i)),
    inter_comm, inter_symmDiff_distrib_left] at h
  let D : ConvexBody E :=
    { carrier := (C.1 : Set E) ∩ powerCell x.1 w i
      convex' := C.1.convex.inter (convex_powerCell i)
      isCompact' := C.1.isCompact.inter_right (isClosed_powerCell i)
      nonempty' := nonempty_of_measure_ne_zero (μ := μ) (by
        rw [hw]
        exact ENNReal.div_ne_zero.2 ⟨C.measure_ne_zero, ENNReal.natCast_ne_top _⟩) }
  exact congrArg (fun B : ConvexBody E => (B : Set E))
    (ConvexConvergence.convexBody_eq_of_measure_symmDiff_eq_zero hμ (A := D)
      (inter_subset_left.trans C.2.2) (C.equalPart hμ x i).2.2 (C.equalPart hμ x i).2.1 h)

end FullBody

end TopComb
