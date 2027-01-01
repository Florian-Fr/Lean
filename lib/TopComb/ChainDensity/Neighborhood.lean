module

public import TopComb.ChainDensity.Criterion

/-!
# A ball meeting just one largest stratum

Each largest rank stratum contains the intersection of the chain locus
with a ball of finite, positive surface measure in the target coordinates.
-/

@[expose] public section

noncomputable section

open Set Module TopComb.ChainOpt TopComb.RealChains TopComb.RealChainMetric Filter
open MeasureTheory MeasureTheory.Measure Metric
open scoped MeasureTheory Topology ENNReal NNReal Classical

namespace TopComb.ChainDensity

variable {n : ℕ} {a r s : ℕ → ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
variable [MeasurableSpace (Ambient n a)] [BorelSpace (Ambient n a)]
    (e : Ambient n a ≃L[ℝ] E) (f : E → ℝ≥0∞)

theorem finite_area {S : Set (Ambient n a)} (hs : surface n a S < ⊤) :
    area e (e '' S) < ⊤ := by
  rw [area_apply]
  rw [surface,restrict_apply' (closed n a).measurableSet] at hs
  refine (e.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le
    (by positivity : 0 ≤ (top n a : ℝ)) _).trans_lt ?_
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (by finiteness) hs

theorem isolated_patch (h : Maximum n a r) :
    ∃ x ∈ stratum n a r, ∃ R : ℝ, 0 < R ∧ area e (ball (e x) R) < ⊤ ∧
      ∀ y ∈ locus n a, e y ∈ ball (e x) R → y ∈ stratum n a r := by
  obtain ⟨x,hx⟩ := exists_iff.mpr h.1
  obtain ⟨S,hs,hs'⟩ := near_finite h hx
  obtain ⟨U,hu,he⟩ := relative_open h
  have hg : x ∈ U := (he ▸ hx : x ∈ locus n a ∩ U).2
  have hn : e '' (S ∩ U) ∈ 𝓝 (e x) := by
    rw [e.image_eq_preimage_symm]
    exact e.symm.continuous.continuousAt
      (show S ∩ U ∈ 𝓝 (e.symm (e x)) by
        rw [e.symm_apply_apply]
        exact inter_mem hs (hu.mem_nhds hg))
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨x,hx,R,hR,?_,?_⟩
  · exact (measure_mono (hr.trans (image_mono inter_subset_left))).trans_lt (finite_area e hs')
  intro y hy hd
  obtain ⟨z,hz,hzy⟩ := hr hd
  obtain rfl := e.injective hzy
  rw [he]
  exact ⟨hy,hz.2⟩

theorem nonzero (hf : Continuous f) (ht : weight e f ≠ ⊤)
    (h : Maximum n a r) {x : Ambient n a} (hx : x ∈ stratum n a r) (hp : 0 < f (e x)) :
    weight e f ≠ 0 := by
  have hh := (criterion e f hf ht).mpr ⟨h,x,hx,hp⟩
  intro hz
  apply hh.ne'
  apply measure_mono_null (Set.subset_univ _)
  rw [pulled_apply,image_univ,e.surjective.range_eq]
  change (weight e f)⁻¹ * weight e f = 0
  rw [hz,mul_zero]

theorem isolated (hf : Continuous f) (ht : weight e f ≠ ⊤)
    (hg : ∀ y ∈ locus n a, f (e y) ≠ 0 → y ∈ stratum n a r) :
    ∀ᵐ d ∂pulled e f, d ∈ stratum n a r := by
  rw [ae_iff,null_iff e f hf.measurable ht,surface,restrict_apply' (closed n a).measurableSet]
  rw [show ({x | f (e x) ≠ 0} ∩ {d | d ∉ stratum n a r}) ∩ locus n a = ∅ from
    eq_empty_of_forall_notMem fun d hd => hd.1.2 (hg d hd.2 hd.1.1), measure_empty]

end TopComb.ChainDensity
