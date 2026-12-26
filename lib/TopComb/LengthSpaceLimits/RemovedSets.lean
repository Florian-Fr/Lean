module

public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import TopComb.MetricConvergence.ApproxIsometry
import TopComb.LengthStructures.InducedLength

/-!
# Length spaces with small sets removed

Let `U` be an open subset of a length space `X` such that any two points of the boundary of `U` are
joined by a curve of length at most `c` in the complement `A = X \ U`. Then the inner distance of
`A` is at most the distance of `X` plus `c`, because the part of a curve between its first and its
last point in the closure of `U` can be replaced by a curve in `A`. Hence the complements of such
sets, with their inner metrics, converge to `X` if `c` tends to zero and the complements are dense
in the limit.

## Main results

* `intrinsicEDist_compl_le`: the bound for the inner distance.
* `tendsto_compl_of_intrinsicEDist_le`: the convergence.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 7.5.2.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence
open scoped ENNReal

namespace TopComb.LengthSpaceLimits

section Curves

variable {X : Type*} [PseudoEMetricSpace X]

/-- A curve in a subset bounds the inner distance of the subset by its length. -/
theorem intrinsicEDist_subtype_le {A : Set X} {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hA : MapsTo γ (Icc a b) A) {p q : A} (hp : γ a = p)
    (hq : γ b = q) : intrinsicEDist p q ≤ eVariationOn γ (Icc a b) := by
  classical
  let δ : ℝ → A := fun t ↦ if ht : t ∈ Icc a b then ⟨γ t, hA ht⟩ else p
  have hδ : EqOn (fun t ↦ (δ t : X)) γ (Icc a b) := fun t ht ↦ by simp only [δ, dite_eq_left ht]
  have h1 : ContinuousOn δ (Icc a b) := continuousOn_iff_continuous_domRestrict.2 <|
    Continuous.subtype_mk (f := fun t : Icc a b ↦ γ t) hγ.domRestrict (fun t ↦ hA t.2) |>.congr
      fun t ↦ Subtype.ext (hδ t.2).symm
  have h2 := intrinsicEDist_le_eVariationOn_Icc hab h1
  rw [show δ a = p from Subtype.ext ((hδ (left_mem_Icc.2 hab)).trans hp),
    show δ b = q from Subtype.ext ((hδ (right_mem_Icc.2 hab)).trans hq)] at h2
  exact h2.trans_eq (eVariationOn.eq_of_eqOn (f := fun t ↦ (δ t : X)) hδ)

/-- The first and the last point of a curve in the closure of an open set `U`, for a curve with ends
outside `U`: the curve is outside `U` before and after these points. -/
theorem exists_first_last_mem_closure {U : Set X} (hU : IsOpen U) {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∉ U) (hb : γ b ∉ U)
    (h : ∃ t ∈ Icc a b, γ t ∈ closure U) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ γ s ∈ closure U ∧ γ t ∈ closure U ∧
      MapsTo γ (Icc a s) Uᶜ ∧ MapsTo γ (Icc t b) Uᶜ := by
  set T := Icc a b ∩ γ ⁻¹' closure U with hT
  have hTc : IsCompact T :=
    isCompact_Icc.of_isClosed_subset
      (hγ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  have hTn : T.Nonempty := h
  obtain ⟨s, hs, hsT⟩ := hTc.exists_isLeast hTn
  obtain ⟨t, ht, htT⟩ := hTc.exists_isGreatest hTn
  refine ⟨s, t, hs.1.1, hsT ht, ht.1.2, hs.2, ht.2, fun u hu huU ↦ ?_, fun u hu huU ↦ ?_⟩
  · -- Points shortly before `u` are mapped to `U`.
    have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans hs.1.2⟩
    rcases hu.1.eq_or_lt with rfl | hau
    · exact ha huU
    have h1 : ∀ᶠ v in 𝓝[<] u, γ v ∈ U :=
      ((hγ u hu').mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE hau) (Icc_subset_Icc_right hu'.2))).mono_left
          (nhdsWithin_mono _ Iio_subset_Iic_self) (hU.mem_nhds huU)
    obtain ⟨v, hvU, hav, hvu⟩ := (h1.and (Ioo_mem_nhdsLT hau)).exists
    have := hsT (show v ∈ T from ⟨⟨hav.le, hvu.le.trans hu'.2⟩, subset_closure hvU⟩)
    exact absurd (this.trans_lt hvu) (not_lt.2 hu.2)
  · have hu' : u ∈ Icc a b := ⟨ht.1.1.trans hu.1, hu.2⟩
    rcases hu.2.eq_or_lt with rfl | hub
    · exact hb huU
    have h1 : ∀ᶠ v in 𝓝[>] u, γ v ∈ U :=
      ((hγ u hu').mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hub) (Icc_subset_Icc_left hu'.1))).mono_left
          (nhdsWithin_mono _ Ioi_subset_Ici_self) (hU.mem_nhds huU)
    obtain ⟨v, hvU, huv, hvb⟩ := (h1.and (Ioo_mem_nhdsGT hub)).exists
    have := htT (show v ∈ T from ⟨⟨hu'.1.trans huv.le, hvb.le⟩, subset_closure hvU⟩)
    exact absurd (huv.trans_le this) (not_lt.2 hu.1)

/-- **The inner distance of a complement.** If any two points of the boundary of the open set `U`
in the length space `X` have inner distance at most `c` in the complement of `U`, then the inner
distance of the complement is at most the distance of `X` plus `c`. -/
theorem intrinsicEDist_compl_le [IsLengthSpace X] {U : Set X} (hU : IsOpen U) {c : ℝ≥0∞}
    (hc : ∀ p q : (Uᶜ : Set X), (p : X) ∈ closure U → (q : X) ∈ closure U → intrinsicEDist p q ≤ c)
    (x y : (Uᶜ : Set X)) : intrinsicEDist x y ≤ edist (x : X) y + c := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨r', hr', hr'r⟩ : ∃ r', edist (x : X) y < r' ∧ r' + c ≤ r := by
    rcases eq_or_ne c ∞ with rfl | hc'
    · simp at hr
    · exact ⟨r - c, lt_tsub_iff_right.2 hr,
        (tsub_add_cancel_of_le (le_add_self.trans hr.le)).le⟩
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hr'
  have h0 : γ 0 ∉ U := by rw [hγ.source]; exact x.2
  have h1 : γ 1 ∉ U := by rw [hγ.target]; exact y.2
  by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure U
  · obtain ⟨s, t, hs, hst, ht, hsU, htU, hs', ht'⟩ :=
      exists_first_last_mem_closure hU zero_le_one hγ.continuousOn h0 h1 h
    let p : (Uᶜ : Set X) := ⟨γ s, hs' (right_mem_Icc.2 hs)⟩
    let q : (Uᶜ : Set X) := ⟨γ t, ht' (left_mem_Icc.2 ht)⟩
    have h2 : intrinsicEDist x p ≤ eVariationOn γ (Icc 0 s) :=
      intrinsicEDist_subtype_le hs (hγ.continuousOn.mono (Icc_subset_Icc_right (hst.trans ht))) hs'
        hγ.source rfl
    have h3 : intrinsicEDist q y ≤ eVariationOn γ (Icc t 1) :=
      intrinsicEDist_subtype_le ht (hγ.continuousOn.mono (Icc_subset_Icc_left (hs.trans hst))) ht'
        rfl hγ.target
    have h4 : eVariationOn γ (Icc 0 s) + eVariationOn γ (Icc t 1) ≤ eVariationOn γ (Icc 0 1) :=
      (eVariationOn.add_le_union γ (s := Icc 0 s) (t := Icc t 1)
        fun u hu v hv ↦ hu.2.trans (hst.trans hv.1)).trans (eVariationOn.mono γ
          (union_subset (Icc_subset_Icc_right (hst.trans ht))
            (Icc_subset_Icc_left (hs.trans hst))))
    calc intrinsicEDist x y ≤ intrinsicEDist x p + (intrinsicEDist p q + intrinsicEDist q y) :=
          (intrinsicEDist_triangle _ _ _).trans (add_le_add le_rfl (intrinsicEDist_triangle _ _ _))
      _ ≤ eVariationOn γ (Icc 0 s) + (c + eVariationOn γ (Icc t 1)) :=
          add_le_add h2 (add_le_add (hc p q hsU htU) h3)
      _ = eVariationOn γ (Icc 0 s) + eVariationOn γ (Icc t 1) + c := by ring
      _ ≤ r' + c := add_le_add (h4.trans hlen.le) le_rfl
      _ ≤ r := hr'r
  · push Not at h
    refine (intrinsicEDist_subtype_le (A := Uᶜ) zero_le_one hγ.continuousOn
      (fun t ht htU ↦ h t ht (subset_closure htU)) hγ.source hγ.target).trans ?_
    exact hlen.le.trans (le_self_add.trans hr'r)

end Curves

/-- **Convergence of complements** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 7.5.2). Let `U i` be open subsets of a length space `X`, and `c i` numbers that tend
to zero, such that any two points of the boundary of `U i` are joined in the complement of `U i` by
curves whose lengths have an infimum of at most `c i`, and every point of `X` has distance at most
`c i` from the complement. Then the complements with their inner metrics converge to `X`. -/
theorem tendsto_compl_of_intrinsicEDist_le {X : Type*} [MetricSpace X] [IsLengthSpace X]
    {ι : Type*} {l : Filter ι} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ p q : ((U i)ᶜ : Set X), (p : X) ∈ closure (U i) → (q : X) ∈ closure (U i) →
      intrinsicEDist p q ≤ ENNReal.ofReal (c i))
    (h' : ∀ᶠ i in l, ∀ x, ∃ y ∈ (U i)ᶜ, dist y x ≤ c i)
    {Y : ι → Type*} [∀ i, MetricSpace (Y i)] (e : ∀ i, Y i ≃ ((U i)ᶜ : Set X))
    (he : ∀ i y y', edist y y' = intrinsicEDist (e i y) (e i y')) :
    Tendsto (fun i ↦ correspondenceEGHDist (Y i) X) l (𝓝 0) := by
  refine tendsto_correspondenceEGHDist_of_isApproxIsometry hc ?_
  filter_upwards [h, h'] with i hi hi'
  refine ⟨fun y ↦ (e i y : X), fun y y' ↦ ?_, fun x ↦ ?_⟩
  · have h1 : dist (e i y : X) (e i y') ≤ dist y y' := by
      have := (edist_le_intrinsicEDist (e i y) (e i y')).trans_eq (he i y y').symm
      rwa [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at this
    have h0 : 0 ≤ c i := by
      obtain ⟨z, -, hz⟩ := hi' (e i y)
      exact dist_nonneg.trans hz
    have h2 : dist y y' ≤ dist (e i y : X) (e i y') + c i := by
      have := (he i y y').trans_le (intrinsicEDist_compl_le (hU i) hi (e i y) (e i y'))
      rwa [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg h0,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg h0)] at this
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨z, hz, hd⟩ := hi' x
    exact ⟨(e i).symm ⟨z, hz⟩, by simpa using hd⟩

end TopComb.LengthSpaceLimits
