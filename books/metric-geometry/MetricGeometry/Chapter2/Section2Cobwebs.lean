module

public import TopComb.MetricCurves.HausdorffMeasure
public import TopComb.MetricGluing.CommonSubset
public import TopComb.MetricGraphs.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Topology.EMetricSpace.CurveLength
import Mathlib.Topology.Order.IntermediateValue

/-!
# Chapter 2, Section 2: cobwebs and notebooks

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 2.2, Example 2.2.7, p. 33.

Let `C` be a closed subset of a metric space. A path meets the complement of `C` in countably many
intervals. Its length is the sum of the lengths of its restrictions to these intervals and of the
integral over `C` of the number of the parameters. The integral is zero if `C` is countable, as for
the nodes of a cobweb. For a notebook `C` is the common line of the half-planes, and the integral
is the length of the part of the path on this line.
-/

@[expose] public section

open Set MeasureTheory TauCeti TopComb TopComb.MetricGluing TopComb.MetricGraphs
open scoped NNReal ENNReal Topology

namespace MetricGeometry

/-- An open subset of `[a, b]` without `a` and `b` is the union of countably many disjoint open
intervals with end points outside of it. -/
theorem exists_countable_intervals {a b : ℝ} {U : Set ℝ} (hU : IsOpen U) (hUab : U ⊆ Ioo a b) :
    ∃ J : Set (ℝ × ℝ), J.Countable ∧
      (∀ p ∈ J, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ p.1 ∉ U ∧ p.2 ∉ U) ∧
      J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧ ⋃ p ∈ J, Ioo p.1 p.2 = U := by
  let J : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.1 ∉ U ∧ p.2 ∉ U ∧ Ioo p.1 p.2 ⊆ U}
  have hdisj : J.PairwiseDisjoint (fun p => Ioo p.1 p.2) := by
    rintro p ⟨hp, hp1, hp2, hpU⟩ q ⟨hq, hq1, hq2, hqU⟩ hpq
    refine disjoint_left.2 fun x hx hy => hpq ?_
    have h1 : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact absurd (hpU ⟨h, hy.1.trans hx.2⟩) hq1
      · exact h
      · exact absurd (hqU ⟨h, hx.1.trans hy.2⟩) hp1
    have h2 : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with h | h | h
      · exact absurd (hqU ⟨hy.1.trans hx.2, h⟩) hp2
      · exact h
      · exact absurd (hpU ⟨hx.1.trans hy.2, h⟩) hq2
    exact Prod.ext h1 h2
  have hunion : ⋃ p ∈ J, Ioo p.1 p.2 = U := by
    refine subset_antisymm (iUnion₂_subset fun p hp => hp.2.2.2) fun x hx => ?_
    have haU : a ∉ U := fun h => (hUab h).1.false
    have hbU : b ∉ U := fun h => (hUab h).2.false
    have hx' := hUab hx
    let A := Iic x ∩ Uᶜ
    let B := Ici x ∩ Uᶜ
    have hA : sSup A ∈ A := (isClosed_Iic.inter hU.isClosed_compl).csSup_mem ⟨a, hx'.1.le, haU⟩
      ⟨x, fun _ h => h.1⟩
    have hB : sInf B ∈ B := (isClosed_Ici.inter hU.isClosed_compl).csInf_mem ⟨b, hx'.2.le, hbU⟩
      ⟨x, fun _ h => h.1⟩
    have hAx : sSup A < x := hA.1.lt_of_ne fun h => hA.2 (h ▸ hx)
    have hBx : x < sInf B := hB.1.lt_of_ne fun h => hB.2 (h ▸ hx)
    refine mem_iUnion₂.2 ⟨(sSup A, sInf B), ⟨hAx.trans hBx, hA.2, hB.2, fun y hy => ?_⟩, hAx, hBx⟩
    by_contra hyU
    rcases le_total y x with h | h
    · exact hy.1.not_ge (le_csSup ⟨x, fun _ h => h.1⟩ ⟨h, hyU⟩)
    · exact hy.2.not_ge (csInf_le ⟨x, fun _ h => h.1⟩ ⟨h, hyU⟩)
  refine ⟨J, ?_, fun p hp => ?_, hdisj, hunion⟩
  · refine (hdisj.countable_of_isOpen (fun p _ => isOpen_Ioo) fun p hp => ?_)
    exact nonempty_Ioo.2 hp.1
  · have h : Ioo p.1 p.2 ⊆ Icc a b := (hp.2.2.2.trans hUab).trans Ioo_subset_Icc_self
    have h' : Icc p.1 p.2 ⊆ Icc a b := by
      rw [← closure_Ioo hp.1.ne]
      exact closure_minimal h isClosed_Icc
    exact ⟨(h' (left_mem_Icc.2 hp.1.le)).1, hp.1, (h' (right_mem_Icc.2 hp.1.le)).2, hp.2.1,
      hp.2.2.1⟩

/-- **Example 2.2.7** (p. 33), the general form: let `C` be a closed subset of a metric space and
`γ` a path on `[a, b]`. There are countably many disjoint intervals that `γ` maps to the complement
of `C`, such that the length of `γ` is the sum of the lengths of the restrictions to these intervals
and of the integral over `C` of the number of the parameters. -/
theorem example_2_2_7 {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {γ : ℝ → X}
    {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) {C : Set X} (hC : IsClosed C) :
    ∃ J : Set (ℝ × ℝ), J.Countable ∧
      (∀ p ∈ J, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ MapsTo γ (Ioo p.1 p.2) Cᶜ) ∧
      J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
      eVariationOn γ (Icc a b) = ∑' p : J, eVariationOn γ (Icc p.1.1 p.1.2) +
        ∫⁻ y in C, ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) ∂μH[1] := by
  have hUo : IsOpen (Ioo a b ∩ γ ⁻¹' Cᶜ) :=
    (hγ.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hC.isOpen_compl
  obtain ⟨J, hJc, hJ, hdisj, hunion⟩ := exists_countable_intervals hUo inter_subset_left
  have hsub {p : ℝ × ℝ} (hp : p ∈ J) : Icc p.1 p.2 ⊆ Icc a b :=
    Icc_subset_Icc (hJ p hp).1 (hJ p hp).2.2.1
  have hmaps {p : ℝ × ℝ} (hp : p ∈ J) : Ioo p.1 p.2 ⊆ Ioo a b ∩ γ ⁻¹' Cᶜ :=
    hunion ▸ subset_biUnion_of_mem (u := fun p : ℝ × ℝ => Ioo p.1 p.2) hp
  refine ⟨J, hJc, fun p hp => ⟨(hJ p hp).1, (hJ p hp).2.1, (hJ p hp).2.2.1, fun t ht =>
    (hmaps hp ht).2⟩, hdisj, ?_⟩
  have := hJc.to_subtype
  have hnull := Measure.nullSingletonClass_hausdorff X one_pos
  have hmeas (p : J) : Measurable fun y => ((Icc p.1.1 p.1.2 ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) := by
    have h : Measurable fun y => (Icc p.1.1 p.1.2 ∩ γ ⁻¹' {y}).encard :=
      measurable_to_countable' fun k =>
        TopComb.MetricCurves.measurableSet_encard_fiber_eq (hγ.mono (hsub p.2)) k
    exact measurable_from_top.comp h
  rw [hγ.eVariationOn_eq_lintegral_encard, ← lintegral_add_compl _ hC.measurableSet, add_comm]
  congr 1
  rw [tsum_congr fun p : J => (hγ.mono (hsub p.2)).eVariationOn_eq_lintegral_encard,
    ← lintegral_tsum fun p => (hmeas p).aemeasurable, ← lintegral_indicator hC.measurableSet.compl]
  -- the values at the end points of the intervals form a null set
  let T : Set X := {γ a, γ b} ∪ ((fun p : ℝ × ℝ => γ p.1) '' J ∪ (fun p : ℝ × ℝ => γ p.2) '' J)
  have hT : T.Countable :=
    (toFinite _).countable.union ((hJc.image _).union (hJc.image _))
  refine lintegral_congr_ae (measure_mono_null (fun y hy => ?_) (hT.measure_zero μH[1]))
  by_contra hyT
  refine hy ?_
  simp only [T, mem_union, mem_insert_iff, mem_singleton_iff, not_or, mem_image, not_exists,
    not_and] at hyT
  obtain ⟨⟨hya, hyb⟩, hy1, hy2⟩ := hyT
  have hIoo {p : ℝ × ℝ} (hp : p ∈ J) :
      Icc p.1 p.2 ∩ γ ⁻¹' {y} = Ioo p.1 p.2 ∩ γ ⁻¹' {y} := by
    refine subset_antisymm (fun t ht => ⟨⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩, ht.2⟩)
      (inter_subset_inter_left _ Ioo_subset_Icc_self)
    · rintro rfl
      exact hy1 p hp ht.2
    · rintro rfl
      exact hy2 p hp ht.2
  change indicator Cᶜ _ y = ∑' p : J, ((Icc p.1.1 p.1.2 ∩ γ ⁻¹' {y}).encard : ℝ≥0∞)
  by_cases hyC : y ∈ C
  · rw [indicator_of_notMem (by simpa using hyC)]
    refine (tsum_eq_zero_iff.2 fun p => ?_).symm
    have : Icc p.1.1 p.1.2 ∩ γ ⁻¹' {y} = ∅ := by
      rw [hIoo p.2]
      refine eq_empty_of_forall_notMem fun t ht => (hmaps p.2 ht.1).2 ?_
      rw [show γ t = y from ht.2]
      exact hyC
    rw [this]
    simp
  · rw [indicator_of_mem (by simpa using hyC)]
    have hcl (c d : ℝ) (h : Icc c d ⊆ Icc a b) : MeasurableSet (Icc c d ∩ γ ⁻¹' {y}) :=
      ((hγ.mono h).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).measurableSet
    rw [← Measure.count_apply (hcl a b subset_rfl)]
    simp only [← Measure.count_apply (hcl _ _ (hsub (Subtype.prop _)))]
    rw [← measure_iUnion]
    · congr 1
      ext t
      simp only [mem_iUnion]
      refine ⟨fun ht => ?_, fun ⟨p, hp⟩ => ⟨hsub p.2 hp.1, hp.2⟩⟩
      have hγt : γ t = y := ht.2
      have htU : t ∈ Ioo a b ∩ γ ⁻¹' Cᶜ := by
        refine ⟨⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩, ?_⟩
        · rintro rfl
          exact hya hγt.symm
        · rintro rfl
          exact hyb hγt.symm
        · rwa [mem_preimage, hγt]
      rw [← hunion] at htU
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 htU
      exact ⟨⟨p, hp⟩, Ioo_subset_Icc_self htp, ht.2⟩
    · intro p q hpq
      change Disjoint (Icc p.1.1 p.1.2 ∩ γ ⁻¹' {y}) (Icc q.1.1 q.1.2 ∩ γ ⁻¹' {y})
      rw [hIoo p.2, hIoo q.2]
      exact (hdisj p.2 q.2 fun h => hpq (Subtype.ext h)).mono inter_subset_left inter_subset_left
    · exact fun p => hcl _ _ (hsub p.2)

/-- A connected set in the complement of `C` lies in one of the disjoint open pieces of this
complement. -/
private theorem exists_mapsTo_piece {X ι : Type*} [TopologicalSpace X] {γ : ℝ → X} {a b c d : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hc : a ≤ c) (hcd : c < d) (hd : d ≤ b) {C : Set X}
    {P : ι → Set X} (hP : ∀ i, IsOpen (P i)) (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hcov : Cᶜ ⊆ ⋃ i, P i) (h : MapsTo γ (Ioo c d) Cᶜ) : ∃ i, MapsTo γ (Ioo c d) (P i) := by
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hcd
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (h hm))
  refine ⟨i, ?_⟩
  have hconn : IsPreconnected (γ '' Ioo c d) := isPreconnected_Ioo.image _
    (hγ.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hc hd)))
  refine mapsTo_iff_image_subset.2 (hconn.subset_left_of_subset_union (hP i)
    (isOpen_iUnion fun j : {j // j ≠ i} => hP j) ?_ ?_ ⟨_, mem_image_of_mem _ hm, hi⟩)
  · exact disjoint_iUnion_right.2 fun j => hdisj j.2.symm
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (h ht))
    by_cases hij : j = i
    · exact .inl (hij ▸ hj)
    · exact .inr (mem_iUnion.2 ⟨⟨j, hij⟩, hj⟩)

/-- **Example 2.2.7** (p. 33), the cobweb: let `X` be a metric graph with countably many vertices.
For each path there are countably many disjoint intervals, each mapped to one open edge, such that
the length of the path is the sum of the lengths of its restrictions to these intervals. -/
theorem example_2_2_7_cobweb {V E : Type*} [Countable V] (Γ : Multigraph V E) (ℓ : E → ℝ≥0)
    {γ : ℝ → MetricGraph Γ ℓ} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) :
    ∃ J : Set (ℝ × ℝ), J.Countable ∧
      (∀ p ∈ J, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
        ∃ e, MapsTo γ (Ioo p.1 p.2) (MetricGraph.openEdge Γ ℓ e)) ∧
      J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
      eVariationOn γ (Icc a b) = ∑' p : J, eVariationOn γ (Icc p.1.1 p.1.2) := by
  borelize (MetricGraph Γ ℓ)
  have hcov (x : MetricGraph Γ ℓ) :
      x ∈ range (MetricGraph.vertex Γ ℓ) ∨ x ∈ ⋃ e, MetricGraph.openEdge Γ ℓ e := by
    rcases MetricGraph.eq_vertex_or_eq_point x with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
    · exact .inl ⟨v, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  have hdisj : Pairwise fun e e' =>
      Disjoint (MetricGraph.openEdge Γ ℓ e) (MetricGraph.openEdge Γ ℓ e') := by
    intro e e' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact hne ((MetricGraph.point_eq_point_iff hs ht).1 hst.symm).1
  have hclosed : IsClosed (range (MetricGraph.vertex Γ ℓ)) := by
    have : range (MetricGraph.vertex Γ ℓ) = (⋃ e, MetricGraph.openEdge Γ ℓ e)ᶜ := by
      refine subset_antisymm ?_ fun x hx => (hcov x).resolve_right hx
      rintro _ ⟨v, rfl⟩ h
      obtain ⟨e, t, ht, h⟩ := mem_iUnion.1 h
      exact MetricGraph.point_ne_vertex ht v h
    rw [this]
    exact (isOpen_iUnion fun e => MetricGraph.isOpen_openEdge e).isClosed_compl
  obtain ⟨J, hJc, hJ, hJd, h⟩ := example_2_2_7 hγ hclosed
  have hnull := Measure.nullSingletonClass_hausdorff (MetricGraph Γ ℓ) one_pos
  rw [setLIntegral_measure_zero _ _ ((countable_range _).measure_zero _), add_zero] at h
  refine ⟨J, hJc, fun p hp => ?_, hJd, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hJ p hp
  exact ⟨h1, h2, h3, exists_mapsTo_piece hγ h1 h2 h3 (fun e => MetricGraph.isOpen_openEdge e) hdisj
    (fun x hx => (hcov x).resolve_left hx) h4⟩

/-! ### The notebook -/

/-- The closed half-plane. -/
abbrev HalfPlane : Type := {p : EuclideanSpace ℝ (Fin 2) // 0 ≤ p 1}

/-- The boundary line of the half-plane. -/
def HalfPlane.boundary (x : ℝ) : HalfPlane := ⟨!₂[x, 0], le_rfl⟩

/-- The notebook with the pages `i : ι`: the copies of the closed half-plane are attached along
their boundary lines. -/
abbrev Notebook (ι : Type*) : Type _ :=
  MetricQuotient (commonRel (ι := ι) (X := fun _ => HalfPlane) fun _ => HalfPlane.boundary)

namespace Notebook

variable {ι : Type*}

/-- The point `x` of the page `i`. -/
noncomputable def mk (i : ι) (x : HalfPlane) : Notebook ι :=
  MetricQuotient.mk _ (DisjointUnion.mk (X := fun _ => HalfPlane) i x)

theorem edist_mk_same (i : ι) (x y : HalfPlane) : edist (mk i x) (mk i y) = edist x y :=
  gluingEDist_commonRel_same (ι := ι) (X := fun _ => HalfPlane)
    (Φ := fun _ => HalfPlane.boundary) (fun _ _ _ _ => rfl) x y

theorem edist_mk_of_ne {i j : ι} (h : i ≠ j) (x y : HalfPlane) : edist (mk i x) (mk j y) =
    ⨅ z, edist x (HalfPlane.boundary z) + edist (HalfPlane.boundary z) y :=
  gluingEDist_commonRel_of_ne (ι := ι) (X := fun _ => HalfPlane)
    (Φ := fun _ => HalfPlane.boundary) (fun _ _ _ _ => rfl) h x y

/-- The common line of the pages. -/
noncomputable def line : Set (Notebook ι) := {p | ∃ i z, p = mk i (HalfPlane.boundary z)}

/-- The page `i` without the common line. -/
noncomputable def openPage (i : ι) : Set (Notebook ι) :=
  mk i '' {x : HalfPlane | 0 < (x : EuclideanSpace ℝ (Fin 2)) 1}

theorem mk_boundary_eq (i j : ι) (z : ℝ) :
    mk i (HalfPlane.boundary z) = mk j (HalfPlane.boundary z) :=
  MetricQuotient.mk_eq_of_rel (commonRel_mk _ i j z)

/-- The second coordinate is at most the distance from the boundary line. -/
theorem ofReal_sub_le_edist (x y : HalfPlane) :
    ENNReal.ofReal ((x : EuclideanSpace ℝ (Fin 2)) 1 - (y : EuclideanSpace ℝ (Fin 2)) 1) ≤
      edist x y := by
  rw [Subtype.edist_eq, edist_dist]
  refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (p := 2)
    ((x : EuclideanSpace ℝ (Fin 2)) - (y : EuclideanSpace ℝ (Fin 2))) 1

theorem mem_openPage_of_edist_lt {i : ι} {x : HalfPlane} {p : Notebook ι}
    (h : edist (mk i x) p < ENNReal.ofReal ((x : EuclideanSpace ℝ (Fin 2)) 1)) :
    p ∈ openPage i := by
  obtain ⟨q, rfl⟩ := MetricQuotient.mk_surjective p
  induction q using DisjointUnion.ind with | _ j y => ?_
  by_cases hij : i = j
  · subst hij
    refine mem_image_of_mem _ ?_
    have h1 := (ofReal_sub_le_edist x y).trans_lt ((edist_mk_same i x y).symm.trans_lt h)
    by_contra hy
    have : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := le_antisymm (not_lt.1 hy) y.2
    rw [this, sub_zero] at h1
    exact h1.false
  · refine absurd h (not_lt.2 ((le_iInf fun z => ?_).trans_eq (edist_mk_of_ne hij x y).symm))
    refine le_trans ?_ (le_add_right (ofReal_sub_le_edist x (HalfPlane.boundary z)))
    simp [HalfPlane.boundary]

theorem isOpen_openPage (i : ι) : IsOpen (openPage i) := by
  refine EMetric.isOpen_iff.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, ENNReal.ofReal_pos.2 hx, fun p hp => mem_openPage_of_edist_lt (x := x) ?_⟩
  rwa [edist_comm]

theorem pairwise_disjoint_openPage :
    Pairwise fun i j : ι => Disjoint (openPage i) (openPage j) := by
  intro i j hij
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hxy⟩
  have h : edist (mk i x) (mk j y) = 0 := by rw [hxy, edist_self]
  rw [edist_mk_of_ne hij] at h
  refine (ENNReal.ofReal_pos.2 hx).not_ge (h ▸ le_iInf fun z => ?_)
  refine le_trans ?_ (le_add_right (ofReal_sub_le_edist x (HalfPlane.boundary z)))
  simp [HalfPlane.boundary]

theorem line_eq_compl : line = (⋃ i : ι, openPage i)ᶜ := by
  refine subset_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨i, z, rfl⟩ h
    obtain ⟨j, x, hx, h⟩ := mem_iUnion.1 h
    have h' : edist (mk j x) (mk j (HalfPlane.boundary z)) = 0 := by
      rw [h, mk_boundary_eq i j, edist_self]
    rw [edist_mk_same, edist_eq_zero] at h'
    rw [h'] at hx
    exact lt_irrefl (0 : ℝ) hx
  · obtain ⟨q, rfl⟩ := MetricQuotient.mk_surjective p
    induction q using DisjointUnion.ind with | _ j y => ?_
    have hy : (y : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      by_contra h
      exact hp (mem_iUnion.2 ⟨j, y, y.2.lt_of_ne' h, rfl⟩)
    refine ⟨j, (y : EuclideanSpace ℝ (Fin 2)) 0, ?_⟩
    have : y = HalfPlane.boundary ((y : EuclideanSpace ℝ (Fin 2)) 0) := by
      ext k
      fin_cases k
      · rfl
      · exact hy
    rw [← this]
    rfl

end Notebook

/-- **Example 2.2.7** (p. 33), the notebook: for each path there are countably many disjoint
intervals, each mapped to one page without the common line, such that the length of the path is the
sum of the lengths of its restrictions to these intervals and of the integral over the common line
of the number of the parameters. -/
theorem example_2_2_7_notebook {ι : Type*} [MeasurableSpace (Notebook ι)] [BorelSpace (Notebook ι)]
    {γ : ℝ → Notebook ι} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) :
    ∃ J : Set (ℝ × ℝ), J.Countable ∧
      (∀ p ∈ J, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
        ∃ i, MapsTo γ (Ioo p.1 p.2) (Notebook.openPage i)) ∧
      J.PairwiseDisjoint (fun p => Ioo p.1 p.2) ∧
      eVariationOn γ (Icc a b) = ∑' p : J, eVariationOn γ (Icc p.1.1 p.1.2) +
        ∫⁻ y in Notebook.line, ((Icc a b ∩ γ ⁻¹' {y}).encard : ℝ≥0∞) ∂μH[1] := by
  have hclosed : IsClosed (Notebook.line (ι := ι)) := by
    rw [Notebook.line_eq_compl]
    exact (isOpen_iUnion fun i => Notebook.isOpen_openPage i).isClosed_compl
  obtain ⟨J, hJc, hJ, hJd, h⟩ := example_2_2_7 hγ hclosed
  refine ⟨J, hJc, fun p hp => ?_, hJd, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hJ p hp
  exact ⟨h1, h2, h3, exists_mapsTo_piece hγ h1 h2 h3 Notebook.isOpen_openPage
    Notebook.pairwise_disjoint_openPage (by rw [Notebook.line_eq_compl, compl_compl]) h4⟩

end MetricGeometry
