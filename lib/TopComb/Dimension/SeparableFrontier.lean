module

public import TopComb.Dimension.SimultaneousFrontier
import PaperLib.Topology.Dimension.MetricCompactification
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Topology.Compactness.Lindelof

/-!
# Small frontiers in separable metrizable spaces

For the frontier construction of Kushkuley and Balanov, Lemma 1.3, Hurewicz's
dimension-preserving compactification first gives small frontiers around compact
sets. To treat an arbitrary closed set we take a countable cover by such
neighbourhoods. Deleting earlier closures gives disjoint open sets, and the
countable closed sum theorem bounds the dimension of their complement.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopComb

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {n : ℕ} {K W : Set X}

/-- In a separable metrizable space, a compact set admits arbitrarily small open
neighbourhoods with frontier of dimension at most one less than the ambient bound.
Its image is closed in a dimension-preserving compactification. -/
theorem exists_open_separable_frontier_of_isCompact [SeparableSpace X]
    (hd : HasCoveringDimLE X (n + 1)) (hk : IsCompact K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ HasCoveringDimLE (frontier U) n := by
  obtain ⟨Z, _, _, e, he, _, hZ⟩ := exists_compactMetric_denseEmbedding_hasCoveringDimLE hd
  obtain ⟨V, hv, rfl⟩ := he.isInducing.isOpen_iff.mp hw
  have hd' : HasCoveringDimLE (univ : Set Z) (n + 1) := IsEmbedding.subtypeVal.hasCoveringDimLE hZ
  obtain ⟨B, hb, hkb, hbv, hdim⟩ := exists_open_simultaneous_frontier
    (fun _ : Unit => (univ : Set Z)) (fun _ => isClosed_univ) (fun _ => n) (fun _ => hd')
    (hk.image he.continuous).isClosed hv (image_subset_iff.mpr hs)
  refine ⟨e ⁻¹' B, hb.preimage he.continuous, image_subset_iff.mp hkb,
    (he.continuous.closure_preimage_subset B).trans (preimage_mono hbv), ?_⟩
  have hB : HasCoveringDimLE (frontier B) n :=
    (IsEmbedding.inclusion (subset_inter Subset.rfl (subset_univ _))).hasCoveringDimLE (hdim ())
  exact (he.restrict (show MapsTo e (frontier (e ⁻¹' B)) (frontier B) from
    he.continuous.frontier_preimage_subset B)).hasCoveringDimLE hB

/-- A countable open cover by sets with small frontiers has a disjoint open
refinement whose closures cover, with a lower-dimensional uncovered set.
An enumeration makes every initial segment finite. -/
theorem exists_disjoint_refinement_of_countable_small_frontiers {ι : Type*} [Countable ι]
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hd : ∀ i, HasCoveringDimLE (frontier (U i)) n) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (⋃ i, closure (V i)) = univ ∧
      HasCoveringDimLE ((⋃ i, V i)ᶜ : Set X) n := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let P i := ⋃ j ∈ e ⁻¹' Iio (e i), closure (U j)
  have hp (i) : IsOpen (P i)ᶜ :=
    ((finite_Iio (e i)).preimage he.injOn |>.isClosed_biUnion
      (fun j _ => isClosed_closure (s := U j))).isOpen_compl
  let V i := U i ∩ (P i)ᶜ
  have hmin (x : X) : ∃ i, x ∈ closure (U i) ∧ x ∉ P i := by
    let A := {i | x ∈ closure (U i)}
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hc.ge (mem_univ x))
    have ha : A.Nonempty := ⟨k, subset_closure hk⟩
    have h : WellFounded (fun i j => e i < e j) := Nat.lt_wfRel.wf.onFun
    refine ⟨h.min A ha, h.min_mem A ha, fun hx => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact h.not_lt_min A (x := j) hxj hj
  have hdisj {i j} (h : e i < e j) : Disjoint (V i) (V j) :=
    disjoint_left.mpr fun _ hi hj => hj.2 (mem_iUnion₂.mpr ⟨i, h, subset_closure hi.1⟩)
  refine ⟨V, fun i => (ho i).inter (hp i), fun _ => inter_subset_left,
    fun _ _ hij => (lt_or_gt_of_ne (he.ne hij)).elim hdisj (fun h => (hdisj h).symm), ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hmin x
    exact mem_iUnion.mpr ⟨i, (hp i).closure_inter hi⟩
  · let Z := (⋃ i, V i)ᶜ
    let F i := (Subtype.val : Z → X) ⁻¹' frontier (U i)
    refine hasCoveringDimLE_of_countable_isClosed_cover (F := F)
      (fun _ => isClosed_frontier.preimage continuous_subtype_val) ?_ fun i => ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi, hp'⟩ := hmin x
      exact mem_iUnion.mpr ⟨i, hi, fun h =>
        x.2 (mem_iUnion.mpr ⟨i, interior_subset h, hp'⟩)⟩
    · have h : MapsTo (Subtype.val : Z → X) (F i) (frontier (U i)) := fun _ hx => hx
      exact (IsEmbedding.subtypeVal.restrict h).hasCoveringDimLE (hd i)

/-- **Small frontiers in separable metrizable spaces** (Kushkuley and Balanov,
Lemma 1.3). A closed set has arbitrarily small open neighbourhoods with frontier
of dimension at most one less than the prescribed positive dimension bound. -/
theorem exists_open_separable_frontier [SeparableSpace X]
    (hd : HasCoveringDimLE X (n + 1)) (hk : IsClosed K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧ HasCoveringDimLE (frontier U) n := by
  let _ := metrizableSpaceMetric X
  have := UniformSpace.secondCountable_of_separable X
  obtain ⟨M, hm, hkm, hmw⟩ := normal_exists_closure_subset hk hw hs
  obtain ⟨L, hl, hkl, hlm⟩ := normal_exists_closure_subset hk hm hkm
  have aux (x : X) : ∃ B : Set X, IsOpen B ∧ x ∈ B ∧
      (B ⊆ M ∨ B ⊆ Lᶜ) ∧ HasCoveringDimLE (frontier B) n := by
    by_cases hx : x ∈ M
    · obtain ⟨B, hb, hxb, hbm, hdim⟩ := exists_open_separable_frontier_of_isCompact
        hd isCompact_singleton hm (singleton_subset_iff.mpr hx)
      exact ⟨B, hb, hxb (mem_singleton _), .inl (subset_closure.trans hbm), hdim⟩
    · have hx' : x ∈ (closure L)ᶜ := fun h => hx (hlm h)
      obtain ⟨B, hb, hxb, hbl, hdim⟩ := exists_open_separable_frontier_of_isCompact
        hd isCompact_singleton isClosed_closure.isOpen_compl (singleton_subset_iff.mpr hx')
      exact ⟨B, hb, hxb (mem_singleton _),
        .inr ((subset_closure.trans hbl).trans (compl_subset_compl.mpr subset_closure)), hdim⟩
  choose B hb hx hb' hdim using aux
  obtain ⟨s, hsc, hcov⟩ := LindelofSpace.elim_nhds_subcover B fun x => (hb x).mem_nhds (hx x)
  have := hsc.to_subtype
  rw [biUnion_eq_iUnion] at hcov
  obtain ⟨V, hv, hvb, hp, _, hdv⟩ := exists_disjoint_refinement_of_countable_small_frontiers
    (fun i : s => hb i) hcov (fun i : s => hdim i)
  let A := {i : s | B i ⊆ M}
  let U := L ∪ ⋃ i ∈ A, V i
  have hu : IsOpen U := hl.union (isOpen_biUnion fun i _ => hv i)
  have hum : U ⊆ M := union_subset (subset_closure.trans hlm)
    (iUnion₂_subset fun i hi => (hvb i).trans hi)
  refine ⟨U, hu, hkl.trans subset_union_left, (closure_mono hum).trans hmw, ?_⟩
  suffices frontier U ⊆ (⋃ i, V i)ᶜ from (IsEmbedding.inclusion this).hasCoveringDimLE hdv
  intro x hx' hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  by_cases h : i ∈ A
  · exact hx'.2 (mem_interior_iff_mem_nhds.mpr
      (hu.mem_nhds (Or.inr (mem_iUnion₂.mpr ⟨i, h, hi⟩))))
  have hd' : U ⊆ (V i)ᶜ := by
    rintro y (hy | hy) hyi
    · exact (hb' i).resolve_left h (hvb i hyi) hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
    exact disjoint_left.mp (hp (show j ≠ i from fun e => h (e ▸ hj))) hyj hyi
  exact closure_minimal hd' (hv i).isClosed_compl hx'.1 hi

end TopComb
