module

public import TopComb.Dimension.PaperLib
public import TopComb.Dimension.ZeroMesh
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Simultaneous small frontiers in compact metrizable spaces

A Baire argument gives separating functions with small zero sets on a countable
family of closed subspaces. A bounded Tietze extension carries a perturbation on a
single subspace to the ambient space. This gives a simultaneous form of the small
frontier construction used by Kushkuley and Balanov.
-/

@[expose] public section

open Set Topology TopologicalSpace Metric

namespace TopComb

section Metric

variable {Z : Type*} [MetricSpace Z] {n : ℕ} {ε : ℝ}

/-- A fixed open cover of the zeros also covers the zeros of all nearby maps.
Indeed, the maps with a zero outside the open union form a closed projection. -/
theorem isOpen_setOf_hasSmallZeroCover (Z : Type*) [MetricSpace Z] [CompactSpace Z]
    (n : ℕ) (ε : ℝ) : IsOpen {g : C(Z, ℝ) | HasSmallZeroCover g n ε} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro g ⟨k, U, ho, hm, hz, hp⟩
  let B : Set (C(Z, ℝ) × Z) := {p | p.1 p.2 = 0} ∩ Prod.snd ⁻¹' (⋃ i, U i)ᶜ
  have hb : IsClosed B := (isClosed_eq continuous_eval continuous_const).inter
    ((isOpen_iUnion ho).isClosed_compl.preimage continuous_snd)
  refine ⟨(Prod.fst '' B)ᶜ, ?_, (isClosedMap_fst_of_compactSpace B hb).isOpen_compl, ?_⟩
  · intro f hf
    refine ⟨k, U, ho, hm, fun x hx => ?_, hp⟩
    by_contra he
    exact hf ⟨(f, x), ⟨hx, fun h => he (mem_iUnion.mp h)⟩, rfl⟩
  · rintro ⟨⟨f, x⟩, ⟨hx, hy⟩, rfl⟩
    exact hy (mem_iUnion.mpr (hz x hx))

/-- Small covers of the zeros at all scales bound the dimension of every
compact metric space mapping isometrically into those zeros. -/
theorem hasCoveringDimLE_of_forall_hasSmallZeroCover {g : C(Z, ℝ)}
    (h : ∀ k : ℕ, HasSmallZeroCover g n (1 / (k + 1 : ℝ)))
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] {e : Y → Z} (he : Isometry e)
    (hz : ∀ y, g (e y) = 0) : HasCoveringDimLE Y n := by
  apply coveringDimLE_iff_hasCoveringDimLE.mp
  intro ι hι V ho hc
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨ι, hι, V, ho, hc, fun i => ⟨i, Subset.rfl⟩, fun y => isEmptyElim y⟩
  obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc.ge
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, U, hu, hm, hcov, hp⟩ := h k
  refine ⟨Fin m, inferInstance, fun i => e ⁻¹' U i, fun i => (hu i).preimage he.continuous,
    eq_univ_of_forall fun y => mem_iUnion.mpr (hcov _ (hz y)), fun i => ?_, fun y => hp (e y)⟩
  rcases (e ⁻¹' U i).eq_empty_or_nonempty with hem | ⟨x, hx⟩
  · obtain ⟨j, _⟩ := hl y₀ (mem_univ _)
    exact ⟨j, hem.le.trans (empty_subset _)⟩
  obtain ⟨j, hj⟩ := hl x (mem_univ _)
  refine ⟨j, fun y hy => hj (mem_ball.mpr ?_)⟩
  rw [← he.dist_eq]
  exact (hm i _ hy _ hx).trans hk

variable [CompactSpace Z]

/-- The mesh condition on a single closed subspace is dense in the ambient
function space. Extend the difference of the two maps with the same error bound. -/
theorem dense_setOf_hasSmallZeroCover_restrict {F : Set Z} (hc : IsClosed F)
    (hd : HasCoveringDimLE F (n + 1)) (hε : 0 < ε) :
    Dense {g : C(Z, ℝ) | HasSmallZeroCover (g.restrict F) n ε} := by
  have := isCompact_iff_compactSpace.mp hc.isCompact
  refine Metric.dense_iff.mpr fun f δ hδ => ?_
  obtain ⟨g, hg, hm⟩ := exists_approx_small_zero_cover hd (f.restrict F) hδ hε
  have hb : ∀ x, (g - f.restrict F) x ∈ Ioo (-δ) δ := by
    intro x
    have h := (ContinuousMap.dist_lt_iff hδ).mp hg x
    rw [Real.dist_eq] at h
    exact abs_lt.mp h
  obtain ⟨u, hu, he⟩ := (g - f.restrict F).exists_restrict_eq_forall_mem_of_closed hb
    ⟨0, neg_lt_zero.mpr hδ, hδ⟩ hc
  refine ⟨u + f, mem_ball.mpr ((ContinuousMap.dist_lt_iff hδ).mpr fun x => ?_), ?_⟩
  · rw [Real.dist_eq, ContinuousMap.add_apply, add_sub_cancel_right]
    exact abs_lt.mpr (hu x)
  · have hh : (u + f).restrict F = g := by
      change u.restrict F + f.restrict F = g
      rw [he, sub_add_cancel]
    change HasSmallZeroCover ((u + f).restrict F) n ε
    rwa [hh]

/-- The simultaneous mesh conditions on countably many closed subspaces are
dense. Each subspace may carry a different upper bound on its dimension. -/
theorem dense_setOf_forall_hasSmallZeroCover {ι : Type*} [Countable ι]
    (F : ι → Set Z) (hc : ∀ i, IsClosed (F i)) (n : ι → ℕ)
    (hd : ∀ i, HasCoveringDimLE (F i) (n i + 1)) :
    Dense {g : C(Z, ℝ) | ∀ i, ∀ k : ℕ,
      HasSmallZeroCover (g.restrict (F i)) (n i) (1 / (k + 1 : ℝ))} := by
  let A (p : ι × ℕ) := {g : C(Z, ℝ) |
    HasSmallZeroCover (g.restrict (F p.1)) (n p.1) (1 / (p.2 + 1 : ℝ))}
  have ho (p) : IsOpen (A p) := by
    have := isCompact_iff_compactSpace.mp (hc p.1).isCompact
    exact (isOpen_setOf_hasSmallZeroCover (F p.1) _ _).preimage
      (ContinuousMap.continuous_restrict (F p.1))
  have ha (p) : Dense (A p) :=
    dense_setOf_hasSmallZeroCover_restrict (hc p.1) (hd p.1) (by positivity)
  exact (dense_iInter_of_isOpen ho ha).mono fun g hg i k => mem_iInter.mp hg (i, k)

end Metric

/-- A closed set in a compact metrizable space has arbitrarily small open
neighbourhoods whose frontier cuts each member of a countable closed family
in dimension at most one less than its prescribed positive bound. -/
theorem exists_open_simultaneous_frontier {X : Type*} {ι : Type*} [TopologicalSpace X]
    [MetrizableSpace X] [CompactSpace X] [Countable ι] (F : ι → Set X)
    (hc : ∀ i, IsClosed (F i)) (n : ι → ℕ)
    (hd : ∀ i, HasCoveringDimLE (F i) (n i + 1))
    {K W : Set X} (hk : IsClosed K) (hw : IsOpen W) (hs : K ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ W ∧
      ∀ i, HasCoveringDimLE (frontier U ∩ F i : Set X) (n i) := by
  let _ := metrizableSpaceMetric X
  obtain ⟨r, hr₀, hr₁, _⟩ := exists_continuous_zero_one_of_isClosed hk hw.isClosed_compl
    (disjoint_compl_right.mono_left hs)
  let f : C(X, ℝ) := ⟨fun x => r x - 1 / 2, r.continuous.sub continuous_const⟩
  obtain ⟨g, hg, hgf⟩ := (dense_setOf_forall_hasSmallZeroCover F hc n hd).exists_dist_lt
    f (show (0 : ℝ) < 1 / 2 by norm_num)
  have hb (x : X) : |r x - 1 / 2 - g x| < 1 / 2 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := f) x).trans_lt hgf
  let U := {x | g x < 0}
  have ho : IsOpen U := isOpen_lt g.continuous continuous_const
  have hu : closure U ⊆ {x | g x ≤ 0} :=
    closure_minimal (fun x (hx : g x < 0) => show g x ≤ 0 from hx.le)
      (isClosed_le g.continuous continuous_const)
  refine ⟨U, ho, ?_, ?_, fun i => ?_⟩
  · intro x hx
    have h : r x = 0 := hr₀ hx
    change g x < 0
    linarith [(abs_lt.mp (hb x)).1]
  · intro x hx
    by_contra hn
    have h : r x = 1 := hr₁ hn
    have hu' : g x ≤ 0 := hu hx
    linarith [(abs_lt.mp (hb x)).2]
  · have := isCompact_iff_compactSpace.mp (isClosed_frontier (s := U) |>.inter (hc i)).isCompact
    let e : ↥(frontier U ∩ F i) → F i := inclusion inter_subset_right
    refine hasCoveringDimLE_of_forall_hasSmallZeroCover (hg i) (e := e) (fun _ _ => rfl) fun x => ?_
    change g x = 0
    refine le_antisymm (hu x.2.1.1) (le_of_not_gt fun h => x.2.1.2 ?_)
    exact mem_interior_iff_mem_nhds.mpr (ho.mem_nhds h)

end TopComb
