module

public import TopComb.Cech.Homotopy
public import TopComb.Cech.PuncturedManifold
public import TopComb.TransformationGroups.CollaringTheorem

/-!
# The complement of a compact collared subspace

If a compact subspace `B` of a Hausdorff space `Y` has a collar `c : B × [0, 1) → Y`, then the
inclusion `Y - B → Y` is a homotopy equivalence: the points `c(b, s)` are pushed to
`c(b, max (s, t/2))`. This is used for the orbit space of Theorem V.2.1 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 230.

## Main results

* `TopComb.collarPushEquiv`: the inclusion of the complement of a compact collared subspace is a
  homotopy equivalence.
* `TopComb.Cech.isAcyclic_of_isCollar`: `Y` is acyclic if `Y - B` is.
* `TopComb.nonempty_chartedSpace_of_isLocallyEuclideanAt`: a space that is locally `ℝⁿ` is a
  charted space.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace unitInterval TauCeti

namespace TopComb

variable {Y : Type*} [TopologicalSpace Y] {B : Set Y} {c : B × Ico (0 : ℝ) 1 → Y}

section Push

variable (hc : IsCollar (Subtype.val : B → Y) c)
include hc

/-- The point `c(b, max (s, t/2))` of the collar for the point `c(b, s)`. -/
def collarPushOn (p : I × range c) : Y :=
  c ((hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm p.2).1,
    ⟨max ((hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm p.2).2 : ℝ) ((p.1 : ℝ) / 2),
      le_max_of_le_left (hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm p.2).2.2.1,
      max_lt (hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm p.2).2.2.2 (by
        have := p.1.2.2; linarith)⟩)

theorem continuous_collarPushOn : Continuous (collarPushOn hc) := by
  have h : Continuous fun p : I × range c =>
      hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm p.2 :=
    (Homeomorph.continuous _).comp continuous_snd
  refine hc.isOpenEmbedding.continuous.comp ((continuous_fst.comp h).prodMk
    (Continuous.subtype_mk ?_ _))
  exact (continuous_subtype_val.comp (continuous_snd.comp h)).max
    ((continuous_subtype_val.comp continuous_fst).div_const 2)

theorem collarPushOn_apply (t : I) (b : B) (s : Ico (0 : ℝ) 1) (h : c (b, s) ∈ range c) :
    collarPushOn hc (t, ⟨c (b, s), h⟩) = c (b, ⟨max (s : ℝ) ((t : ℝ) / 2),
      le_max_of_le_left s.2.1, max_lt s.2.2 (by have := t.2.2; linarith)⟩) := by
  have h₁ : hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨c (b, s), h⟩ = (b, s) :=
    hc.isOpenEmbedding.isEmbedding.toHomeomorph.symm_apply_apply (b, s)
  simp only [collarPushOn, h₁]

open Classical in
/-- **The push along a collar**: `c(b, s) ↦ c(b, max (s, t/2))`, and the identity outside the
collar. -/
def collarPush (p : I × Y) : Y :=
  if h : p.2 ∈ range c then collarPushOn hc (p.1, ⟨p.2, h⟩) else p.2

theorem collarPush_apply (t : I) (b : B) (s : Ico (0 : ℝ) 1) :
    collarPush hc (t, c (b, s)) = c (b, ⟨max (s : ℝ) ((t : ℝ) / 2),
      le_max_of_le_left s.2.1, max_lt s.2.2 (by have := t.2.2; linarith)⟩) := by
  rw [collarPush, dite_eq_left (mem_range_self _), collarPushOn_apply]

theorem collarPush_of_notMem (t : I) {y : Y} (hy : y ∉ range c) : collarPush hc (t, y) = y := by
  rw [collarPush, dite_eq_right hy]

theorem collarPush_of_le (t : I) (b : B) (s : Ico (0 : ℝ) 1) (hs : (t : ℝ) / 2 ≤ s) :
    collarPush hc (t, c (b, s)) = c (b, s) := by
  rw [collarPush_apply]
  exact congrArg c (Prod.ext rfl (Subtype.ext (max_eq_left hs)))

theorem collarPush_zero (y : Y) : collarPush hc (0, y) = y := by
  by_cases hy : y ∈ range c
  · obtain ⟨⟨b, s⟩, rfl⟩ := hy
    exact collarPush_of_le hc 0 b s (by simpa using s.2.1)
  · exact collarPush_of_notMem hc 0 hy

theorem collar_mem_iff (b : B) (s : Ico (0 : ℝ) 1) : c (b, s) ∈ B ↔ (s : ℝ) = 0 := by
  constructor
  · intro h
    have h₁ := hc.isOpenEmbedding.injective (hc.apply_zero ⟨_, h⟩)
    exact (congrArg (fun p => (p.2 : ℝ)) h₁).symm
  · intro h
    have : s = ⟨0, by norm_num⟩ := Subtype.ext h
    rw [this, hc.apply_zero]
    exact b.2

theorem collarPush_notMem (t : I) {y : Y} (hy : y ∉ B ∨ t = 1) : collarPush hc (t, y) ∉ B := by
  by_cases h : y ∈ range c
  · obtain ⟨⟨b, s⟩, rfl⟩ := h
    rw [collarPush_apply, collar_mem_iff hc]
    rw [collar_mem_iff hc] at hy
    refine ne_of_gt ?_
    rcases hy with hy | rfl
    · exact lt_max_of_lt_left (lt_of_le_of_ne s.2.1 (Ne.symm hy))
    · exact lt_max_of_lt_right (by norm_num)
  · rw [collarPush_of_notMem hc t h]
    exact fun hy => h ⟨(⟨y, hy⟩, ⟨0, by norm_num⟩), hc.apply_zero _⟩

theorem continuous_collarPush [T2Space Y] [CompactSpace B] : Continuous (collarPush hc) := by
  let K : Set Y := (fun p : B × Icc (0 : ℝ) (1 / 2) =>
    c (p.1, ⟨p.2, p.2.2.1, p.2.2.2.trans_lt (by norm_num)⟩)) '' univ
  have hK : IsClosed K := (isCompact_univ.image (hc.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).isClosed
  refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
  by_cases hy : y ∈ range c
  · have ho : IsOpen ((univ : Set I) ×ˢ range c) := isOpen_univ.prod hc.isOpenEmbedding.isOpen_range
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds ⟨trivial, hy⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : ((univ : Set I) ×ˢ range c).domRestrict (collarPush hc) = fun p =>
        collarPushOn hc (p.1.1, ⟨p.1.2, p.2.2⟩) := by
      funext p
      exact dite_eq_left p.2.2
    rw [h₁]
    exact (continuous_collarPushOn hc).comp (by fun_prop)
  · have hyK : y ∈ Kᶜ := fun ⟨p, _, hp⟩ => hy ⟨_, hp⟩
    refine (continuous_snd (X := I) (Y := Y)).continuousAt.congr ?_
    filter_upwards [(isOpen_univ.prod hK.isOpen_compl).mem_nhds
      (show (t, y) ∈ (univ : Set I) ×ˢ Kᶜ from ⟨trivial, hyK⟩)] with ⟨t', y'⟩ ⟨_, hy'⟩
    by_cases h : y' ∈ range c
    · obtain ⟨⟨b, s⟩, rfl⟩ := h
      refine (collarPush_of_le hc t' b s ?_).symm
      by_contra hlt
      exact hy' ⟨(b, ⟨s, s.2.1, by have := t'.2.2; linarith⟩), trivial, rfl⟩
    · exact (collarPush_of_notMem hc t' h).symm

/-- **The inclusion of the complement of a compact collared subspace** `Y - B → Y` is a homotopy
equivalence. -/
def collarPushEquiv [T2Space Y] [CompactSpace B] :
    ContinuousMap.HomotopyEquiv (Bᶜ : Set Y) Y where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := ⟨fun y => ⟨collarPush hc (1, y), collarPush_notMem hc 1 (.inr rfl)⟩,
    ((continuous_collarPush hc).comp (by fun_prop)).subtype_mk _⟩
  left_inv := .symm ⟨{
    toFun := fun p => ⟨collarPush hc (p.1, p.2.1), collarPush_notMem hc p.1 (.inl p.2.2)⟩
    continuous_toFun := ((continuous_collarPush hc).comp (by fun_prop)).subtype_mk _
    map_zero_left := fun y => Subtype.ext (collarPush_zero hc y.1)
    map_one_left := fun _ => rfl }⟩
  right_inv := .symm ⟨{
    toFun := collarPush hc
    continuous_toFun := continuous_collarPush hc
    map_zero_left := collarPush_zero hc
    map_one_left := fun _ => rfl }⟩

end Push

/-- **A space whose complement of a compact collared subspace is acyclic is acyclic**, for a
metrizable space `Y`. -/
theorem Cech.isAcyclic_of_isCollar {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y] {B : Set Y}
    [CompactSpace B] {c : B × Ico (0 : ℝ) 1 → Y} (hc : IsCollar (Subtype.val : B → Y) c)
    (h : Cech.IsAcyclic (Bᶜ : Set Y)) : Cech.IsAcyclic Y := by
  have : ParacompactSpace Y := HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  have : ParacompactSpace (Bᶜ : Set Y) :=
    HereditarilyParacompact.of_metrizableSpace.paracompactSpace
  have : Nonempty Y := ⟨h.1.some.1⟩
  exact h.of_isIso_cohomologyMap (collarPushEquiv hc).toFun.continuous fun i =>
    (Cech.cohomologyIsoOfHomotopyEquiv .rel Cech.intCoeff.{0} i (collarPushEquiv hc)).isIso_hom

/-- **A space that is locally `ℝⁿ` is a charted space** modelled on `ℝⁿ`. -/
theorem nonempty_chartedSpace_of_isLocallyEuclideanAt {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : ∀ x : X, IsLocallyEuclideanAt x n) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) := by
  choose φ hφ v hv using h
  exact ⟨{
    atlas := range fun x => ((hφ x).toOpenPartialHomeomorph (φ x)).symm
    chartAt := fun x => ((hφ x).toOpenPartialHomeomorph (φ x)).symm
    mem_chart_source := fun x => by
      rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨v x, hv x⟩
    chart_mem_atlas := mem_range_self }⟩

end TopComb
