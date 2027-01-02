import SphericalRips.RipsKatzFace
import TopComb.Polytopes.PlanarGraphs
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The bipartite double cover of the tight graph is planar

Manuscript, Appendix A ("Reduction to graphs"), property (4): the bipartite double cover of the
tight graph of a positively stressed set `S ⊂ S²` is planar. Its vertex set is two copies of `S`,
with an edge from `y` in the first copy to `x` in the second whenever `x y` is a tight pair.

The manuscript draws the double cover on the boundary of `conv S` and uses Katz's theorem to know
the facets. The drawing below needs only the faces `F_x`, so **no input from Katz** is used:
* the vertex `y` of the first copy is the point `y`;
* the vertex `x` of the second copy is the point `-a x ∈ F_x`;
* the edge `y x` is the segment from `y` to `-a x` in `F_x`.

Inner products show that these segments meet only at common ends. Radial projection is injective on
the union of the planes `⟪x, ·⟫ = -a` intersected with the polar body. Stereographic projection from
a direction outside the finitely many planes `span {x, y}` then gives a drawing in `ℝ²`.

* `tightCover S a`: the bipartite double cover, a simple graph on `S ⊕ S`.
* `IsStressedSet.isPlanarGraph_tightCover`: **it is planar** (`a < 1/2`).
-/

noncomputable section

open Finset Real Set
open scoped RealInnerProductSpace

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-- The relation of the double cover: `y` in the first copy, `x` in the second, `y ∈ T(x)`. -/
def tightCoverRel (S : Finset (Eu 3)) (a : ℝ) : (S ⊕ S) → (S ⊕ S) → Prop
  | Sum.inl y, Sum.inr x => (y : Eu 3) ∈ tightNbrs S a x
  | _, _ => False

/-- **The bipartite double cover of the tight graph** (manuscript, Appendix A, property (4)):
vertex set two copies of `S`, an edge from `y` in the first copy to `x` in the second whenever
`⟪x, y⟫ = -a`, `x ≠ y`. -/
def tightCover (S : Finset (Eu 3)) (a : ℝ) : SimpleGraph (S ⊕ S) :=
  SimpleGraph.fromRel (tightCoverRel S a)

/-- The position of a vertex of the double cover: `y` for the first copy, `-a x` for the second. -/
def coverPoint (a : ℝ) : (S ⊕ S) → Eu 3
  | Sum.inl y => y
  | Sum.inr x => (-a) • (x : Eu 3)

theorem tightCover_adj_cases {u v : S ⊕ S} (h : (tightCover S a).Adj u v) :
    ∃ y x : S, (y : Eu 3) ∈ tightNbrs S a x ∧
      ((u = Sum.inl y ∧ v = Sum.inr x) ∨ (u = Sum.inr x ∧ v = Sum.inl y)) := by
  obtain ⟨-, h⟩ := h
  rcases h with h | h
  · rcases u with y | x <;> rcases v with y' | x' <;> simp only [tightCoverRel] at h
    exact ⟨y, x', h, Or.inl ⟨rfl, rfl⟩⟩
  · rcases u with y | x <;> rcases v with y' | x' <;> simp only [tightCoverRel] at h
    exact ⟨y', x, h, Or.inr ⟨rfl, rfl⟩⟩

section Geometry

variable (hunit : ∀ v ∈ S, ‖v‖ = 1) (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -a ≤ ⟪v, u⟫)
  (ha0 : 0 < a) (ha1 : a < 1)
include hunit hpair ha0 ha1

omit hpair ha0 ha1 in
theorem inner_le_one_of_mem {v u : Eu 3} (hv : v ∈ S) (hu : u ∈ S) : ⟪v, u⟫ ≤ 1 := by
  have := real_inner_le_norm v u
  rw [hunit v hv, hunit u hu] at this; linarith

omit hpair ha0 ha1 in
theorem inner_lt_one_of_ne_mem {v u : Eu 3} (hv : v ∈ S) (hu : u ∈ S) (hne : v ≠ u) :
    ⟪v, u⟫ < 1 := by
  refine lt_of_le_of_ne (inner_le_one_of_mem hunit hv hu) fun h => hne ?_
  have h1 : ‖v - u‖ ^ 2 = 0 := by
    rw [@norm_sub_sq_real, hunit v hv, hunit u hu, h]; ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

omit ha1 in
theorem le_inner_of_mem {v u : Eu 3} (hv : v ∈ S) (hu : u ∈ S) : -a ≤ ⟪v, u⟫ := by
  by_cases h : v = u
  · subst h; rw [inner_self_eq_one_of_mem hunit hv]; linarith
  · exact hpair v hv u hu h

/-- The vertex points do not lie on the open edge segments. -/
theorem coverPoint_notMem_openSegment {y x : S} (hyx : (y : Eu 3) ∈ tightNbrs S a x)
    (w : S ⊕ S) : coverPoint a w ∉ openSegment ℝ (y : Eu 3) ((-a) • (x : Eu 3)) := by
  have hxy : ⟪(x : Eu 3), y⟫ = -a := (mem_tightNbrs.1 hyx).2.2
  have hxx := inner_self_eq_one_of_mem hunit x.2
  have hyy := inner_self_eq_one_of_mem hunit y.2
  rintro ⟨s, t, hs, ht, hst, hz⟩
  rcases w with v | x'
  · simp only [coverPoint] at hz
    have h1 := congrArg (fun z => ⟪(v : Eu 3), z⟫) hz
    simp only [inner_add_right, inner_smul_right, inner_self_eq_one_of_mem hunit v.2] at h1
    have e1 := inner_le_one_of_mem hunit v.2 y.2
    have e2 := le_inner_of_mem hunit hpair ha0 v.2 x.2
    nlinarith [mul_pos ht ha0]
  · simp only [coverPoint] at hz
    have h1 := congrArg (fun z => ⟪(x : Eu 3), z⟫) hz
    simp only [inner_add_right, inner_smul_right, hxy, hxx] at h1
    have hxx' : ⟪(x : Eu 3), x'⟫ = 1 := by
      have : a * (⟪(x : Eu 3), x'⟫ - 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have hx' : x = x' := by
      by_contra hne
      exact absurd hxx' (inner_lt_one_of_ne_mem hunit x.2 x'.2 (fun e => hne (Subtype.ext e))).ne
    subst hx'
    have h2 := congrArg (fun z => ⟪(y : Eu 3), z⟫) hz
    simp only [inner_add_right, inner_smul_right, hyy, real_inner_comm (x : Eu 3) y, hxy] at h2
    nlinarith [mul_pos hs (show (0 : ℝ) < 1 - a ^ 2 by nlinarith)]

omit ha1 in
/-- Different edge segments have disjoint interiors. -/
theorem disjoint_openSegment_cover {y x y' x' : S} (hyx : (y : Eu 3) ∈ tightNbrs S a x)
    (hyx' : (y' : Eu 3) ∈ tightNbrs S a x') (hne : (y, x) ≠ (y', x')) :
    Disjoint (openSegment ℝ (y : Eu 3) ((-a) • (x : Eu 3)))
      (openSegment ℝ (y' : Eu 3) ((-a) • (x' : Eu 3))) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', hz⟩
  have hxy : ⟪(x : Eu 3), y⟫ = -a := (mem_tightNbrs.1 hyx).2.2
  have hxy' : ⟪(x' : Eu 3), y'⟫ = -a := (mem_tightNbrs.1 hyx').2.2
  have hxx' := inner_self_eq_one_of_mem hunit x'.2
  by_cases hx : x = x'
  · subst hx
    have hy : y ≠ y' := fun e => hne (by rw [e])
    have hm := inner_lt_one_of_ne_mem hunit y.2 y'.2 (fun e => hy (Subtype.ext e))
    have hyy := inner_self_eq_one_of_mem hunit y.2
    have hyy' := inner_self_eq_one_of_mem hunit y'.2
    have h1 := congrArg (fun z => ⟪(y : Eu 3), z⟫) hz
    have h2 := congrArg (fun z => ⟪(y' : Eu 3), z⟫) hz
    simp only [inner_add_right, inner_smul_right, hyy, hyy', real_inner_comm (x : Eu 3) y,
      real_inner_comm (x : Eu 3) y', hxy, hxy'] at h1 h2
    rw [real_inner_comm (y : Eu 3) (y' : Eu 3)] at h2
    nlinarith [mul_pos (add_pos hs hs') (sub_pos.2 hm)]
  · have hlt := inner_lt_one_of_ne_mem hunit x'.2 x.2 (fun e => hx (Subtype.ext e).symm)
    have h1 := congrArg (fun z => ⟪(x' : Eu 3), z⟫) hz
    simp only [inner_add_right, inner_smul_right, hxy', hxx'] at h1
    have e1 := le_inner_of_mem hunit hpair ha0 x'.2 y.2
    nlinarith [mul_pos ht ha0, mul_nonneg hs.le (show 0 ≤ ⟪(x' : Eu 3), y⟫ + a by linarith)]

/-- The region where radial projection is injective: points of the polar body on some plane
`⟪x, ·⟫ = -a`. -/
def coverRegion (S : Finset (Eu 3)) (a : ℝ) : Set (Eu 3) :=
  {w | w ∈ polarBody S a ∧ ∃ x ∈ S, ⟪x, w⟫ = -a}

omit hunit hpair ha1 in
theorem ne_zero_of_mem_coverRegion {w : Eu 3} (hw : w ∈ coverRegion S a) : w ≠ 0 := by
  rintro rfl
  obtain ⟨-, x, -, h⟩ := hw
  rw [inner_zero_right] at h
  linarith

omit hunit hpair ha1 in
/-- **Radial projection is injective on `coverRegion`.** -/
theorem injOn_radial_coverRegion :
    InjOn (fun w : Eu 3 => ‖w‖⁻¹ • w) (coverRegion S a) := by
  intro w hw w' hw' h
  have hw0 := norm_pos_iff.2 (ne_zero_of_mem_coverRegion ha0 hw)
  have hw0' := norm_pos_iff.2 (ne_zero_of_mem_coverRegion ha0 hw')
  simp only at h
  set l := ‖w'‖ * ‖w‖⁻¹ with hl
  have hl0 : 0 < l := mul_pos hw0' (inv_pos.2 hw0)
  have e : w' = l • w := by
    rw [hl, mul_smul, h, smul_smul, mul_inv_cancel₀ hw0'.ne', one_smul]
  obtain ⟨hP, x, hx, hxw⟩ := hw
  obtain ⟨hP', x', hx', hxw'⟩ := hw'
  have h1 := hP' x hx
  rw [e, inner_smul_right, hxw] at h1
  have h2 := hP x' hx'
  rw [e, inner_smul_right] at hxw'
  have hl1 : l ≤ 1 := by nlinarith
  have hl2 : 1 ≤ l := by
    by_contra hlt
    have hlt := not_le.1 hlt
    have : ⟪x', w⟫ = -a / l := by field_simp; linarith
    rw [this] at h2
    rw [le_div_iff₀ hl0] at h2
    nlinarith
  rw [e, le_antisymm hl1 hl2, one_smul]

omit ha1 in
theorem segment_subset_coverRegion {y x : S} (hyx : (y : Eu 3) ∈ tightNbrs S a x) :
    segment ℝ (y : Eu 3) ((-a) • (x : Eu 3)) ⊆ coverRegion S a := by
  have hxy : ⟪(x : Eu 3), y⟫ = -a := (mem_tightNbrs.1 hyx).2.2
  have hxx := inner_self_eq_one_of_mem hunit x.2
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨fun v hv => ?_, x, x.2, ?_⟩
  · have e1 := le_inner_of_mem hunit hpair ha0 hv y.2
    have e2 := inner_le_one_of_mem hunit hv x.2
    simp only [inner_add_right, inner_smul_right]
    nlinarith [mul_nonneg hs (show 0 ≤ ⟪v, y⟫ + a by linarith),
      mul_nonneg ht (mul_nonneg ha0.le (show 0 ≤ 1 - ⟪v, x⟫ by linarith))]
  · simp only [inner_add_right, inner_smul_right, hxy, hxx]
    linear_combination (-a) * hst

omit hunit hpair ha0 ha1 in
theorem segment_subset_span {y x : S} :
    segment ℝ (y : Eu 3) ((-a) • (x : Eu 3)) ⊆
      (Submodule.span ℝ {(x : Eu 3), (y : Eu 3)} : Set (Eu 3)) := by
  rintro z ⟨s, t, -, -, -, rfl⟩
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

end Geometry

/-- **The bipartite double cover of the tight graph is planar** (manuscript, Appendix A, property
(4)). It holds for every positively stressed set on `S²` at `a < 1/2`, without Katz's theorem. -/
theorem IsStressedSet.isPlanarGraph_tightCover (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    TopComb.IsPlanarGraph (tightCover S a) := by
  classical
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  have ha0 := hS.alpha_pos
  have ha1 : a < 1 := by linarith
  -- every point has a tight neighbour
  have hnbr : ∀ x : S, ∃ y : S, (y : Eu 3) ∈ tightNbrs S a x := by
    intro x
    obtain ⟨y, hy⟩ := (card_pos (s := tightNbrs S a x)).1
      (by have := hS.three_le_card_tightNbrs ha x.2; omega)
    exact ⟨⟨y, (mem_tightNbrs.1 hy).1⟩, hy⟩
  have hsymm : ∀ x y : S, (y : Eu 3) ∈ tightNbrs S a x → (x : Eu 3) ∈ tightNbrs S a y := by
    intro x y h
    obtain ⟨-, hne, hxy⟩ := mem_tightNbrs.1 h
    exact mem_tightNbrs.2 ⟨x.2, Ne.symm hne, by rw [real_inner_comm]; exact hxy⟩
  -- the drawing in `ℝ³`
  have hpinj : Function.Injective (coverPoint (S := S) a) := by
    have hna : ∀ x : S, ‖(-a) • (x : Eu 3)‖ = a := fun x => by
      rw [norm_smul, hunit x x.2, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
    rintro (y | x) (y' | x') h <;> simp only [coverPoint] at h
    · rw [Subtype.ext h]
    · have := congrArg norm h; rw [hunit y y.2, hna] at this; linarith
    · have := congrArg norm h; rw [hunit y' y'.2, hna] at this; linarith
    · rw [Subtype.ext (smul_right_injective (Eu 3) (neg_ne_zero.2 ha0.ne') h)]
  have hseg : ∀ u v, (tightCover S a).Adj u v → ∃ y x : S, (y : Eu 3) ∈ tightNbrs S a x ∧
      openSegment ℝ (coverPoint a u) (coverPoint a v) =
        openSegment ℝ (y : Eu 3) ((-a) • (x : Eu 3)) ∧
      segment ℝ (coverPoint a u) (coverPoint a v) = segment ℝ (y : Eu 3) ((-a) • (x : Eu 3)) ∧
      s(u, v) = s(Sum.inl y, Sum.inr x) := by
    intro u v h
    obtain ⟨y, x, hyx, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := tightCover_adj_cases h
    · exact ⟨y, x, hyx, rfl, rfl, rfl⟩
    · exact ⟨y, x, hyx, openSegment_symm _ _ _, segment_symm _ _ _, Sym2.eq_swap⟩
  let D := TopComb.GraphDrawing.ofSegments (tightCover S a) (coverPoint a) hpinj
    (fun u v w h => by
      obtain ⟨y, x, hyx, ho, -, -⟩ := hseg u v h
      rw [ho]
      exact coverPoint_notMem_openSegment hunit hpair ha0 ha1 hyx w)
    (fun u v u' v' h h' hne => by
      obtain ⟨y, x, hyx, ho, -, he⟩ := hseg u v h
      obtain ⟨y', x', hyx', ho', -, he'⟩ := hseg u' v' h'
      rw [ho, ho']
      refine disjoint_openSegment_cover hunit hpair ha0 hyx hyx' fun e => hne ?_
      rw [he, he']
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl)
  -- a pole outside the planes `span {x, y}`
  let ι := {p : S × S // (p.2 : Eu 3) ∈ tightNbrs S a p.1}
  let sp : ι → Submodule ℝ (Eu 3) := fun p =>
    Submodule.span ℝ {((p.1.1 : S) : Eu 3), ((p.1.2 : S) : Eu 3)}
  have hsp : ∀ p, sp p ≠ ⊤ := by
    intro p h
    have h1 := finrank_span_finset_le_card (R := ℝ)
      ({((p.1.1 : S) : Eu 3), ((p.1.2 : S) : Eu 3)} : Finset (Eu 3))
    rw [coe_insert, coe_singleton] at h1
    have h2 := Finset.card_le_two (a := ((p.1.1 : S) : Eu 3)) (b := ((p.1.2 : S) : Eu 3))
    have h3 : Module.finrank ℝ (sp p) = 3 := by
      rw [h, finrank_top, finrank_euclideanSpace_fin]
    have h4 : Module.finrank ℝ (sp p) ≤ 2 := h1.trans h2
    omega
  obtain ⟨v₀, hv₀⟩ := Submodule.exists_forall_notMem_of_forall_ne_top sp hsp
  have hv₀0 : v₀ ≠ 0 := by
    obtain ⟨x⟩ : Nonempty S := ⟨⟨_, hS.1.choose_spec⟩⟩
    obtain ⟨y, hy⟩ := hnbr x
    exact fun h => hv₀ ⟨(x, y), hy⟩ (h ▸ Submodule.zero_mem _)
  let N : Metric.sphere (0 : Eu 3) 1 := ⟨‖v₀‖⁻¹ • v₀, by
    simp [norm_smul, norm_ne_zero_iff.2 hv₀0]⟩
  let X' : Set (Eu 3) := {w | w ∈ coverRegion S a ∧
    ∃ p : ι, w ∈ (sp p : Set (Eu 3))}
  have hsegX : ∀ y x : S, (y : Eu 3) ∈ tightNbrs S a x →
      segment ℝ (y : Eu 3) ((-a) • (x : Eu 3)) ⊆ X' := fun y x hyx z hz =>
    ⟨segment_subset_coverRegion hunit hpair ha0 hyx hz, ⟨(x, y), hyx⟩,
      segment_subset_span hz⟩
  have hptX : ∀ u : S ⊕ S, coverPoint a u ∈ X' := by
    rintro (y | x)
    · obtain ⟨x, hx⟩ := hnbr y
      exact hsegX y x (hsymm y x hx) (left_mem_segment _ _ _)
    · obtain ⟨y, hy⟩ := hnbr x
      exact hsegX y x hy (right_mem_segment _ _ _)
  let D' := D.codRestrict X' hptX fun e t => by
    have hadj : (tightCover S a).Adj (Quot.out e.1).1 (Quot.out e.1).2 :=
      (congrArg (· ∈ (tightCover S a).edgeSet) (Quot.out_eq e.1)).mpr e.2
    obtain ⟨y, x, hyx, -, hs, -⟩ := hseg _ _ hadj
    refine hsegX y x hyx (hs ▸ ?_)
    rw [segment_eq_image_lineMap]
    exact ⟨t, t.2, rfl⟩
  -- radial and stereographic projection
  have hnorm {w : Eu 3} (hw : w ∈ X') : w ≠ 0 := ne_zero_of_mem_coverRegion ha0 hw.1
  let r (w : Eu 3) (hw : w ∈ X') : Metric.sphere (0 : Eu 3) 1 :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, hnorm hw]⟩
  have : Fact (Module.finrank ℝ (Eu 3) = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  let st := stereographic' 2 N
  have hinj := injOn_radial_coverRegion (S := S) ha0
  have hsrc (w : X') : r w.1 w.2 ∈ st.source := by
    rw [stereographic'_source]
    intro h
    obtain ⟨p, hp⟩ := w.2.2
    have h1 : ‖(w : Eu 3)‖⁻¹ • (w : Eu 3) = ‖v₀‖⁻¹ • v₀ :=
      congrArg Subtype.val (Set.mem_singleton_iff.1 h)
    have h2 : v₀ = (‖v₀‖ * ‖(w : Eu 3)‖⁻¹) • (w : Eu 3) := by
      rw [mul_smul, h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv₀0), one_smul]
    exact hv₀ p (h2 ▸ Submodule.smul_mem _ _ hp)
  refine ⟨D'.map ⟨fun w => st (r w.1 w.2), ?_⟩ ?_⟩
  · refine st.continuousOn.comp_continuous (Continuous.subtype_mk ?_ _) hsrc
    exact (continuous_subtype_val.norm.inv₀ fun w => norm_ne_zero_iff.2 (hnorm w.2)).smul
      continuous_subtype_val
  · intro w w' hww
    have h1 := st.injOn (hsrc w) (hsrc w') hww
    exact Subtype.ext (hinj w.2.1 w'.2.1 (congrArg Subtype.val h1))

end SphericalRips
