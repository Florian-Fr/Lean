module

public import TopComb.TransformationGroups.OpenCone
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Conical orbit structures

Definition II.8.1 and Theorem II.8.2 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), Chapter II, Section 8 (p. 99). The book states them for orbit
structures, functions to the set of orbit types; the statements here are for labels in an
arbitrary type `α` (the remark at the end of the section allows any structure that is constant
along the rays). Paracompact spaces are Hausdorff, as in Dugundji's *Topology*, which the book
cites (p. 102).

* `TopComb.IsConical tY tB y₀`: a space `Y` labelled by `tY` is conical with base `(B, tB)` and
  vertex `y₀` (Definition II.8.1);
* `TopComb.IsConical.exists_homeomorph_eventuallyEq`: Theorem II.8.2;
* `TopComb.OpenCone.exists_homeomorph_eqOn_of_isOpenEmbedding`: Theorem II.8.2 for open cones,
  with the labels `OpenCone.label` along the rays;
* `TopComb.OpenCone.IsNormalEmbedding.exists_homeomorph`: the swindle for an embedding in normal
  position.

## Proof

Write `B[≤t]` for `{[b, s] | s ≤ t}` and `f[S]` for the image under `f : C°D → C°B` of a set `S`
given by conditions on the cone parameter; `2·` is the scaling `[b, s] ↦ [b, 2 s]`.

*Normal position.* The open embedding `f` is in normal position (`IsNormalEmbedding`) if
`B[≤1] ⊆ f[< 1/2]`, `f[≤1] ⊆ B[<2]` and `B[≤5] ⊆ f[<2]`. Every label preserving open embedding
can be brought into normal position by radial reparametrizations of the two cones: by
paracompactness (`OpenCone.exists_atMost_subset`, a partition of unity argument), there are
continuous positive functions `α₅`, `β`, `α₁` with `B[≤α₅] ⊆ f[<2]`,
`f[≤β₂] ⊆ B[<α₅/8]` for `β₂ = min β 1`, and `B[≤α₁] ⊆ f[<β₂/2]`. The piecewise linear radial
homeomorphisms through the nodes `min α₁ (α₅/2) ↦ 1`, `α₅ ↦ 5` of `C°B` and `β₂ ↦ 1`, `2 ↦ 2` of
`C°D` (`OpenCone.plData`) move `f` into normal position.

*The swindle.* For `f` in normal position let `K = f[≤1]` and `Q = 2K − f[<1]`. Then
`C°B = K ∪ Q ∪ 2Q ∪ 4Q ∪ ⋯` and `C°D = D[≤1] ∪ D[1, 2] ∪ D[2, 4] ∪ ⋯` are locally finite closed
covers. Let `φ` be the radial homeomorphism of `C°B` with `φ(t) = t/2` on `[0, 4]`, linear on
`[4, 5]` and the identity on `[5, ∞)`, and `Λ` the radial homeomorphism of `C°D` that is the
identity on `[0, 1/2]` and maps `1` to `2`. Since `B[≤5] ⊆ f[<2]`, `φ` and `φ⁻¹` preserve the
image of `f` and fix `f[2]` pointwise; on `K ⊆ B[<2]` the map `φ⁻¹` is the scaling by `2`. The
map `ψ = f⁻¹ φ⁻¹ f Λ f⁻¹ φ` (with inverse `χ = φ⁻¹ f Λ⁻¹ f⁻¹ φ f`) is a homeomorphism of `Q` onto
`D[1, 2]` with `ψ(f(d, 1)) = (d, 1)` and `ψ(2 f(d, 1)) = (d, 2)`: it agrees with `f⁻¹` on `K`
because `φ(K) ⊆ B[<1] ⊆ f[<1/2]`, where `Λ` is the identity. This plays the role of the
homeomorphism `Q ≈ Q ∪ (D × I) ≈ Q ∪ P ≈ D × [1, 2]` of the book: `φ⁻¹ f[1/2, 2]` is the collar
`2 f[1/2, 1]` of `2 f[1]` in `Q` together with `P = f[≤2] − 2 f[<1]`, and `Λ` stretches the
collar over `P`. The homeomorphism `C°D ≅ C°B` is `f` on `D[≤1]` and `2ⁿ ψ⁻¹ 2⁻ⁿ` on `D[2ⁿ, 2ⁿ⁺¹]`,
glued along the locally finite closed covers (`TopComb.LocallyFinite.exists_continuous_glue`);
the pieces agree on the overlaps because of the two boundary values of `ψ`.
-/

@[expose] public section

noncomputable section

open Set Topology Function
open scoped NNReal

namespace TopComb

namespace OpenCone

variable {B D : Type*} [TopologicalSpace B] [TopologicalSpace D]

/-! ### Two piecewise linear families with constant nodes -/

/-- The family `t ↦ t / 2` on `[0, 4]`, linear from `(4, 2)` to `(5, 5)`, the identity on
`[5, ∞)`. -/
private def phiData : RadialData B :=
  plData (.const B 4) (.const B 2) (.const B 5) (.const B 5) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)

/-- The family equal to the identity on `[0, 1/2]`, linear from `(1/2, 1/2)` to `(1, 2)`, and
`t ↦ t + 1` on `[1, ∞)`. -/
private def lamData : RadialData D :=
  plData (.const D 2⁻¹) (.const D 2⁻¹) (.const D 1) (.const D 2) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)

private theorem phi_of_le {y : OpenCone B} (hy : radius y ≤ 4) :
    (phiData : RadialData B).map y = scale 2⁻¹ y := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  rw [scale_mk]
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 4 2 5 5 s = _
  rw [plFun_of_le (by norm_num) (by exact_mod_cast hy)]
  push_cast
  ring

private theorem phi_of_ge {y : OpenCone B} (hy : 5 ≤ radius y) :
    (phiData : RadialData B).map y = y := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 4 2 5 5 s = _
  rw [plFun_of_ge (by norm_num) (by norm_num) (by exact_mod_cast hy)]
  ring

private theorem radius_phi_lt {y : OpenCone B} (hy : radius y < 5) :
    radius ((phiData : RadialData B).map y) < 5 := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  rw [← NNReal.coe_lt_coe, RadialData.coe_radius_map_mk]
  have h5 : (phiData : RadialData B).fwd b 5 = 5 := by
    change plFun 4 2 5 5 5 = 5
    rw [plFun_of_ge (by norm_num) (by norm_num) le_rfl]
    ring
  have := ((phiData : RadialData B).fwd_lt_fwd_iff b s.2 (by norm_num : (0 : ℝ) ≤ 5)).2
    (by exact_mod_cast hy)
  rw [h5] at this
  exact_mod_cast this

private theorem phiInv_of_le {y : OpenCone B} (hy : radius y ≤ 2) :
    (phiData : RadialData B).symm.map y = scale 2 y := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  rw [scale_mk]
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 2 4 5 5 s = _
  rw [plFun_of_le (by norm_num) (by exact_mod_cast hy)]
  push_cast
  ring

private theorem phiInv_of_ge {y : OpenCone B} (hy : 5 ≤ radius y) :
    (phiData : RadialData B).symm.map y = y := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 2 4 5 5 s = _
  rw [plFun_of_ge (by norm_num) (by norm_num) (by exact_mod_cast hy)]
  ring

private theorem radius_phiInv_lt {y : OpenCone B} (hy : radius y < 5) :
    radius ((phiData : RadialData B).symm.map y) < 5 := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  rw [← NNReal.coe_lt_coe, RadialData.coe_radius_map_mk]
  have h5 : (phiData : RadialData B).symm.fwd b 5 = 5 := by
    change plFun 2 4 5 5 5 = 5
    rw [plFun_of_ge (by norm_num) (by norm_num) le_rfl]
    ring
  have := ((phiData : RadialData B).symm.fwd_lt_fwd_iff b s.2 (by norm_num : (0 : ℝ) ≤ 5)).2
    (by exact_mod_cast hy)
  rw [h5] at this
  exact_mod_cast this

private theorem lam_of_le {x : OpenCone D} (hx : radius x ≤ 2⁻¹) :
    (lamData : RadialData D).map x = x := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 2⁻¹ 2⁻¹ 1 2 s = _
  rw [plFun_of_le (by norm_num) (by exact_mod_cast hx)]
  field_simp

private theorem lamInv_of_le {x : OpenCone D} (hx : radius x ≤ 2⁻¹) :
    (lamData : RadialData D).symm.map x = x := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 2⁻¹ 2⁻¹ 2 1 s = _
  rw [plFun_of_le (by norm_num) (by exact_mod_cast hx)]
  field_simp

private theorem lam_of_eq_one {x : OpenCone D} (hx : radius x = 1) :
    (lamData : RadialData D).map x = scale 2 x := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  rw [radius_mk] at hx
  subst hx
  rw [scale_mk]
  refine RadialData.map_mk_of_fwd_eq _ ?_
  change plFun 2⁻¹ 2⁻¹ 1 2 1 = _
  rw [plFun_of_ge (by norm_num) (by norm_num) le_rfl]
  norm_num

private theorem radius_lam_le {x : OpenCone D} (hx : radius x ≤ 1) :
    radius ((lamData : RadialData D).map x) ≤ 2 := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  rw [← NNReal.coe_le_coe, RadialData.coe_radius_map_mk]
  have h1 : (lamData : RadialData D).fwd b 1 = 2 := by
    change plFun 2⁻¹ 2⁻¹ 1 2 1 = 2
    rw [plFun_of_ge (by norm_num) (by norm_num) le_rfl]
    ring
  have := (lamData : RadialData D).fwd_mono b s 1 s.2 (by exact_mod_cast hx)
  rw [h1] at this
  exact_mod_cast this

private theorem radius_lamInv_le {x : OpenCone D} (hx : radius x ≤ 2) :
    radius ((lamData : RadialData D).symm.map x) ≤ 1 := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  rw [← NNReal.coe_le_coe, RadialData.coe_radius_map_mk]
  have h1 : (lamData : RadialData D).symm.fwd b 2 = 1 := by
    change plFun 2⁻¹ 2⁻¹ 2 1 2 = 1
    rw [plFun_of_ge (by norm_num) (by norm_num) le_rfl]
    ring
  have := (lamData : RadialData D).symm.fwd_mono b s 2 s.2 (by exact_mod_cast hx)
  rw [h1] at this
  exact_mod_cast this

/-! ### The swindle for cones in normal position -/

/-- An open embedding `f : C°D → C°B` in the normal position used in the proof of Theorem
II.8.2: `B × [*, 1] ⊆ f(D × [*, 1/2))`, `f(D × [*, 1]) ⊆ B × [*, 2)` and
`B × [*, 5] ⊆ f(D × [*, 2))`. -/
structure IsNormalEmbedding (f : OpenCone D → OpenCone B) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  inner : ∀ y, radius y ≤ 1 → ∃ x, radius x < 2⁻¹ ∧ f x = y
  mid : ∀ x, radius x ≤ 1 → radius (f x) < 2
  outer : ∀ y, radius y ≤ 5 → ∃ x, radius x < 2 ∧ f x = y

namespace IsNormalEmbedding

variable {f : OpenCone D → OpenCone B} (hN : IsNormalEmbedding f)
include hN

private theorem lt_radius_of_le {x : OpenCone D} (hx : 2 ≤ radius x) : 5 < radius (f x) := by
  by_contra h
  obtain ⟨x', hx', he⟩ := hN.outer (f x) (not_lt.1 h)
  rw [hN.isOpenEmbedding.injective he] at hx'
  exact (not_lt.2 hx) hx'

/-- `φ` and `φ⁻¹` preserve `f(D × [*, 2])`. -/
private theorem phi_mem {y : OpenCone B} {x : OpenCone D} (hx : radius x ≤ 2) (hy : f x = y) :
    ∃ x', radius x' ≤ 2 ∧ f x' = (phiData : RadialData B).map y := by
  by_cases h5 : 5 ≤ radius y
  · exact ⟨x, hx, by rw [phi_of_ge h5, hy]⟩
  · obtain ⟨x', hx', he⟩ := hN.outer _ (radius_phi_lt (not_le.1 h5)).le
    exact ⟨x', hx'.le, he⟩

private theorem phiInv_mem {y : OpenCone B} {x : OpenCone D} (hx : radius x ≤ 2)
    (hy : f x = y) : ∃ x', radius x' ≤ 2 ∧ f x' = (phiData : RadialData B).symm.map y := by
  by_cases h5 : 5 ≤ radius y
  · exact ⟨x, hx, by rw [phiInv_of_ge h5, hy]⟩
  · obtain ⟨x', hx', he⟩ := hN.outer _ (radius_phiInv_lt (not_le.1 h5)).le
    exact ⟨x', hx'.le, he⟩

private theorem phi_mem_range {y : OpenCone B} (hy : y ∈ range f) :
    (phiData : RadialData B).map y ∈ range f := by
  by_cases h5 : 5 ≤ radius y
  · rwa [phi_of_ge h5]
  · obtain ⟨x', -, he⟩ := hN.outer _ (radius_phi_lt (not_le.1 h5)).le
    exact ⟨x', he⟩

private theorem phiInv_mem_range {y : OpenCone B} (hy : y ∈ range f) :
    (phiData : RadialData B).symm.map y ∈ range f := by
  by_cases h5 : 5 ≤ radius y
  · rwa [phiInv_of_ge h5]
  · obtain ⟨x', -, he⟩ := hN.outer _ (radius_phiInv_lt (not_le.1 h5)).le
    exact ⟨x', he⟩

/-- `φ (f w) = f u` with `u` of radius `< 1/2`, for `w` of radius `≤ 1`. -/
private theorem phi_apply_eq {w : OpenCone D} (hw : radius w ≤ 1) :
    ∃ u, radius u < 2⁻¹ ∧ f u = (phiData : RadialData B).map (f w) := by
  have h2 := hN.mid w hw
  refine hN.inner _ ?_
  rw [phi_of_le (h2.le.trans (by norm_num)), radius_scale]
  calc 2⁻¹ * radius (f w) ≤ 2⁻¹ * 2 := mul_le_mul_of_nonneg_left h2.le (by norm_num)
    _ = 1 := by norm_num

variable [Nonempty D]

/-- The inverse of `f` on its image. -/
private def finv : OpenCone B → OpenCone D :=
  (hN.isOpenEmbedding.toOpenPartialHomeomorph f).symm

private theorem finv_apply (x : OpenCone D) : hN.finv (f x) = x :=
  hN.isOpenEmbedding.toOpenPartialHomeomorph_left_inv f

private theorem apply_finv {y : OpenCone B} (hy : y ∈ range f) : f (hN.finv y) = y :=
  hN.isOpenEmbedding.toOpenPartialHomeomorph_right_inv f hy

private theorem continuousOn_finv : ContinuousOn hN.finv (range f) := by
  have := (hN.isOpenEmbedding.toOpenPartialHomeomorph f).continuousOn_symm
  rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at this

/-- The map `ψ = f⁻¹ φ⁻¹ f Λ f⁻¹ φ`, a homeomorphism of `Q` onto `D × [1, 2]`. -/
private def psi (y : OpenCone B) : OpenCone D :=
  hN.finv ((phiData : RadialData B).symm.map
    (f ((lamData : RadialData D).map (hN.finv ((phiData : RadialData B).map y)))))

/-- The map `χ = φ⁻¹ f Λ⁻¹ f⁻¹ φ f`, the inverse of `ψ`. -/
private def chi (x : OpenCone D) : OpenCone B :=
  (phiData : RadialData B).symm.map
    (f ((lamData : RadialData D).symm.map (hN.finv ((phiData : RadialData B).map (f x)))))

private theorem psi_apply {w : OpenCone D} (hw : radius w ≤ 1) : hN.psi (f w) = w := by
  obtain ⟨u, hu, he⟩ := hN.phi_apply_eq hw
  rw [psi, ← he, finv_apply, lam_of_le hu.le, he, RadialData.symm_map_map, finv_apply]

private theorem chi_apply {w : OpenCone D} (hw : radius w ≤ 1) : hN.chi w = f w := by
  obtain ⟨u, hu, he⟩ := hN.phi_apply_eq hw
  rw [chi, ← he, finv_apply, lamInv_of_le hu.le, he, RadialData.symm_map_map]

private theorem psi_scale {w : OpenCone D} (hw : radius w = 1) :
    hN.psi (scale 2 (f w)) = scale 2 w := by
  have h2 := hN.mid w hw.le
  have h4 : radius (scale 2 (f w)) ≤ 4 := by
    rw [radius_scale]
    calc 2 * radius (f w) ≤ 2 * 2 := mul_le_mul_of_nonneg_left h2.le (by norm_num)
      _ = 4 := by norm_num
  have hr : 2 ≤ radius (scale 2 w) := by rw [radius_scale, hw, mul_one]
  rw [psi, phi_of_le h4, scale_inv_scale two_ne_zero, finv_apply, lam_of_eq_one hw,
    phiInv_of_ge (hN.lt_radius_of_le hr).le, finv_apply]

private theorem chi_scale {w : OpenCone D} (hw : radius w = 1) :
    hN.chi (scale 2 w) = scale 2 (f w) := by
  have hr : 2 ≤ radius (scale 2 w) := by rw [radius_scale, hw, mul_one]
  rw [chi, phi_of_ge (hN.lt_radius_of_le hr).le, finv_apply, ← lam_of_eq_one hw,
    RadialData.symm_map_map, phiInv_of_le (hN.mid w hw.le).le]

private theorem psi_chi (x : OpenCone D) : hN.psi (hN.chi x) = x := by
  have hm := hN.phi_mem_range (mem_range_self (f := f) x)
  rw [psi, chi, RadialData.map_symm_map, finv_apply, RadialData.map_symm_map,
    hN.apply_finv hm, RadialData.symm_map_map, finv_apply]

private theorem chi_psi {y : OpenCone B} (hy : (phiData : RadialData B).map y ∈ range f) :
    hN.chi (hN.psi y) = y := by
  have hm := hN.phiInv_mem_range (mem_range_self (f := f)
    ((lamData : RadialData D).map (hN.finv ((phiData : RadialData B).map y))))
  rw [chi, psi, hN.apply_finv hm, RadialData.map_symm_map, finv_apply,
    RadialData.symm_map_map, hN.apply_finv hy, RadialData.symm_map_map]


/-! #### Continuity and labels -/

private theorem continuous_chi : Continuous hN.chi := by
  have h1 : Continuous fun x => hN.finv ((phiData : RadialData B).map (f x)) :=
    hN.continuousOn_finv.comp_continuous
      (RadialData.continuous_map _ |>.comp hN.isOpenEmbedding.continuous)
      fun x => hN.phi_mem_range (mem_range_self x)
  exact (RadialData.continuous_map _).comp (hN.isOpenEmbedding.continuous.comp
    ((RadialData.continuous_map _).comp h1))

private theorem continuousOn_psi :
    ContinuousOn hN.psi {y | (phiData : RadialData B).map y ∈ range f} := by
  have h1 : ContinuousOn (fun y => hN.finv ((phiData : RadialData B).map y))
      {y | (phiData : RadialData B).map y ∈ range f} :=
    hN.continuousOn_finv.comp (RadialData.continuous_map _).continuousOn fun _ hy => hy
  have h2 := ((RadialData.continuous_map (phiData : RadialData B).symm).comp
    (hN.isOpenEmbedding.continuous.comp
    (RadialData.continuous_map (lamData : RadialData D)))).comp_continuousOn h1
  exact hN.continuousOn_finv.comp h2 fun _ _ => hN.phiInv_mem_range (mem_range_self _)

private theorem label_finv {α : Type*} {tB : B → α} {tD : D → α}
    (hlab : ∀ x, label tB (f x) = label tD x) {y : OpenCone B} (hy : y ∈ range f) :
    label tD (hN.finv y) = label tB y := by
  obtain ⟨x, rfl⟩ := hy
  rw [finv_apply, hlab]

private theorem label_chi {α : Type*} {tB : B → α} {tD : D → α}
    (hlab : ∀ x, label tB (f x) = label tD x) (x : OpenCone D) :
    label tB (hN.chi x) = label tD x := by
  rw [chi, RadialData.label_map, hlab, RadialData.label_map,
    hN.label_finv hlab (hN.phi_mem_range (mem_range_self x)), RadialData.label_map, hlab]

/-! #### The pieces `K = f(D × [*, 1])` and `Q = 2K − f(D × [*, 1))` -/

omit hN in
/-- The set `K = f(D × [*, 1])`. -/
private def setK (f : OpenCone D → OpenCone B) : Set (OpenCone B) :=
  f '' {x | radius x ≤ 1}

omit hN in
/-- The set `Q = 2K − f(D × [*, 1))`. -/
private def setQ (f : OpenCone D → OpenCone B) : Set (OpenCone B) :=
  {y | scale 2⁻¹ y ∈ setK f ∧ y ∉ f '' {x | radius x < 1}}

omit [Nonempty D] in
private theorem isClosed_setK : IsClosed (setK f) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have h2 : setK f ⊆ {z | radius z ≤ 2} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hN.mid x hx).le
  have hy2 := closure_minimal h2 (isClosed_le continuous_radius continuous_const) hy
  obtain ⟨x, -, rfl⟩ := hN.outer y (le_trans hy2 (by norm_num))
  refine ⟨x, ?_, rfl⟩
  have hcl : IsClosed {x : OpenCone D | radius x ≤ 1} :=
    isClosed_le continuous_radius continuous_const
  rw [← hcl.closure_eq, hN.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  exact hy

omit [Nonempty D] in
private theorem isClosed_setQ : IsClosed (setQ f) :=
  (hN.isClosed_setK.preimage (continuous_scale _)).inter
    (hN.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_radius continuous_const)).isClosed_compl

omit [Nonempty D] in
private theorem radius_of_mem_setQ {y : OpenCone B} (hy : y ∈ setQ f) :
    1 < radius y ∧ radius y < 4 := by
  obtain ⟨⟨w, hw, he⟩, hy'⟩ := hy
  refine ⟨not_le.1 fun h1 => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hN.inner y h1
    exact hy' ⟨u, hu.trans (by norm_num), rfl⟩
  · have h2 := hN.mid w hw
    rw [he, radius_scale, inv_mul_lt_iff₀ two_pos] at h2
    calc radius y < 2 * 2 := h2
      _ = 4 := by norm_num

omit [Nonempty D] in
private theorem phi_of_mem_setQ {y : OpenCone B} (hy : y ∈ setQ f) :
    (phiData : RadialData B).map y = scale 2⁻¹ y :=
  phi_of_le (hN.radius_of_mem_setQ hy).2.le

omit [Nonempty D] in
private theorem phi_mem_range_of_mem_setQ {y : OpenCone B} (hy : y ∈ setQ f) :
    (phiData : RadialData B).map y ∈ range f := by
  rw [hN.phi_of_mem_setQ hy]
  obtain ⟨w, -, he⟩ := hy.1
  exact ⟨w, he⟩

private theorem chi_mem_setQ {x : OpenCone D} (hx : 1 ≤ radius x) (hx' : radius x ≤ 2) :
    hN.chi x ∈ setQ f := by
  obtain ⟨u, hu, he⟩ := hN.phi_mem hx' rfl
  have hl := radius_lamInv_le (D := D) hu
  refine ⟨⟨(lamData : RadialData D).symm.map u, hl, ?_⟩, ?_⟩
  · rw [chi, ← he, finv_apply, phiInv_of_le (hN.mid _ hl).le, scale_inv_scale two_ne_zero]
  · rintro ⟨w, hw, hwe⟩
    have h1 := hN.psi_chi x
    rw [← hwe, hN.psi_apply hw.le] at h1
    rw [← h1] at hx
    exact not_le.2 hw hx

private theorem radius_psi_of_mem_setQ {y : OpenCone B} (hy : y ∈ setQ f) :
    1 ≤ radius (hN.psi y) ∧ radius (hN.psi y) ≤ 2 := by
  have hm := hN.phi_mem_range_of_mem_setQ hy
  obtain ⟨w, hw, he⟩ := hy.1
  have hle : radius (hN.psi y) ≤ 2 := by
    obtain ⟨v, hv, hve⟩ := hN.phiInv_mem (radius_lam_le (D := D) hw)
      (rfl : f ((lamData : RadialData D).map w) = _)
    rw [psi, hN.phi_of_mem_setQ hy, ← he, finv_apply, ← hve, finv_apply]
    exact hv
  refine ⟨not_lt.1 fun h1 => hy.2 ⟨hN.psi y, h1, ?_⟩, hle⟩
  rw [← hN.chi_apply h1.le, hN.chi_psi hm]


/-! #### The decompositions `C°D = D × [*, 1] ∪ ⋃ₙ D × [2ⁿ, 2ⁿ⁺¹]` and
`C°B = K ∪ ⋃ₙ 2ⁿ Q` -/

omit hN in
/-- The pieces `D × [*, 1]` and `D × [2ⁿ, 2ⁿ⁺¹]` of `C°D`. -/
private def pieceD : Option ℕ → Set (OpenCone D)
  | none => {x | radius x ≤ 1}
  | some n => {x | 2 ^ n ≤ radius x ∧ radius x ≤ 2 ^ (n + 1)}

omit hN in
/-- The pieces `K` and `2ⁿ Q` of `C°B`. -/
private def pieceB (f : OpenCone D → OpenCone B) : Option ℕ → Set (OpenCone B)
  | none => setK f
  | some n => {y | scale (2 ^ n)⁻¹ y ∈ setQ f}

/-- The map on the pieces of `C°D`: `f` on `D × [*, 1]`, `2ⁿ χ 2⁻ⁿ` on `D × [2ⁿ, 2ⁿ⁺¹]`. -/
private def mapD : Option ℕ → OpenCone D → OpenCone B
  | none => f
  | some n => fun x => scale (2 ^ n) (hN.chi (scale (2 ^ n)⁻¹ x))

/-- The map on the pieces of `C°B`: `f⁻¹` on `K`, `2ⁿ ψ 2⁻ⁿ` on `2ⁿ Q`. -/
private def mapB : Option ℕ → OpenCone B → OpenCone D
  | none => hN.finv
  | some n => fun y => scale (2 ^ n) (hN.psi (scale (2 ^ n)⁻¹ y))

omit hN in
private theorem two_pow_ne_zero (n : ℕ) : (2 : ℝ≥0) ^ n ≠ 0 :=
  pow_ne_zero _ two_ne_zero

omit hN in
private theorem two_pow_pos (n : ℕ) : (0 : ℝ≥0) < 2 ^ n :=
  pow_pos two_pos _

omit hN in
private theorem scale_two_pow_inv_scale_succ {X : Type*} (n : ℕ) (z : OpenCone X) :
    scale (2 ^ n)⁻¹ (scale (2 ^ (n + 1)) z) = scale 2 z := by
  rw [scale_scale, pow_succ, ← mul_assoc, inv_mul_cancel₀ (two_pow_ne_zero n), one_mul]

omit hN in
private theorem scale_two_pow_scale_two {X : Type*} (n : ℕ) (z : OpenCone X) :
    scale (2 ^ n) (scale 2 z) = scale (2 ^ (n + 1)) z := by
  rw [scale_scale, pow_succ]

omit hN in
private theorem scale_succ_inv {X : Type*} (n : ℕ) (z : OpenCone X) :
    scale 2⁻¹ (scale (2 ^ n)⁻¹ z) = scale (2 ^ (n + 1))⁻¹ z := by
  rw [scale_scale, pow_succ, mul_inv, mul_comm]

omit hN [TopologicalSpace D] [Nonempty D] in
private theorem mem_pieceD_some {n : ℕ} {x : OpenCone D} :
    x ∈ pieceD (some n) ↔ 1 ≤ radius (scale (2 ^ n)⁻¹ x) ∧ radius (scale (2 ^ n)⁻¹ x) ≤ 2 := by
  rw [radius_scale, le_inv_mul_iff₀ (two_pow_pos n), inv_mul_le_iff₀ (two_pow_pos n), mul_one,
    ← pow_succ]
  rfl

omit [Nonempty D] in
private theorem radius_of_mem_pieceB {n : ℕ} {y : OpenCone B} (hy : y ∈ pieceB f (some n)) :
    2 ^ n < radius y ∧ radius y < 2 ^ (n + 2) := by
  have h := hN.radius_of_mem_setQ hy
  rw [radius_scale, lt_inv_mul_iff₀ (two_pow_pos n), mul_one, inv_mul_lt_iff₀ (two_pow_pos n)]
    at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [pow_add]
  norm_num [mul_comm]

omit hN in
private theorem locallyFinite_of_le {X : Type*} [TopologicalSpace X]
    {S : Option ℕ → Set (OpenCone X)} (hS : ∀ n, ∀ y ∈ S (some n), 2 ^ n ≤ radius y) :
    LocallyFinite S := by
  intro y
  refine ⟨{z | radius z < radius y + 1},
    (isOpen_lt continuous_radius continuous_const).mem_nhds (by simp), ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (radius y + 1) (one_lt_two : (1 : ℝ≥0) < 2)
  refine (((Set.finite_Iio N).image some).insert none).subset ?_
  rintro (_ | n) ⟨z, hz, hz'⟩
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ ⟨n, ?_, rfl⟩
    exact (pow_lt_pow_iff_right₀ one_lt_two).1 (((hS n z hz).trans_lt hz').trans hN)

omit hN [Nonempty D] in
private theorem locallyFinite_pieceD : LocallyFinite (pieceD (D := D)) :=
  locallyFinite_of_le fun _ _ hy => hy.1

omit [Nonempty D] in
private theorem locallyFinite_pieceB : LocallyFinite (pieceB f) :=
  locallyFinite_of_le fun _ _ hy => (hN.radius_of_mem_pieceB hy).1.le

omit hN [Nonempty D] in
private theorem isClosed_pieceD (i : Option ℕ) : IsClosed (pieceD (D := D) i) := by
  cases i with
  | none => exact isClosed_le continuous_radius continuous_const
  | some n =>
    exact (isClosed_le continuous_const continuous_radius).inter
      (isClosed_le continuous_radius continuous_const)

omit [Nonempty D] in
private theorem isClosed_pieceB (i : Option ℕ) : IsClosed (pieceB f i) := by
  cases i with
  | none => exact hN.isClosed_setK
  | some n => exact hN.isClosed_setQ.preimage (continuous_scale _)

omit hN [TopologicalSpace D] [Nonempty D] in
private theorem exists_mem_pieceD (x : OpenCone D) : ∃ i, x ∈ pieceD i := by
  by_cases h1 : radius x ≤ 1
  · exact ⟨none, h1⟩
  have h : ∃ n : ℕ, radius x ≤ 2 ^ (n + 1) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (radius x) (one_lt_two : (1 : ℝ≥0) < 2)
    exact ⟨N, hN.le.trans (pow_le_pow_right₀ one_le_two N.le_succ)⟩
  refine ⟨some (Nat.find h), ?_, Nat.find_spec h⟩
  rcases hn : Nat.find h with _ | k
  · simpa using (not_le.1 h1).le
  · exact (not_le.1 (Nat.find_min h (by omega : k < Nat.find h))).le

omit [Nonempty D] in
private theorem exists_mem_pieceB (y : OpenCone B) : ∃ i, y ∈ pieceB f i := by
  classical
  by_cases hK : y ∈ setK f
  · exact ⟨none, hK⟩
  have h : ∃ n : ℕ, scale (2 ^ (n + 1))⁻¹ y ∈ setK f := by
    obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt (radius y) (one_lt_two : (1 : ℝ≥0) < 2)
    have hr : radius (scale (2 ^ (N + 1))⁻¹ y) ≤ 1 := by
      rw [radius_scale, inv_mul_le_iff₀ (two_pow_pos _), mul_one]
      exact hN'.le.trans (pow_le_pow_right₀ one_le_two N.le_succ)
    obtain ⟨u, hu, he⟩ := hN.inner _ hr
    exact ⟨N, u, hu.le.trans (by norm_num), he⟩
  refine ⟨some (Nat.find h), ?_, ?_⟩
  · change scale 2⁻¹ _ ∈ setK f
    rw [scale_succ_inv]
    exact Nat.find_spec h
  · rintro ⟨w, hw, he⟩
    have hwK : scale (2 ^ Nat.find h)⁻¹ y ∈ setK f := ⟨w, hw.le, he⟩
    rcases hn : Nat.find h with _ | k
    · rw [hn, pow_zero, inv_one, scale_one] at hwK
      exact hK hwK
    · rw [hn] at hwK
      exact Nat.find_min h (by omega : k < Nat.find h) hwK

private theorem mapD_compat (i j : Option ℕ) (x : OpenCone D) (hi : x ∈ pieceD i)
    (hj : x ∈ pieceD j) : hN.mapD i x = hN.mapD j x := by
  have key : ∀ n, x ∈ pieceD none → x ∈ pieceD (some n) → hN.mapD none x = hN.mapD (some n) x := by
    intro n h0 hn
    have : n = 0 := by
      by_contra hne
      have := (pow_le_pow_right₀ one_le_two (Nat.one_le_iff_ne_zero.2 hne)).trans
        (hn.1.trans h0)
      norm_num at this
    subst this
    simp only [mapD, pow_zero, inv_one, scale_one]
    exact (hN.chi_apply h0).symm
  have key' : ∀ n m, n < m → x ∈ pieceD (some n) → x ∈ pieceD (some m) →
      hN.mapD (some n) x = hN.mapD (some m) x := by
    intro n m hnm hn hm
    have hm' : m = n + 1 := by
      have := (pow_le_pow_iff_right₀ one_lt_two).1 (hm.1.trans hn.2)
      omega
    subst hm'
    set w := scale (2 ^ (n + 1))⁻¹ x
    have hx : x = scale (2 ^ (n + 1)) w := (scale_scale_inv (two_pow_ne_zero _) x).symm
    have hw : radius w = 1 := by
      rw [radius_scale, le_antisymm hn.2 hm.1, inv_mul_cancel₀ (two_pow_ne_zero _)]
    simp only [mapD]
    rw [hx, scale_two_pow_inv_scale_succ, hN.chi_scale hw, scale_two_pow_scale_two,
      scale_inv_scale (two_pow_ne_zero _), hN.chi_apply hw.le]
  rcases i with _ | n <;> rcases j with _ | m
  · rfl
  · exact key m hi hj
  · exact (key n hj hi).symm
  · rcases lt_trichotomy n m with h | rfl | h
    · exact key' n m h hi hj
    · rfl
    · exact (key' m n h hj hi).symm

private theorem mapB_compat (i j : Option ℕ) (y : OpenCone B) (hi : y ∈ pieceB f i)
    (hj : y ∈ pieceB f j) : hN.mapB i y = hN.mapB j y := by
  have key : ∀ n, y ∈ pieceB f none → y ∈ pieceB f (some n) →
      hN.mapB none y = hN.mapB (some n) y := by
    intro n h0 hn
    obtain ⟨w, hw, rfl⟩ := h0
    have : n = 0 := by
      by_contra hne
      have h1 := (hN.radius_of_mem_pieceB hn).1
      have h2 := (pow_le_pow_right₀ one_le_two (Nat.one_le_iff_ne_zero.2 hne)).trans_lt
        (h1.trans (hN.mid w hw))
      norm_num at h2
    subst this
    simp only [mapB, pow_zero, inv_one, scale_one]
    rw [finv_apply, hN.psi_apply hw]
  have key' : ∀ n m, n < m → y ∈ pieceB f (some n) → y ∈ pieceB f (some m) →
      hN.mapB (some n) y = hN.mapB (some m) y := by
    intro n m hnm hn hm
    have hm' : m = n + 1 := by
      have := (pow_lt_pow_iff_right₀ one_lt_two).1
        ((hN.radius_of_mem_pieceB hm).1.trans (hN.radius_of_mem_pieceB hn).2)
      omega
    subst hm'
    set z := scale (2 ^ (n + 1))⁻¹ y
    have hy : y = scale (2 ^ (n + 1)) z := (scale_scale_inv (two_pow_ne_zero _) y).symm
    have hzQ : z ∈ setQ f := hm
    have hnz : scale (2 ^ n)⁻¹ y = scale 2 z := by rw [hy, scale_two_pow_inv_scale_succ]
    have hzK : z ∈ setK f := by
      have := hn.1
      rwa [hnz, scale_inv_scale two_ne_zero] at this
    obtain ⟨w, hw, hwz⟩ := hzK
    have hw1 : radius w = 1 :=
      le_antisymm hw (not_lt.1 fun h => hzQ.2 ⟨w, h, hwz⟩)
    show scale (2 ^ n) (hN.psi (scale (2 ^ n)⁻¹ y)) = scale (2 ^ (n + 1)) (hN.psi z)
    rw [hnz, ← hwz, hN.psi_scale hw1, hN.psi_apply hw, scale_two_pow_scale_two]
  rcases i with _ | n <;> rcases j with _ | m
  · rfl
  · exact key m hi hj
  · exact (key n hj hi).symm
  · rcases lt_trichotomy n m with h | rfl | h
    · exact key' n m h hi hj
    · rfl
    · exact (key' m n h hj hi).symm

private theorem mapD_mem (i : Option ℕ) {x : OpenCone D} (hx : x ∈ pieceD i) :
    hN.mapD i x ∈ pieceB f i ∧ hN.mapB i (hN.mapD i x) = x := by
  cases i with
  | none => exact ⟨⟨x, hx, rfl⟩, hN.finv_apply x⟩
  | some n =>
    rw [mem_pieceD_some] at hx
    refine ⟨?_, ?_⟩
    · change scale (2 ^ n)⁻¹ (scale (2 ^ n) _) ∈ setQ f
      rw [scale_inv_scale (two_pow_ne_zero n)]
      exact hN.chi_mem_setQ hx.1 hx.2
    · simp only [mapD, mapB]
      rw [scale_inv_scale (two_pow_ne_zero n), hN.psi_chi, scale_scale_inv (two_pow_ne_zero n)]

private theorem mapB_mem (i : Option ℕ) {y : OpenCone B} (hy : y ∈ pieceB f i) :
    hN.mapB i y ∈ pieceD i ∧ hN.mapD i (hN.mapB i y) = y := by
  cases i with
  | none =>
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨?_, ?_⟩ <;> simp only [mapB, mapD, finv_apply]
    exact hx
  | some n =>
    have hQ : scale (2 ^ n)⁻¹ y ∈ setQ f := hy
    refine ⟨?_, ?_⟩
    · rw [mem_pieceD_some]
      simp only [mapB]
      rw [scale_inv_scale (two_pow_ne_zero n)]
      exact hN.radius_psi_of_mem_setQ hQ
    · simp only [mapD, mapB]
      rw [scale_inv_scale (two_pow_ne_zero n), hN.chi_psi (hN.phi_mem_range_of_mem_setQ hQ),
        scale_scale_inv (two_pow_ne_zero n)]

private theorem continuousOn_mapD (i : Option ℕ) : ContinuousOn (hN.mapD i) (pieceD i) := by
  cases i with
  | none => exact hN.isOpenEmbedding.continuous.continuousOn
  | some n => exact ((continuous_scale _).comp (hN.continuous_chi.comp
      (continuous_scale _))).continuousOn

private theorem continuousOn_mapB (i : Option ℕ) : ContinuousOn (hN.mapB i) (pieceB f i) := by
  cases i with
  | none => exact hN.continuousOn_finv.mono fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩
  | some n =>
    exact (continuous_scale _).comp_continuousOn (hN.continuousOn_psi.comp
      (continuous_scale _).continuousOn fun _ hy => hN.phi_mem_range_of_mem_setQ hy)

private theorem label_mapD {α : Type*} {tB : B → α} {tD : D → α}
    (hlab : ∀ x, label tB (f x) = label tD x) (i : Option ℕ) (x : OpenCone D) :
    label tB (hN.mapD i x) = label tD x := by
  cases i with
  | none => exact hlab x
  | some n =>
    simp only [mapD]
    rw [label_scale _ (two_pow_ne_zero n), hN.label_chi hlab,
      label_scale _ (inv_ne_zero (two_pow_ne_zero n))]

/-- **The swindle of Theorem II.8.2** for an open embedding `f : C°D → C°B` in normal position
preserving the labels along rays: there is a homeomorphism `C°D ≅ C°B` preserving the labels and
equal to `f` on `D × [*, 1]`. -/
theorem exists_homeomorph {α : Type*} {tB : B → α} {tD : D → α}
    (hlab : ∀ x, label tB (f x) = label tD x) :
    ∃ g : OpenCone D ≃ₜ OpenCone B, (∀ x, label tB (g x) = label tD x) ∧
      ∀ x, radius x ≤ 1 → g x = f x := by
  obtain ⟨g, hgc, hg⟩ := LocallyFinite.exists_continuous_glue locallyFinite_pieceD
    isClosed_pieceD exists_mem_pieceD hN.mapD hN.continuousOn_mapD hN.mapD_compat
  obtain ⟨h, hhc, hh⟩ := LocallyFinite.exists_continuous_glue hN.locallyFinite_pieceB
    hN.isClosed_pieceB hN.exists_mem_pieceB hN.mapB hN.continuousOn_mapB hN.mapB_compat
  have hl : LeftInverse h g := by
    intro x
    obtain ⟨i, hi⟩ := exists_mem_pieceD x
    rw [hg i x hi, hh i _ (hN.mapD_mem i hi).1, (hN.mapD_mem i hi).2]
  have hr : RightInverse h g := by
    intro y
    obtain ⟨i, hi⟩ := hN.exists_mem_pieceB y
    rw [hh i y hi, hg i _ (hN.mapB_mem i hi).1, (hN.mapB_mem i hi).2]
  refine ⟨⟨⟨g, h, hl, hr⟩, hgc, hhc⟩, fun x => ?_, fun x hx => hg none x hx⟩
  obtain ⟨i, hi⟩ := exists_mem_pieceD x
  change label tB (g x) = _
  rw [hg i x hi, hN.label_mapD hlab]

end IsNormalEmbedding

/-! ### Theorem II.8.2 for open cones -/

private theorem plFun_lt_two {a a' s : ℝ} (ha : 0 < a) (haa : a < a') (hs : s < a' / 8) :
    plFun a 1 a' 5 s < 2 := by
  rcases le_total s a with h | h
  · rw [plFun_of_le haa h, one_div, inv_mul_lt_iff₀ ha]
    linarith
  · rw [plFun_of_mem ha haa h (by linarith), div_mul_eq_mul_div]
    have : (5 - 1) * (s - a) / (a' - a) < 1 := by
      rw [div_lt_one (sub_pos.2 haa)]
      linarith
    linarith

/-- **Theorem II.8.2 for open cones.** Let `B` and `D` be paracompact Hausdorff spaces with
labellings `tB`, `tD` in a type `α`, and let `f : C°D → C°B` be an open embedding preserving the
labels along rays (`label tB (f x) = label tD x`; in particular `f` maps the vertex to the
vertex). Then there is a homeomorphism `g : C°D ≅ C°B` preserving the labels and coinciding
with `f` on an open neighborhood of the vertex. -/
theorem exists_homeomorph_eqOn_of_isOpenEmbedding [ParacompactSpace B] [T2Space B]
    [ParacompactSpace D] [T2Space D] [Nonempty D] {α : Type*} {tB : B → α} {tD : D → α}
    {f : OpenCone D → OpenCone B} (hf : IsOpenEmbedding f)
    (hlab : ∀ x, label tB (f x) = label tD x) :
    ∃ g : OpenCone D ≃ₜ OpenCone B, (∀ x, label tB (g x) = label tD x) ∧
      ∃ V : Set (OpenCone D), IsOpen V ∧ (∀ d, mk d 0 ∈ V) ∧ EqOn g f V := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨b₀, -, -⟩ := exists_eq_mk (f (mk d₀ 0))
  have hv : ∀ d b, f (mk d 0) = mk b 0 := fun d b => eq_mk_zero_of_radius_eq_zero
    ((label_eq_none_iff tB _).1 (by rw [hlab]; simp)) b
  have hvB : ∀ (V : Set (OpenCone D)), (∀ d, mk d 0 ∈ V) → ∀ b, mk b 0 ∈ f '' V :=
    fun V hV b => ⟨mk d₀ 0, hV d₀, hv d₀ b⟩
  have hopen : ∀ {V : Set (OpenCone D)}, IsOpen V → IsOpen (f '' V) := hf.isOpenMap _
  -- the levels `α₅`, `α₂ = α₅ / 8`, `β₂ ≤ 1`, `β₁ = β₂ / 2`, `α₁ ≤ α₅ / 2`
  have h2open : IsOpen {x : OpenCone D | radius x < 2} :=
    isOpen_lt continuous_radius continuous_const
  obtain ⟨α₅, hα₅, h₅⟩ := exists_atMost_subset (hopen h2open) (hvB _ fun d => by simp)
  have hα₂ : ∀ b, 0 < α₅ b / 8 := fun b => by linarith [hα₅ b]
  obtain ⟨β, hβ, h₂⟩ := exists_atMost_subset
    ((isOpen_below (α₅.continuous.div_const 8) hα₂).preimage hf.continuous)
    (fun d => by
      show f (mk d 0) ∈ below fun b => α₅ b / 8
      rw [hv d b₀, mk_mem_below hα₂]
      exact hα₂ b₀)
  set β₂ : C(D, ℝ) := ⟨fun d => min (β d) 1, β.continuous.min continuous_const⟩
  have hβ₂ : ∀ d, 0 < β₂ d := fun d => lt_min (hβ d) one_pos
  have hβ₁ : ∀ d, 0 < β₂ d / 2 := fun d => half_pos (hβ₂ d)
  have hβ₂2 : ∀ d, β₂ d < 2 := fun d => (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨α₁, hα₁, h₁⟩ := exists_atMost_subset
    (hopen (isOpen_below (β₂.continuous.div_const 2) hβ₁))
    (hvB _ fun d => (mk_mem_below hβ₁).2 (by simpa using hβ₁ d))
  set α₁' : C(B, ℝ) := ⟨fun b => min (α₁ b) (α₅ b / 2),
    α₁.continuous.min (α₅.continuous.div_const 2)⟩
  have hα₁' : ∀ b, 0 < α₁' b := fun b => lt_min (hα₁ b) (by linarith [hα₅ b])
  have hα₁₅ : ∀ b, α₁' b < α₅ b := fun b => (min_le_right _ _).trans_lt (by linarith [hα₅ b])
  -- the reparametrizations
  set RB := plData α₁' (.const B 1) α₅ (.const B 5) hα₁' hα₁₅ (fun _ => by norm_num)
    (fun _ => by norm_num)
  set RD := plData β₂ (.const D 1) (.const D 2) (.const D 2) hβ₂ hβ₂2 (fun _ => by norm_num)
    (fun _ => by norm_num)
  set f' : OpenCone D → OpenCone B := fun x => RB.map (f (RD.symm.map x))
  have hf' : IsOpenEmbedding f' :=
    (RB.toHomeomorph.isOpenEmbedding.comp hf).comp RD.symm.toHomeomorph.isOpenEmbedding
  have hlab' : ∀ x, label tB (f' x) = label tD x := fun x => by
    simp only [f', RadialData.label_map, hlab]
  have hRBs : ∀ b (t : ℝ), RB.symm.fwd b t = plFun 1 (α₁' b) 5 (α₅ b) t := fun _ _ => rfl
  have hRD : ∀ d (t : ℝ), RD.fwd d t = plFun (β₂ d) 1 2 2 t := fun _ _ => rfl
  have hRDs : ∀ d (t : ℝ), RD.symm.fwd d t = plFun 1 (β₂ d) 2 2 t := fun _ _ => rfl
  have hN : IsNormalEmbedding f' := by
    refine ⟨hf', fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨b, s, rfl⟩ := exists_eq_mk y
      have hs : (s : ℝ) ≤ 1 := by exact_mod_cast hy
      have hy₀ : RB.symm.map (mk b s) ∈ atMost α₁ := by
        rw [RB.symm.map_mk, mk_mem_atMost fun b => (hα₁ b).le,
          Real.coe_toNNReal _ (RB.symm.fwd_nonneg b s s.2), hRBs,
          plFun_of_le (by norm_num) hs]
        calc α₁' b / 1 * s ≤ α₁' b / 1 * 1 :=
              mul_le_mul_of_nonneg_left hs (by simpa using (hα₁' b).le)
          _ ≤ α₁ b := by simp [α₁']
      obtain ⟨x₀, hx₀, he⟩ := h₁ hy₀
      obtain ⟨d, t, rfl⟩ := exists_eq_mk x₀
      have ht : (t : ℝ) < β₂ d / 2 := (mk_mem_below hβ₁).1 hx₀
      refine ⟨RD.map (mk d t), ?_, ?_⟩
      · rw [← NNReal.coe_lt_coe, RD.coe_radius_map_mk, hRD,
          plFun_of_le (hβ₂2 d) (by linarith [hβ₂ d])]
        rw [one_div, inv_mul_lt_iff₀ (hβ₂ d)]
        push_cast
        linarith
      · simp only [f', RadialData.symm_map_map, he, RadialData.map_symm_map]
    · obtain ⟨d, t, rfl⟩ := exists_eq_mk x
      have ht : (t : ℝ) ≤ 1 := by exact_mod_cast hx
      have hx₀ : RD.symm.map (mk d t) ∈ {x | radius x ≤ β₂ d} ∧
          RD.symm.map (mk d t) = mk d (RD.symm.fwd d t).toNNReal := by
        refine ⟨?_, RD.symm.map_mk d t⟩
        change (radius _ : ℝ) ≤ _
        rw [RD.symm.coe_radius_map_mk, hRDs, plFun_of_le (by norm_num) ht]
        calc β₂ d / 1 * t ≤ β₂ d / 1 * 1 :=
              mul_le_mul_of_nonneg_left ht (by simpa using (hβ₂ d).le)
          _ = β₂ d := by ring
      have hmem : f (RD.symm.map (mk d t)) ∈ below (fun b => α₅ b / 8) := by
        refine h₂ ?_
        rw [hx₀.2, mk_mem_atMost fun d => (hβ d).le]
        have : (radius (RD.symm.map (mk d t)) : ℝ) ≤ β₂ d := hx₀.1
        rw [hx₀.2, radius_mk] at this
        exact this.trans (min_le_left _ _)
      obtain ⟨b, s, hbs⟩ := exists_eq_mk (f (RD.symm.map (mk d t)))
      rw [hbs, mk_mem_below hα₂] at hmem
      change radius (RB.map (f (RD.symm.map (mk d t)))) < 2
      rw [hbs, ← NNReal.coe_lt_coe, RB.coe_radius_map_mk]
      exact plFun_lt_two (hα₁' b) (hα₁₅ b) hmem
    · obtain ⟨b, s, rfl⟩ := exists_eq_mk y
      have hs : (s : ℝ) ≤ 5 := by exact_mod_cast hy
      have hy₀ : RB.symm.map (mk b s) ∈ atMost α₅ := by
        rw [RB.symm.map_mk, mk_mem_atMost fun b => (hα₅ b).le,
          Real.coe_toNNReal _ (RB.symm.fwd_nonneg b s s.2), hRBs]
        have h5 : plFun 1 (α₁' b) 5 (α₅ b) 5 = α₅ b := by
          rw [plFun_of_ge (by norm_num) (by norm_num) le_rfl]
          ring
        exact (plFun_mono (a := 1) (a' := 5) (by norm_num) (by norm_num) (hα₁' b) (hα₁₅ b)
          hs).trans_eq h5
      obtain ⟨x₀, hx₀, he⟩ := h₅ hy₀
      refine ⟨RD.map x₀, ?_, ?_⟩
      · obtain ⟨d, t, rfl⟩ := exists_eq_mk x₀
        rw [← NNReal.coe_lt_coe, RD.coe_radius_map_mk]
        have h2 : RD.fwd d 2 = 2 := by
          rw [hRD, plFun_of_ge (hβ₂ d) (hβ₂2 d) le_rfl]
          ring
        have := (RD.fwd_lt_fwd_iff d t.2 (by norm_num : (0 : ℝ) ≤ 2)).2
          (by exact_mod_cast hx₀)
        rw [h2] at this
        exact_mod_cast this
      · simp only [f', RadialData.symm_map_map, he, RadialData.map_symm_map]
  obtain ⟨g', hg'l, hg'f⟩ := hN.exists_homeomorph hlab'
  refine ⟨RD.toHomeomorph.trans (g'.trans RB.symm.toHomeomorph), fun x => ?_,
    {x | radius (RD.map x) < 1}, isOpen_lt (continuous_radius.comp RD.continuous_map)
      continuous_const, fun d => ?_, fun x hx => ?_⟩
  · change label tB (RB.symm.map (g' (RD.map x))) = _
    rw [RadialData.label_map, hg'l, RadialData.label_map]
  · change radius (RD.map (mk d 0)) < 1
    rw [RD.map_mk, NNReal.coe_zero, RD.fwd_zero, Real.toNNReal_zero, radius_mk]
    exact one_pos
  · change RB.symm.map (g' (RD.map x)) = f x
    rw [hg'f _ (le_of_lt hx)]
    simp only [f', RadialData.symm_map_map]

end OpenCone

open OpenCone

/-! ### Conical labelled spaces -/

section Conical

variable {Y W B D α : Type*} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace D]

/-- **Conical structures** (Definition II.8.1 of Bredon, *Introduction to Compact
Transformation Groups*, p. 99, for labels in an arbitrary type). A space `Y` labelled by
`tY : Y → α` is conical with base `(B, tB)` and vertex `y₀` if there is a homeomorphism
`h : C°B ≅ Y` taking the vertex (the point corresponding to `B × {0}`) to `y₀` with
`tY (h [b, s]) = tB b` off the vertex: the labels are constant along the rays. -/
def IsConical (tY : Y → α) (tB : B → α) (y₀ : Y) : Prop :=
  ∃ h : OpenCone B ≃ₜ Y, (∀ b, h (mk b 0) = y₀) ∧ ∀ b s, s ≠ 0 → tY (h (mk b s)) = tB b

/-- **Theorem II.8.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 99), for
labels in an arbitrary type `α`. Let `(Y, tY)` and `(W, tW)` be conical with vertices `y₀` and
`w₀` and paracompact Hausdorff bases `B` and `D`. Let `f : W → Y` be a label preserving open
embedding (a homeomorphism onto an open neighborhood of `y₀`) with `f w₀ = y₀`. Then there is a
label preserving homeomorphism `W ≅ Y` coinciding with `f` on a neighborhood of `w₀`. -/
theorem IsConical.exists_homeomorph_eventuallyEq [ParacompactSpace B] [T2Space B]
    [ParacompactSpace D] [T2Space D] {tY : Y → α} {tW : W → α} {tB : B → α} {tD : D → α}
    {y₀ : Y} {w₀ : W} (hY : IsConical tY tB y₀) (hW : IsConical tW tD w₀) {f : W → Y}
    (hf : IsOpenEmbedding f) (hfw : f w₀ = y₀) (hft : ∀ w, tY (f w) = tW w) :
    ∃ g : W ≃ₜ Y, (∀ w, tY (g w) = tW w) ∧ ∀ᶠ w in 𝓝 w₀, g w = f w := by
  obtain ⟨hB, hB0, hBt⟩ := hY
  obtain ⟨hD, hD0, hDt⟩ := hW
  obtain ⟨d₀, -, -⟩ := exists_eq_mk (hD.symm w₀)
  have : Nonempty D := ⟨d₀⟩
  set f' : OpenCone D → OpenCone B := fun x => hB.symm (f (hD x))
  have hf' : IsOpenEmbedding f' :=
    (hB.symm.isOpenEmbedding.comp hf).comp hD.isOpenEmbedding
  have hlab : ∀ x, label tB (f' x) = label tD x := by
    intro x
    obtain ⟨d, s, rfl⟩ := exists_eq_mk x
    obtain ⟨b, t, hbt⟩ := exists_eq_mk (f' (mk d s))
    have hfx : f (hD (mk d s)) = hB (mk b t) := by
      rw [← hbt]
      exact (hB.apply_symm_apply _).symm
    by_cases hs : s = 0
    · subst hs
      have h0 : f' (mk d 0) = mk b 0 := by
        change hB.symm (f (hD (mk d 0))) = _
        rw [hD0, hfw, ← hB0 b, hB.symm_apply_apply]
      rw [h0]
      simp
    · have ht : t ≠ 0 := by
        rintro rfl
        rw [hB0, ← hfw, ← hD0 d] at hfx
        rcases mk_eq_mk.1 (hD.injective (hf.injective hfx)) with h | h
        exacts [hs h.2, hs h.1]
      rw [hbt, label_mk_of_ne_zero tB b ht, label_mk_of_ne_zero tD d hs, ← hBt b t ht, ← hfx,
        hft, hDt d s hs]
  obtain ⟨g', hg'l, V, hV, hV0, hVf⟩ := exists_homeomorph_eqOn_of_isOpenEmbedding hf' hlab
  refine ⟨hD.symm.trans (g'.trans hB), fun w => ?_, ?_⟩
  · change tY (hB (g' (hD.symm w))) = tW w
    obtain ⟨d, s, hds⟩ := exists_eq_mk (hD.symm w)
    have hw : w = hD (mk d s) := by rw [← hds, hD.apply_symm_apply]
    rw [hds, hw]
    by_cases hs : s = 0
    · subst hs
      have h0 : label tB (g' (mk d 0)) = none := by rw [hg'l]; simp
      obtain ⟨b, -, -⟩ := exists_eq_mk (g' (mk d 0))
      rw [eq_mk_zero_of_radius_eq_zero ((label_eq_none_iff tB _).1 h0) b, hB0, hD0, ← hfw,
        hft]
    · obtain ⟨b, t, ht, he, htb⟩ := eq_mk_of_label_eq_some
        ((hg'l _).trans (label_mk_of_ne_zero tD d hs))
      rw [he, hBt b t ht, htb, hDt d s hs]
  · have hmem : hD '' V ∈ 𝓝 w₀ := by
      refine (hD.isOpenMap V hV).mem_nhds ⟨mk d₀ 0, hV0 d₀, hD0 d₀⟩
    filter_upwards [hmem] with w hw
    obtain ⟨x, hx, rfl⟩ := hw
    change hB (g' (hD.symm (hD x))) = f (hD x)
    rw [hD.symm_apply_apply, hVf hx]
    exact hB.apply_symm_apply _

end Conical

end TopComb
