module

public import TopComb.Cech.Excision
public import TopComb.Cech.Homotopy

@[expose] public section

/-!
# Products with the disk in Čech cohomology

Let `C` be a paracompact Hausdorff space, `C' ⊆ C` closed, `D² ⊆ ℂ` the closed unit disk and
`S¹ ⊆ D²` the unit circle.

* `diskEquiv`: `Ȟⁿ(C, C'; M) ≅ Ȟⁿ⁺²(C × D², C × S¹ ∪ C' × D²; M)` for every coefficient module
  `M`, natural in maps of pairs (`diskEquiv_naturality`); in low degrees
  `Ȟ⁰(C × D², C × S¹ ∪ C' × D²) = 0` and `Ȟ¹(C × D², C × S¹ ∪ C' × D²) = 0`
  (`subsingleton_cohomology_disk_zero`, `subsingleton_cohomology_disk_one`).
* The isomorphism is the composite of two suspension isomorphisms, each the Mayer–Vietoris
  connecting map of a decomposition into two closed halves:
  `segSuspensionEquiv` for `C × [-1, 1] = C × [0, 1] ∪ C × [-1, 0]` relative to
  `C × {±1} ∪ C' × [-1, 1]`, with middle piece `C × {0} ≅ C`, and `diskSuspensionEquiv` for the
  half disks `C × D²₊ ∪ C × D²₋` relative to `C × S¹ ∪ C' × D²`, with middle piece the real
  diameter `C × [-1, 1]`.
* The connecting maps are bijective because each half deforms into its relative part
  (`subsingleton_cohomology_of_homotopy`): a half segment is pushed to its end point, and a half
  disk is pushed vertically onto its boundary arc (`diskPush`).

Everything is built from maps of pairs, identifications by homeomorphisms and Mayer–Vietoris
connecting maps.
-/

noncomputable section

open Set CategoryTheory Topology Complex
open scoped unitInterval

namespace TopComb.Cech

universe u v

section Contractible

variable {Z : Type u} [TopologicalSpace Z] {R : Type v} [CommRing R]

/-- **Pairs deforming into the subspace have vanishing cohomology**: if a homotopy from the
identity of a paracompact Hausdorff space `Z` to a map `r` with values in `B` keeps `B` inside
`B`, then `Ȟⁿ(Z, B; M) = 0`. -/
theorem subsingleton_cohomology_of_homotopy [ParacompactSpace Z] [T2Space Z] {B : Set Z}
    {r : C(Z, Z)} (H : (ContinuousMap.id Z).Homotopy r) (hr : ∀ z, r z ∈ B)
    (hH : ∀ t : I, ∀ z ∈ B, H (t, z) ∈ B) (k : NerveKind) (M : ModuleCat.{max u v} R)
    (n : ℕ) : Subsingleton (cohomology PUnit.{1} Z B M n k) := by
  have hrB : B ⊆ r ⁻¹' B := fun z _ => hr z
  have e := cohomologyMap_eq_of_homotopy k M n H hH (fun z hz => hz) hrB
  have hid : cohomologyMap (G := PUnit.{1}) k M n (ContinuousMap.id Z).continuous
      (fun _ _ => rfl) (fun z hz => hz : B ⊆ (ContinuousMap.id Z) ⁻¹' B) = 𝟙 _ :=
    cohomologyMap_eq_id k M n _ _ rfl _
  have hfac := cohomologyMap_comp_eq (G := PUnit.{1}) (k := k) (M := M) (n := n)
    (A := B) (A' := univ) (A'' := B) continuous_id (fun _ _ => rfl) r.continuous
    (fun _ _ => rfl) r.continuous (fun _ _ => rfl) (fun _ => rfl) (subset_univ _)
    (fun z _ => hr z) hrB
  have hz := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) (rfl : (univ : Set Z) = univ)
    k M n
  refine ⟨fun x y => ?_⟩
  have hx : ∀ w, w = (cohomologyMap (G := PUnit.{1}) k M n continuous_id (fun _ _ => rfl)
      (subset_univ B)).hom ((cohomologyMap (G := PUnit.{1}) k M n r.continuous
        (fun _ _ => rfl) (fun z _ => hr z : univ ⊆ r ⁻¹' B)).hom w) := fun w => by
    have := congrArg (fun φ => φ.hom w) (hid.symm.trans (e.trans hfac))
    exact this
  rw [hx x, hx y, Subsingleton.elim ((cohomologyMap (G := PUnit.{1}) k M n r.continuous
    (fun _ _ => rfl) (fun z _ => hr z : univ ⊆ r ⁻¹' B)).hom x)]

end Contractible

section Segment

/-- The segment `[-1, 1]`. -/
abbrev Seg : Type := ↥(Icc (-1 : ℝ) 1)

variable {C : Type u} [TopologicalSpace C]

/-- The half `{(c, t) : 0 ≤ s t}` of `C × [-1, 1]`, for `s = ±1`. -/
def segHalf (s : ℝ) : Set (C × Seg) :=
  {p | 0 ≤ s * (p.2 : ℝ)}

/-- `C × {±1} ∪ C' × [-1, 1]` in `C × [-1, 1]`. -/
def segRel (C' : Set C) : Set (C × Seg) :=
  {p | |(p.2 : ℝ)| = 1} ∪ Prod.fst ⁻¹' C'

theorem isClosed_segHalf (s : ℝ) : IsClosed (segHalf (C := C) s) :=
  isClosed_le continuous_const (continuous_const.mul (continuous_subtype_val.comp continuous_snd))

theorem isClosed_segRel {C' : Set C} (hC' : IsClosed C') : IsClosed (segRel C') :=
  (isClosed_eq (continuous_abs.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const).union (hC'.preimage continuous_fst)

omit [TopologicalSpace C] in
theorem segHalf_union : segHalf (C := C) 1 ∪ segHalf (-1) = univ :=
  eq_univ_of_forall fun p => by
    rcases le_total 0 (p.2 : ℝ) with h | h
    · exact Or.inl (show 0 ≤ 1 * (p.2 : ℝ) by linarith)
    · exact Or.inr (show 0 ≤ -1 * (p.2 : ℝ) by linarith)

theorem sign_mem_Icc {s : ℝ} (hs : s = 1 ∨ s = -1) : s ∈ Icc (-1 : ℝ) 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem sign_mul_self {s : ℝ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem abs_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- The retraction of the half `segHalf s` to its end `C × {s}`. -/
def segRetract {s : ℝ} (hs : s = 1 ∨ s = -1) :
    C(↥(segHalf (C := C) s), ↥(segHalf (C := C) s)) where
  toFun z := ⟨(z.1.1, ⟨s, sign_mem_Icc hs⟩), show 0 ≤ s * s by rw [sign_mul_self hs]; norm_num⟩
  continuous_toFun := by fun_prop

/-- The deformation of the half `segHalf s` to its end `C × {s}`, moving the segment
coordinate linearly. -/
def segHomotopy {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (ContinuousMap.id ↥(segHalf (C := C) s)).Homotopy (segRetract hs) where
  toFun p := ⟨(p.2.1.1, ⟨(1 - (p.1 : ℝ)) * (p.2.1.2 : ℝ) + (p.1 : ℝ) * s, by
      obtain ⟨h₁, h₂⟩ := p.2.1.2.2
      obtain ⟨hs₁, hs₂⟩ := sign_mem_Icc hs
      have ht₀ := p.1.2.1
      have ht₁ := p.1.2.2
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ht₁) (by linarith : (0 : ℝ) ≤ 1 + _),
        mul_nonneg ht₀ (by linarith : (0 : ℝ) ≤ 1 + s),
        mul_nonneg ht₀ (by linarith : (0 : ℝ) ≤ 1 - s),
        mul_nonneg (sub_nonneg.2 ht₁) (by linarith : (0 : ℝ) ≤ 1 - (p.2.1.2 : ℝ))]⟩),
    show 0 ≤ s * ((1 - (p.1 : ℝ)) * (p.2.1.2 : ℝ) + (p.1 : ℝ) * s) by
      have h := p.2.2
      have hss := sign_mul_self hs
      have ht₀ := p.1.2.1
      have ht₁ := p.1.2.2
      change 0 ≤ s * (p.2.1.2 : ℝ) at h
      nlinarith [mul_nonneg (sub_nonneg.2 ht₁) h]⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by ext <;> simp
  map_one_left z := by ext <;> simp [segRetract]

/-- On the half `segHalf s`, a point of `C × {±1}` is the end `s`. -/
theorem eq_sign_of_abs_eq_one {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : |u| = 1) (hsu : 0 ≤ s * u) :
    u = s := by
  have h₁ : s * u = 1 := by rw [← abs_of_nonneg hsu, abs_mul, abs_sign hs, hu, one_mul]
  calc u = (s * s) * u := by rw [sign_mul_self hs, one_mul]
    _ = s := by rw [mul_assoc, h₁, mul_one]

/-- **The halves of `C × [-1, 1]` relative to `C × {±1} ∪ C' × [-1, 1]` have vanishing
cohomology.** -/
theorem subsingleton_cohomology_segHalf [ParacompactSpace C] [T2Space C] {s : ℝ}
    (hs : s = 1 ∨ s = -1) (C' : Set C) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} ↥(segHalf (C := C) s) (Subtype.val ⁻¹' segRel C') M n) := by
  have := (isClosed_segHalf (C := C) s).isClosedEmbedding_subtypeVal.paracompactSpace
  refine subsingleton_cohomology_of_homotopy (segHomotopy hs) (fun _ => Or.inl (abs_sign hs))
    (fun t z hz => ?_) .rel M n
  rcases hz with hz | hz
  · have hu := eq_sign_of_abs_eq_one hs hz z.2
    refine Or.inl ?_
    change |(1 - (t : ℝ)) * ((z.1.2 : ℝ)) + (t : ℝ) * s| = 1
    rw [hu, ← add_mul, sub_add_cancel, one_mul, abs_sign hs]
  · exact Or.inr hz

end Segment

section Disk

/-- The closed unit disk `D² ⊆ ℂ`. -/
abbrev Disk : Type := ↥(Metric.closedBall (0 : ℂ) 1)

variable {C : Type u} [TopologicalSpace C]

/-- The half `{(c, x) : 0 ≤ s Im x}` of `C × D²`, for `s = ±1`. -/
def diskHalf (s : ℝ) : Set (C × Disk) :=
  {p | 0 ≤ s * (p.2 : ℂ).im}

/-- `C × S¹ ∪ C' × D²` in `C × D²`. -/
def diskRel (C' : Set C) : Set (C × Disk) :=
  {p | ‖(p.2 : ℂ)‖ = 1} ∪ Prod.fst ⁻¹' C'

theorem isClosed_diskHalf (s : ℝ) : IsClosed (diskHalf (C := C) s) :=
  isClosed_le continuous_const (continuous_const.mul
    (continuous_im.comp (continuous_subtype_val.comp continuous_snd)))

theorem isClosed_diskRel {C' : Set C} (hC' : IsClosed C') : IsClosed (diskRel C') :=
  (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const).union (hC'.preimage continuous_fst)

omit [TopologicalSpace C] in
theorem diskHalf_union : diskHalf (C := C) 1 ∪ diskHalf (-1) = univ :=
  eq_univ_of_forall fun p => by
    rcases le_total 0 (p.2 : ℂ).im with h | h
    · exact Or.inl (show 0 ≤ 1 * (p.2 : ℂ).im by linarith)
    · exact Or.inr (show 0 ≤ -1 * (p.2 : ℂ).im by linarith)

theorem norm_sq_eq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The vertical push of the half disk to its arc: the point of the arc over `x`, and the
convex combinations. -/
def diskPush (s t : ℝ) (x : ℂ) : ℂ :=
  (x.re : ℂ) + (((1 - t) * x.im + t * (s * √(1 - x.re ^ 2)) : ℝ) : ℂ) * Complex.I

theorem diskPush_re (s t : ℝ) (x : ℂ) : (diskPush s t x).re = x.re := by
  simp [diskPush]

theorem diskPush_im (s t : ℝ) (x : ℂ) :
    (diskPush s t x).im = (1 - t) * x.im + t * (s * √(1 - x.re ^ 2)) := by
  simp [diskPush]

theorem continuous_diskPush (s : ℝ) : Continuous fun p : ℝ × ℂ => diskPush s p.1 p.2 := by
  unfold diskPush
  fun_prop

/-- **The vertical push stays in the half disk.** -/
theorem diskPush_mem {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {x : ℂ}
    (hx : ‖x‖ ≤ 1) (hsx : 0 ≤ s * x.im) :
    ‖diskPush s t x‖ ≤ 1 ∧ 0 ≤ s * (diskPush s t x).im := by
  have hss := sign_mul_self hs
  have hn := norm_sq_eq x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have ha : 0 ≤ 1 - x.re ^ 2 := by nlinarith [sq_nonneg x.im]
  set q := √(1 - x.re ^ 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 1 - x.re ^ 2 := Real.sq_sqrt ha
  have hsb : s * x.im ≤ q := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (s * x.im)]
  have him := diskPush_im s t x
  have hsm : s * (diskPush s t x).im = (1 - t) * (s * x.im) + t * q := by
    rw [him]; ring_nf; rw [show s ^ 2 = s * s by ring, hss]; ring
  have hm0 : 0 ≤ s * (diskPush s t x).im := by
    rw [hsm]; nlinarith [mul_nonneg (sub_nonneg.2 ht₁) hsx, mul_nonneg ht₀ hq0]
  have hm1 : s * (diskPush s t x).im ≤ q := by
    rw [hsm]; nlinarith [mul_le_mul_of_nonneg_left hsb (sub_nonneg.2 ht₁)]
  refine ⟨?_, hm0⟩
  have hsq : (diskPush s t x).im ^ 2 ≤ q ^ 2 := by
    have : (diskPush s t x).im ^ 2 = (s * (diskPush s t x).im) ^ 2 := by
      rw [mul_pow, show s ^ 2 = s * s by ring, hss, one_mul]
    rw [this]
    exact pow_le_pow_left₀ hm0 hm1 2
  have h2 : ‖diskPush s t x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq, diskPush_re]; nlinarith
  nlinarith [norm_nonneg (diskPush s t x)]

/-- **The end of the vertical push lies on the circle.** -/
theorem norm_diskPush_one {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖diskPush s 1 x‖ = 1 := by
  have hn := norm_sq_eq x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have ha : 0 ≤ 1 - x.re ^ 2 := by nlinarith [sq_nonneg x.im]
  have h2 : ‖diskPush s 1 x‖ ^ 2 = 1 := by
    rw [norm_sq_eq, diskPush_re, diskPush_im, sub_self, zero_mul, zero_add, one_mul, mul_pow,
      show s ^ 2 = s * s by ring, sign_mul_self hs, one_mul, Real.sq_sqrt ha]
    ring
  nlinarith [norm_nonneg (diskPush s 1 x)]

/-- **The vertical push fixes the arc.** -/
theorem diskPush_eq_self {s t : ℝ} (hs : s = 1 ∨ s = -1) {x : ℂ} (hx : ‖x‖ = 1)
    (hsx : 0 ≤ s * x.im) : diskPush s t x = x := by
  have hn := norm_sq_eq x
  rw [hx] at hn
  have ha : 0 ≤ 1 - x.re ^ 2 := by nlinarith [sq_nonneg x.im]
  have hq : √(1 - x.re ^ 2) = s * x.im := by
    rw [show 1 - x.re ^ 2 = (s * x.im) ^ 2 by
      rw [mul_pow, show s ^ 2 = s * s by ring, sign_mul_self hs, one_mul]; linarith]
    exact Real.sqrt_sq hsx
  apply Complex.ext
  · rw [diskPush_re]
  · rw [diskPush_im, hq]
    linear_combination (t * x.im) * sign_mul_self hs

theorem diskPush_zero (s : ℝ) (x : ℂ) : diskPush s 0 x = x :=
  Complex.ext (diskPush_re _ _ _) (by rw [diskPush_im]; ring)

theorem norm_le_one_of_mem_disk (x : Disk) : ‖(x : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2

/-- The retraction of the half disk `diskHalf s` to its arc, by the vertical push. -/
def diskRetract {s : ℝ} (hs : s = 1 ∨ s = -1) :
    C(↥(diskHalf (C := C) s), ↥(diskHalf (C := C) s)) where
  toFun z := ⟨(z.1.1, ⟨diskPush s 1 z.1.2, mem_closedBall_zero_iff.2
      (diskPush_mem hs zero_le_one le_rfl (norm_le_one_of_mem_disk z.1.2) z.2).1⟩),
    (diskPush_mem hs zero_le_one le_rfl (norm_le_one_of_mem_disk z.1.2) z.2).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (Continuous.subtype_mk ((continuous_diskPush s).comp (continuous_const.prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) _)) _

/-- **The vertical push of the half disk `diskHalf s` to its arc**, a homotopy from the identity
to `Cech.diskRetract`. -/
def diskHomotopy {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (ContinuousMap.id ↥(diskHalf (C := C) s)).Homotopy (diskRetract hs) where
  toFun p := ⟨(p.2.1.1, ⟨diskPush s p.1 p.2.1.2, mem_closedBall_zero_iff.2
      (diskPush_mem hs p.1.2.1 p.1.2.2 (norm_le_one_of_mem_disk p.2.1.2) p.2.2).1⟩),
    (diskPush_mem hs p.1.2.1 p.1.2.2 (norm_le_one_of_mem_disk p.2.1.2) p.2.2).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      (Continuous.subtype_mk ((continuous_diskPush s).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _)) _
  map_zero_left z := by
    apply Subtype.ext
    refine Prod.ext rfl (Subtype.ext ?_)
    exact diskPush_zero s _
  map_one_left _ := rfl

/-- **The halves of `C × D²` relative to `C × S¹ ∪ C' × D²` have vanishing cohomology.** -/
theorem subsingleton_cohomology_diskHalf [ParacompactSpace C] [T2Space C] {s : ℝ}
    (hs : s = 1 ∨ s = -1) (C' : Set C) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} ↥(diskHalf (C := C) s) (Subtype.val ⁻¹' diskRel C') M n) :=
  by
  have := (isClosed_diskHalf (C := C) s).isClosedEmbedding_subtypeVal.paracompactSpace
  refine subsingleton_cohomology_of_homotopy (diskHomotopy hs)
    (fun z => Or.inl (norm_diskPush_one hs (norm_le_one_of_mem_disk z.1.2)))
    (fun t z hz => ?_) .rel M n
  rcases hz with hz | hz
  · refine Or.inl ?_
    change ‖diskPush s t z.1.2‖ = 1
    rw [diskPush_eq_self hs hz z.2]
    exact hz
  · exact Or.inr hz

end Disk

section Identify

variable {C : Type u} [TopologicalSpace C]

omit [TopologicalSpace C] in
theorem eq_zero_of_mem_segHalf_inter {z : C × Seg}
    (hz : z ∈ segHalf (C := C) 1 ∩ segHalf (-1)) : (z.2 : ℝ) = 0 := by
  obtain ⟨h₁, h₂⟩ := hz
  change 0 ≤ 1 * (z.2 : ℝ) at h₁
  change 0 ≤ -1 * (z.2 : ℝ) at h₂
  linarith

omit [TopologicalSpace C] in
theorem im_eq_zero_of_mem_diskHalf_inter {z : C × Disk}
    (hz : z ∈ diskHalf (C := C) 1 ∩ diskHalf (-1)) : (z.2 : ℂ).im = 0 := by
  obtain ⟨h₁, h₂⟩ := hz
  change 0 ≤ 1 * (z.2 : ℂ).im at h₁
  change 0 ≤ -1 * (z.2 : ℂ).im at h₂
  linarith

/-- **The middle of `C × [-1, 1]` is `C × {0} ≅ C`.** -/
def segMiddleHomeomorph : ↥(segHalf (C := C) 1 ∩ segHalf (-1)) ≃ₜ C where
  toFun z := z.1.1
  invFun c := ⟨(c, ⟨0, by norm_num⟩), show 0 ≤ (1 : ℝ) * 0 ∧ 0 ≤ (-1 : ℝ) * 0 by norm_num⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext (eq_zero_of_mem_segHalf_inter z.2).symm))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := by fun_prop

theorem segMiddleHomeomorph_preimage (C' : Set C) :
    segMiddleHomeomorph ⁻¹' C' = Subtype.val ⁻¹' segRel C' := by
  ext z
  change z.1.1 ∈ C' ↔ |(z.1.2 : ℝ)| = 1 ∨ z.1.1 ∈ C'
  rw [eq_zero_of_mem_segHalf_inter z.2]
  simp

/-- **The middle of `C × D²` is `C × [-1, 1]`**, by the real part. -/
def diskMiddleHomeomorph : ↥(diskHalf (C := C) 1 ∩ diskHalf (-1)) ≃ₜ C × Seg where
  toFun z := (z.1.1, ⟨(z.1.2 : ℂ).re, abs_le.1 ((Complex.abs_re_le_norm _).trans
    (norm_le_one_of_mem_disk z.1.2))⟩)
  invFun p := ⟨(p.1, ⟨((p.2 : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 p.2.2)⟩),
    show 0 ≤ (1 : ℝ) * ((p.2 : ℝ) : ℂ).im ∧ 0 ≤ (-1 : ℝ) * ((p.2 : ℝ) : ℂ).im by simp⟩
  left_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext (Complex.ext (by simp)
    (by simp [im_eq_zero_of_mem_diskHalf_inter z.2]))))
  right_inv p := Prod.ext rfl (Subtype.ext (by simp))
  continuous_toFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk
      (continuous_re.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))) _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)) _)) _

theorem diskMiddleHomeomorph_preimage (C' : Set C) :
    diskMiddleHomeomorph ⁻¹' segRel C' = Subtype.val ⁻¹' diskRel C' := by
  ext z
  change |(z.1.2 : ℂ).re| = 1 ∨ z.1.1 ∈ C' ↔ ‖(z.1.2 : ℂ)‖ = 1 ∨ z.1.1 ∈ C'
  have hx : ((z.1.2 : ℂ).re : ℂ) = z.1.2 :=
    Complex.ext (by simp) (by simp [im_eq_zero_of_mem_diskHalf_inter z.2])
  rw [← hx, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

end Identify

section Thom

variable {C : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C] {C' : Set C}
  (hC' : IsClosed C') {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- The Mayer–Vietoris connecting map of `C × [-1, 1] = C × [0, 1] ∪ C × [-1, 0]` relative to
`C × {±1} ∪ C' × [-1, 1]`. -/
def segConnecting (n : ℕ) :
    cohomology PUnit.{1} ↥(segHalf (C := C) 1 ∩ segHalf (-1)) (Subtype.val ⁻¹' segRel C') M n ⟶
      cohomology PUnit.{1} (C × Seg) (segRel C') M (n + 1) :=
  mvConnecting (isClosed_segRel hC') (isClosed_segHalf 1) (isClosed_segHalf (-1)) segHalf_union
    M n

/-- The Mayer–Vietoris connecting map of `C × D² = C × D²₊ ∪ C × D²₋` relative to
`C × S¹ ∪ C' × D²`. -/
def diskConnecting (n : ℕ) :
    cohomology PUnit.{1} ↥(diskHalf (C := C) 1 ∩ diskHalf (-1)) (Subtype.val ⁻¹' diskRel C') M
      n ⟶ cohomology PUnit.{1} (C × Disk) (diskRel C') M (n + 1) :=
  mvConnecting (isClosed_diskRel hC') (isClosed_diskHalf 1) (isClosed_diskHalf (-1))
    diskHalf_union M n

/-- **The connecting map of the halves of `C × [-1, 1]` is bijective**: both halves deform into
their relative parts, so their cohomology vanishes. -/
theorem bijective_segConnecting (n : ℕ) : Function.Bijective (segConnecting hC' M n).hom :=
  bijective_mvConnecting_of_pieces _ _ _ _ M n
    (subsingleton_cohomology_segHalf (Or.inl rfl) C' M n)
    (subsingleton_cohomology_segHalf (Or.inr rfl) C' M n)
    (subsingleton_cohomology_segHalf (Or.inl rfl) C' M (n + 1))
    (subsingleton_cohomology_segHalf (Or.inr rfl) C' M (n + 1))

/-- **The connecting map of the half disks of `C × D²` is bijective**: both half disks deform
into their relative parts, so their cohomology vanishes. -/
theorem bijective_diskConnecting (n : ℕ) : Function.Bijective (diskConnecting hC' M n).hom :=
  bijective_mvConnecting_of_pieces _ _ _ _ M n
    (subsingleton_cohomology_diskHalf (Or.inl rfl) C' M n)
    (subsingleton_cohomology_diskHalf (Or.inr rfl) C' M n)
    (subsingleton_cohomology_diskHalf (Or.inl rfl) C' M (n + 1))
    (subsingleton_cohomology_diskHalf (Or.inr rfl) C' M (n + 1))

include hC' in
/-- `Ȟ⁰(C × [-1, 1], C × {±1} ∪ C' × [-1, 1]; M) = 0`. -/
theorem subsingleton_cohomology_seg_zero :
    Subsingleton (cohomology PUnit.{1} (C × Seg) (segRel C') M 0) :=
  subsingleton_cohomology_zero_of_pieces (isClosed_segRel hC') (isClosed_segHalf 1)
    (isClosed_segHalf (-1)) segHalf_union M
    (subsingleton_cohomology_segHalf (Or.inl rfl) C' M 0)
    (subsingleton_cohomology_segHalf (Or.inr rfl) C' M 0)

include hC' in
/-- `Ȟ⁰(C × D², C × S¹ ∪ C' × D²; M) = 0`. -/
theorem subsingleton_cohomology_disk_zero :
    Subsingleton (cohomology PUnit.{1} (C × Disk) (diskRel C') M 0) :=
  subsingleton_cohomology_zero_of_pieces (isClosed_diskRel hC') (isClosed_diskHalf 1)
    (isClosed_diskHalf (-1)) diskHalf_union M
    (subsingleton_cohomology_diskHalf (Or.inl rfl) C' M 0)
    (subsingleton_cohomology_diskHalf (Or.inr rfl) C' M 0)

include hC' in
/-- `Ȟ¹(C × D², C × S¹ ∪ C' × D²; M) = 0`. -/
theorem subsingleton_cohomology_disk_one :
    Subsingleton (cohomology PUnit.{1} (C × Disk) (diskRel C') M 1) := by
  have := subsingleton_cohomology_seg_zero hC' M
  have e := (cohomologyIsoOfHomeomorph .rel M 0 (diskMiddleHomeomorph (C := C))
    (diskMiddleHomeomorph_preimage C')).toLinearEquiv
  have : Subsingleton (cohomology PUnit.{1} ↥(diskHalf (C := C) 1 ∩ diskHalf (-1))
      (Subtype.val ⁻¹' diskRel C') M 0) := e.symm.subsingleton
  exact (bijective_diskConnecting hC' M 0).2.subsingleton

/-- **The suspension isomorphism of the segment**:
`Ȟⁿ(C, C'; M) ≅ Ȟⁿ⁺¹(C × [-1, 1], C × {±1} ∪ C' × [-1, 1]; M)`, the identification of `C` with
`C × {0}` followed by the Mayer–Vietoris connecting map of the halves `C × [0, 1]`,
`C × [-1, 0]`. -/
def segSuspensionEquiv (n : ℕ) :
    cohomology PUnit.{1} C C' M n ≃ₗ[R] cohomology PUnit.{1} (C × Seg) (segRel C') M (n + 1) :=
  (cohomologyIsoOfHomeomorph .rel M n (segMiddleHomeomorph (C := C))
    (segMiddleHomeomorph_preimage C')).toLinearEquiv.trans
      (LinearEquiv.ofBijective _ (bijective_segConnecting hC' M n))

/-- **The suspension isomorphism of the disk**:
`Ȟⁿ⁺¹(C × [-1, 1], C × {±1} ∪ C' × [-1, 1]; M) ≅ Ȟⁿ⁺²(C × D², C × S¹ ∪ C' × D²; M)`, the
identification of `C × [-1, 1]` with the real diameter followed by the Mayer–Vietoris connecting
map of the half disks. -/
def diskSuspensionEquiv (n : ℕ) :
    cohomology PUnit.{1} (C × Seg) (segRel C') M n ≃ₗ[R]
      cohomology PUnit.{1} (C × Disk) (diskRel C') M (n + 1) :=
  (cohomologyIsoOfHomeomorph .rel M n (diskMiddleHomeomorph (C := C))
    (diskMiddleHomeomorph_preimage C')).toLinearEquiv.trans
      (LinearEquiv.ofBijective _ (bijective_diskConnecting hC' M n))

/-- **Products with the disk**: `Ȟⁿ(C, C'; M) ≅ Ȟⁿ⁺²(C × D², C × S¹ ∪ C' × D²; M)` for a
paracompact Hausdorff space `C` and a closed set `C'`, the composite of the suspension
isomorphisms of the segment and of the disk. -/
def diskEquiv (n : ℕ) :
    cohomology PUnit.{1} C C' M n ≃ₗ[R] cohomology PUnit.{1} (C × Disk) (diskRel C') M (n + 2) :=
  (segSuspensionEquiv hC' M n).trans (diskSuspensionEquiv hC' M (n + 1))

end Thom

section Naturality

/-- Every map is equivariant for the trivial group. -/
theorem punit_equivariant {X Y : Type*} (g : X → Y) (c : PUnit.{1}) (x : X) :
    g (c • x) = c • g x :=
  rfl

variable {C E : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C] [TopologicalSpace E]
  [ParacompactSpace E] [T2Space E] {C' : Set C} {E' : Set E} (hC' : IsClosed C')
  (hE' : IsClosed E') {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {f : C → E}
  (hf : Continuous f) (hfC : C' ⊆ f ⁻¹' E')

omit [TopologicalSpace C] [ParacompactSpace C] [T2Space C] [TopologicalSpace E]
  [ParacompactSpace E] [T2Space E] in
include hfC in
theorem segRel_subset : segRel C' ⊆ Prod.map f id ⁻¹' segRel E' := by
  rintro p (h | h)
  · exact Or.inl h
  · exact Or.inr (hfC h)

omit [TopologicalSpace C] [ParacompactSpace C] [T2Space C] [TopologicalSpace E]
  [ParacompactSpace E] [T2Space E] in
include hfC in
theorem diskRel_subset : diskRel C' ⊆ Prod.map f id ⁻¹' diskRel E' := by
  rintro p (h | h)
  · exact Or.inl h
  · exact Or.inr (hfC h)

omit [TopologicalSpace C] [ParacompactSpace C] [T2Space C] [TopologicalSpace E]
  [ParacompactSpace E] [T2Space E] in
theorem mapsTo_segHalf (s : ℝ) :
    MapsTo (Prod.map f id) (segHalf (C := C) s) (segHalf (C := E) s) :=
  fun _ h => h

omit [TopologicalSpace C] [ParacompactSpace C] [T2Space C] [TopologicalSpace E]
  [ParacompactSpace E] [T2Space E] in
theorem mapsTo_diskHalf (s : ℝ) :
    MapsTo (Prod.map f id) (diskHalf (C := C) s) (diskHalf (C := E) s) :=
  fun _ h => h

include hC' hE' in
/-- **Naturality of the suspension isomorphism of the segment** for maps of pairs
`f : (C, C') → (E, E')`. -/
theorem segSuspensionEquiv_naturality (n : ℕ) (y : cohomology PUnit.{1} E E' M n) :
    segSuspensionEquiv hC' M n ((cohomologyMap .rel M n hf (fun _ _ => rfl) hfC).hom y) =
      (cohomologyMap .rel M (n + 1) (hf.prodMap continuous_id) (fun _ _ => rfl)
        (segRel_subset hfC)).hom (segSuspensionEquiv hE' M n y) := by
  have hm := (mapsTo_segHalf (f := f) 1).inter_inter (mapsTo_segHalf (f := f) (-1))
  have hfr := (hf.prodMap continuous_id).restrict hm
  have h₁ : (Subtype.val ⁻¹' segRel C' : Set ↥(segHalf (C := C) 1 ∩ segHalf (-1))) ⊆
      (f ∘ segMiddleHomeomorph) ⁻¹' E' := fun z hz =>
    hfC ((segMiddleHomeomorph_preimage C').ge hz)
  have s₁ : cohomologyMap .rel M n hf (fun _ _ => rfl) hfC ≫
      cohomologyMap .rel M n segMiddleHomeomorph.continuous (fun _ _ => rfl)
        (segMiddleHomeomorph_preimage C').ge =
      cohomologyMap .rel M n segMiddleHomeomorph.continuous (fun _ _ => rfl)
          (segMiddleHomeomorph_preimage E').ge ≫
        cohomologyMap .rel M n hfr (fun _ _ => rfl)
          (preimage_val_subset_preimage_restrict hm (segRel_subset hfC)) :=
    (cohomologyMap_comp_eq (f := segMiddleHomeomorph (C := C)) (g := f)
      (h := f ∘ segMiddleHomeomorph (C := C)) segMiddleHomeomorph.continuous (fun _ _ => rfl) hf
      (fun _ _ => rfl) (hf.comp segMiddleHomeomorph.continuous) (punit_equivariant _)
      (fun _ => rfl) _ _ h₁).symm.trans
    (cohomologyMap_comp_eq (f := MapsTo.restrict _ _ _ hm) (g := segMiddleHomeomorph (C := E))
      (h := f ∘ segMiddleHomeomorph (C := C)) hfr (fun _ _ => rfl) segMiddleHomeomorph.continuous
      (fun _ _ => rfl) (hf.comp segMiddleHomeomorph.continuous) (punit_equivariant _) (fun _ => rfl)
      _ _ h₁)
  have s₂ := mvConnecting_naturality (isClosed_segRel hE') (isClosed_segHalf 1)
    (isClosed_segHalf (-1)) (isClosed_segRel hC') (isClosed_segHalf 1) (isClosed_segHalf (-1))
    M n (hf.prodMap continuous_id) (segRel_subset hfC) segHalf_union segHalf_union
    (mapsTo_segHalf 1) (mapsTo_segHalf (-1))
  change (segConnecting hC' M n).hom ((cohomologyMap .rel M n segMiddleHomeomorph.continuous
      (fun _ _ => rfl) (segMiddleHomeomorph_preimage C').ge).hom
        ((cohomologyMap .rel M n hf (fun _ _ => rfl) hfC).hom y)) = _
  exact (congrArg (segConnecting hC' M n).hom (congrArg (fun φ => φ.hom y) s₁)).trans
    (congrArg (fun φ => φ.hom ((cohomologyMap .rel M n (segMiddleHomeomorph (C := E)).continuous
      (fun _ _ => rfl) (segMiddleHomeomorph_preimage E').ge).hom y)) s₂).symm

include hC' hE' in
/-- **Naturality of the suspension isomorphism of the disk** for maps of pairs
`f : (C, C') → (E, E')`. -/
theorem diskSuspensionEquiv_naturality (n : ℕ)
    (y : cohomology PUnit.{1} (E × Seg) (segRel E') M n) :
    diskSuspensionEquiv hC' M n ((cohomologyMap .rel M n (hf.prodMap continuous_id)
        (fun _ _ => rfl) (segRel_subset hfC)).hom y) =
      (cohomologyMap .rel M (n + 1) (hf.prodMap continuous_id) (fun _ _ => rfl)
        (diskRel_subset hfC)).hom (diskSuspensionEquiv hE' M n y) := by
  have hm := (mapsTo_diskHalf (f := f) 1).inter_inter (mapsTo_diskHalf (f := f) (-1))
  have hfr := (hf.prodMap continuous_id).restrict hm
  have h₁ : (Subtype.val ⁻¹' diskRel C' : Set ↥(diskHalf (C := C) 1 ∩ diskHalf (-1))) ⊆
      (Prod.map f id ∘ diskMiddleHomeomorph) ⁻¹' segRel E' := fun z hz =>
    segRel_subset hfC ((diskMiddleHomeomorph_preimage C').ge hz)
  have s₁ : cohomologyMap .rel M n (hf.prodMap continuous_id) (fun _ _ => rfl)
        (segRel_subset hfC) ≫
      cohomologyMap .rel M n diskMiddleHomeomorph.continuous (fun _ _ => rfl)
        (diskMiddleHomeomorph_preimage C').ge =
      cohomologyMap .rel M n diskMiddleHomeomorph.continuous (fun _ _ => rfl)
          (diskMiddleHomeomorph_preimage E').ge ≫
        cohomologyMap .rel M n hfr (fun _ _ => rfl)
          (preimage_val_subset_preimage_restrict hm (diskRel_subset hfC)) :=
    (cohomologyMap_comp_eq (f := diskMiddleHomeomorph (C := C)) (g := Prod.map f id)
      (h := Prod.map f id ∘ diskMiddleHomeomorph (C := C)) diskMiddleHomeomorph.continuous
      (fun _ _ => rfl) (hf.prodMap continuous_id) (fun _ _ => rfl)
      ((hf.prodMap continuous_id).comp diskMiddleHomeomorph.continuous)
      (punit_equivariant _)
      (fun _ => rfl) _ _ h₁).symm.trans
    (cohomologyMap_comp_eq (f := MapsTo.restrict _ _ _ hm)
      (g := diskMiddleHomeomorph (C := E)) (h := Prod.map f id ∘ diskMiddleHomeomorph (C := C))
      hfr (fun _ _ => rfl)
      diskMiddleHomeomorph.continuous (fun _ _ => rfl)
      ((hf.prodMap continuous_id).comp diskMiddleHomeomorph.continuous)
      (punit_equivariant _)
      (fun _ => rfl) _ _ h₁)
  have s₂ := mvConnecting_naturality (isClosed_diskRel hE') (isClosed_diskHalf 1)
    (isClosed_diskHalf (-1)) (isClosed_diskRel hC') (isClosed_diskHalf 1)
    (isClosed_diskHalf (-1)) M n (hf.prodMap continuous_id) (diskRel_subset hfC)
    diskHalf_union diskHalf_union (mapsTo_diskHalf 1) (mapsTo_diskHalf (-1))
  change (diskConnecting hC' M n).hom ((cohomologyMap .rel M n diskMiddleHomeomorph.continuous
      (fun _ _ => rfl) (diskMiddleHomeomorph_preimage C').ge).hom
        ((cohomologyMap .rel M n (hf.prodMap continuous_id) (fun _ _ => rfl)
          (segRel_subset hfC)).hom y)) = _
  exact (congrArg (diskConnecting hC' M n).hom (congrArg (fun φ => φ.hom y) s₁)).trans
    (congrArg (fun φ => φ.hom ((cohomologyMap .rel M n (diskMiddleHomeomorph (C := E)).continuous
      (fun _ _ => rfl) (diskMiddleHomeomorph_preimage E').ge).hom y)) s₂).symm

include hC' hE' in
/-- **Naturality of `Ȟⁿ(C, C') ≅ Ȟⁿ⁺²(C × D², C × S¹ ∪ C' × D²)`** for maps of pairs
`f : (C, C') → (E, E')`: the isomorphism commutes with `f^*` and `(f × id)^*`. -/
theorem diskEquiv_naturality (n : ℕ) (y : cohomology PUnit.{1} E E' M n) :
    diskEquiv hC' M n ((cohomologyMap .rel M n hf (fun _ _ => rfl) hfC).hom y) =
      (cohomologyMap .rel M (n + 2) (hf.prodMap continuous_id) (fun _ _ => rfl)
        (diskRel_subset hfC)).hom (diskEquiv hE' M n y) := by
  change diskSuspensionEquiv hC' M (n + 1) (segSuspensionEquiv hC' M n
    ((cohomologyMap .rel M n hf (fun _ _ => rfl) hfC).hom y)) = _
  rw [segSuspensionEquiv_naturality hC' hE' M hf hfC,
    diskSuspensionEquiv_naturality hC' hE' M hf hfC]
  rfl

end Naturality

end TopComb.Cech
