module

public import TopComb.TransformationGroups.HalfTurnClassify
public import TopComb.TransformationGroups.SpaceOverParts

/-!
# `O(n)`-spaces over `D²` glued from two copies of `S^{n-1} × Dⁿ`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.7.4
(pp. 264–265): an `O(n)`-space `W` over `D²` with orbit types `O(n - 1)` over the boundary circle
and `O(n - 2)` over the interior is obtained from its parts over the two halves `D²₊`, `D²₋` of
`D²`. If each part is equivalent, over the half disk, to `S^{n-1} × Dⁿ` over `D²₊`, then `W` is
equivalent to `W(φ)` for the self-equivalence `φ` of the torus `S^{n-1} × S^{n-1}` over `I`
comparing the two identifications over the diameter (`TopComb.exists_halfTurnSpaceOver_equivalent`),
and hence to one of the spaces `Σ_k^{2n-1}` (`TopComb.exists_sigmaSpaceOver_equivalent`).

The half disks are identified with the cross-section coordinates `D²₊` of `S^{n-1} × Dⁿ` by
`z ↦ Re z ± √(1 - |z|²) i`, which carries the diameter of `D²₊` to the boundary circle of `D²`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

variable {n : ℕ}

/-- The closed upper half `{Im z ≥ 0}` of `D²`. -/
def upperHalfDisk : Set (closedBall (0 : ℂ) 1) := {x | 0 ≤ (x : ℂ).im}

/-- The closed lower half `{Im z ≤ 0}` of `D²`. -/
def lowerHalfDisk : Set (closedBall (0 : ℂ) 1) := {x | (x : ℂ).im ≤ 0}

theorem isClosed_upperHalfDisk : IsClosed upperHalfDisk :=
  isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)

theorem isClosed_lowerHalfDisk : IsClosed lowerHalfDisk :=
  isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const

theorem upperHalfDisk_union_lowerHalfDisk : upperHalfDisk ∪ lowerHalfDisk = univ :=
  eq_univ_of_forall fun x => le_total 0 (x : ℂ).im |>.imp id id

theorem norm_eq_one_of_sqrt_eq_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (h : √(1 - ‖z‖ ^ 2) = 0) :
    ‖z‖ = 1 := by
  have h1 := Real.sqrt_eq_zero'.1 h
  nlinarith [norm_nonneg z]

theorem sqrt_eq_zero_of_mem_sigmaTorus {p : SigmaPiece n} (hp : p ∈ sigmaTorus n) :
    √(1 - ‖p.halfDiskCoord‖ ^ 2) = 0 := by
  rw [(SigmaPiece.mem_sigmaTorus_iff p).1 hp, one_pow, sub_self, Real.sqrt_zero]

theorem mem_sigmaTorus_of_sqrt_eq_zero {p : SigmaPiece n}
    (h : √(1 - ‖p.halfDiskCoord‖ ^ 2) = 0) : p ∈ sigmaTorus n :=
  (SigmaPiece.mem_sigmaTorus_iff p).2 (norm_eq_one_of_sqrt_eq_zero p.halfDiskCoord_mem.1 h)

variable {W : Type*} [TopologicalSpace W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  {s : SpaceOver (diskOrbitStructure n) W}
  (eu : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaPiece n) (s.part upperHalfDisk))
  (heu : ∀ p, (s.proj (eu p : W) : ℂ) = halfDiskUpper p.halfDiskCoord)
  (el : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaPiece n) (s.part lowerHalfDisk))
  (hel : ∀ p, (s.proj (el p : W) : ℂ) = halfDiskLower p.halfDiskCoord)

namespace HalfTurnGlue

include hel in
theorem mem_upper_el (a : SigmaTorus n) : (el a.val : W) ∈ s.part upperHalfDisk := by
  change 0 ≤ ((s.proj (el a.val : W)) : ℂ).im
  rw [hel, halfDiskLower_im, sqrt_eq_zero_of_mem_sigmaTorus a.val_mem, neg_zero]

include heu in
theorem mem_lower_eu (a : SigmaTorus n) : (eu a.val : W) ∈ s.part lowerHalfDisk := by
  change ((s.proj (eu a.val : W)) : ℂ).im ≤ 0
  rw [heu, halfDiskUpper_im, sqrt_eq_zero_of_mem_sigmaTorus a.val_mem]

include heu in
theorem mem_sigmaTorus_eu_symm (w : s.part upperHalfDisk) (hw : (s.proj (w : W) : ℂ).im = 0) :
    eu.symm w ∈ sigmaTorus n := by
  refine mem_sigmaTorus_of_sqrt_eq_zero ?_
  rw [← halfDiskUpper_im, ← heu, eu.apply_symm_apply, hw]

include hel in
theorem mem_sigmaTorus_el_symm (w : s.part lowerHalfDisk) (hw : (s.proj (w : W) : ℂ).im = 0) :
    el.symm w ∈ sigmaTorus n := by
  refine mem_sigmaTorus_of_sqrt_eq_zero ?_
  rw [← neg_eq_zero, ← halfDiskLower_im, ← hel, el.apply_symm_apply, hw]

include hel in
theorem im_proj_el (a : SigmaTorus n) : (s.proj (el a.val : W) : ℂ).im = 0 := by
  rw [hel, halfDiskLower_im, sqrt_eq_zero_of_mem_sigmaTorus a.val_mem, neg_zero]

include heu in
theorem im_proj_eu (a : SigmaTorus n) : (s.proj (eu a.val : W) : ℂ).im = 0 := by
  rw [heu, halfDiskUpper_im, sqrt_eq_zero_of_mem_sigmaTorus a.val_mem]

/-- The comparison `a ↦ e₊⁻¹ e₋(a)` of the two identifications over the diameter. -/
def gluingFun (a : SigmaTorus n) : SigmaTorus n :=
  SigmaTorus.ofMem (eu.symm ⟨el a.val, mem_upper_el el hel a⟩)
    (mem_sigmaTorus_eu_symm eu heu _ (im_proj_el el hel a))

/-- The inverse comparison `b ↦ e₋⁻¹ e₊(b)`. -/
def gluingInv (b : SigmaTorus n) : SigmaTorus n :=
  SigmaTorus.ofMem (el.symm ⟨eu b.val, mem_lower_eu eu heu b⟩)
    (mem_sigmaTorus_el_symm el hel _ (im_proj_eu eu heu b))

theorem gluingFun_val (a : SigmaTorus n) :
    (gluingFun eu heu el hel a).val = eu.symm ⟨el a.val, mem_upper_el el hel a⟩ :=
  rfl

theorem continuous_gluingFun : Continuous (gluingFun eu heu el hel) := by
  refine Continuous.subtype_mk (eu.symm.continuous.comp ?_) _
  exact (continuous_subtype_val.comp (el.continuous.comp SigmaTorus.continuous_val)).subtype_mk _

theorem continuous_gluingInv : Continuous (gluingInv eu heu el hel) := by
  refine Continuous.subtype_mk (el.symm.continuous.comp ?_) _
  exact (continuous_subtype_val.comp (eu.continuous.comp SigmaTorus.continuous_val)).subtype_mk _

theorem gluingInv_gluingFun (a : SigmaTorus n) :
    gluingInv eu heu el hel (gluingFun eu heu el hel a) = a := by
  refine SigmaTorus.val_injective ?_
  change el.symm ⟨(eu (eu.symm ⟨el a.val, _⟩) : W), _⟩ = a.val
  simp only [eu.apply_symm_apply]
  exact el.symm_apply_apply _

theorem gluingFun_gluingInv (b : SigmaTorus n) :
    gluingFun eu heu el hel (gluingInv eu heu el hel b) = b := by
  refine SigmaTorus.val_injective ?_
  change eu.symm ⟨(el (el.symm ⟨eu b.val, _⟩) : W), _⟩ = b.val
  simp only [el.apply_symm_apply]
  exact eu.symm_apply_apply _

/-- The comparison of the identifications over the diameter, a homeomorphism of the torus. -/
def gluingHomeomorph : SigmaTorus n ≃ₜ SigmaTorus n where
  toFun := gluingFun eu heu el hel
  invFun := gluingInv eu heu el hel
  left_inv := gluingInv_gluingFun eu heu el hel
  right_inv := gluingFun_gluingInv eu heu el hel
  continuous_toFun := continuous_gluingFun eu heu el hel
  continuous_invFun := continuous_gluingInv eu heu el hel

theorem gluingFun_smul (A : orthogonalGroup (Fin n) ℝ) (a : SigmaTorus n) :
    gluingFun eu heu el hel (A • a) = A • gluingFun eu heu el hel a := by
  refine SigmaTorus.val_injective ?_
  rw [SigmaTorus.val_smul, gluingFun_val, gluingFun_val, ← eu.symm.map_smul]
  congr 1
  refine Subtype.ext ?_
  change (el (A • a).val : W) = A • (el a.val : W)
  rw [SigmaTorus.val_smul, el.map_smul]
  rfl

theorem inner_gluingFun (a : SigmaTorus n) : (gluingFun eu heu el hel a).inner = a.inner := by
  have h := congrArg Complex.re (heu (gluingFun eu heu el hel a).val)
  rw [gluingFun_val, eu.apply_symm_apply] at h
  change (s.proj (el a.val : W) : ℂ).re = _ at h
  rw [hel] at h
  simp only [halfDiskLower, halfDiskUpper, SigmaPiece.halfDiskCoord_re] at h
  exact h.symm

theorem gluingHomeomorph_mem : gluingHomeomorph eu heu el hel ∈ halfTurnGroup n :=
  mem_halfTurnGroup.2 ⟨gluingFun_smul eu heu el hel, inner_gluingFun eu heu el hel⟩

/-- **The gluing map** of `W`, a self-equivalence of the torus over `I`. -/
def gluing : halfTurnGroup n := ⟨gluingHomeomorph eu heu el hel, gluingHomeomorph_mem eu heu el hel⟩

theorem gluing_apply_val (a : SigmaTorus n) :
    (((gluing eu heu el hel : halfTurnGroup n) : SigmaTorus n ≃ₜ SigmaTorus n) a).val =
      eu.symm ⟨el a.val, mem_upper_el el hel a⟩ :=
  rfl

end HalfTurnGlue

open HalfTurnGlue in
include eu heu el hel in
/-- **An `O(n)`-space over `D²` made of two copies of `S^{n-1} × Dⁿ` is some `W(φ)`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.7.4 (pp. 264–265)): if the parts of
`W` over the two halves of `D²` are equivalent to `S^{n-1} × Dⁿ` over `D²₊`, then `W` is
equivalent over `D²` to `W(φ)`, `φ` the comparison of the two identifications over the
diameter. -/
theorem exists_halfTurnSpaceOver_equivalent [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    [T2Space W] (hn : 2 ≤ n) :
    ∃ φ : halfTurnGroup n, (halfTurnSpaceOver hn φ).Equivalent s := by
  refine ⟨gluing eu heu el hel, SpaceOver.Equivalent.symm ?_⟩
  set φ := gluing eu heu el hel
  let f₁ : EquivariantMap (orthogonalGroup (Fin n) ℝ) (s.part upperHalfDisk) (HalfTurnSpace φ) :=
    ⟨⟨fun w => HalfTurnSpace.inr (eu.symm w),
      HalfTurnSpace.continuous_inr.comp eu.symm.continuous⟩, fun A w => by
        change HalfTurnSpace.inr (eu.symm (A • w)) = A • HalfTurnSpace.inr (eu.symm w)
        rw [eu.symm.map_smul, HalfTurnSpace.smul_inr]⟩
  let f₂ : EquivariantMap (orthogonalGroup (Fin n) ℝ) (s.part lowerHalfDisk) (HalfTurnSpace φ) :=
    ⟨⟨fun w => HalfTurnSpace.inl (el.symm w),
      HalfTurnSpace.continuous_inl.comp el.symm.continuous⟩, fun A w => by
        change HalfTurnSpace.inl (el.symm (A • w)) = A • HalfTurnSpace.inl (el.symm w)
        rw [el.symm.map_smul, HalfTurnSpace.smul_inl]⟩
  refine SpaceOver.equivalent_of_closed_cover s (halfTurnSpaceOver hn φ) isClosed_upperHalfDisk
    isClosed_lowerHalfDisk upperHalfDisk_union_lowerHalfDisk f₁ f₂ (fun w => ?_) (fun w => ?_)
    fun w h₁ h₂ => ?_
  · refine Subtype.ext ?_
    change HalfTurnSpace.diskCoord φ (HalfTurnSpace.inr (eu.symm w)) = _
    rw [HalfTurnSpace.diskCoord_inr, ← heu, eu.apply_symm_apply]
  · refine Subtype.ext ?_
    change HalfTurnSpace.diskCoord φ (HalfTurnSpace.inl (el.symm w)) = _
    rw [HalfTurnSpace.diskCoord_inl, ← hel, el.apply_symm_apply]
  · change HalfTurnSpace.inr (eu.symm ⟨w, h₁⟩) = HalfTurnSpace.inl (el.symm ⟨w, h₂⟩)
    have him : (s.proj w : ℂ).im = 0 := le_antisymm h₂ h₁
    have hp := mem_sigmaTorus_el_symm el hel ⟨w, h₂⟩ him
    have key := HalfTurnSpace.inl_torus (φ := φ) (SigmaTorus.ofMem _ hp)
    rw [SigmaTorus.val_ofMem] at key
    rw [key, gluing_apply_val]
    congr 2
    refine Subtype.ext ?_
    change w = (el (el.symm ⟨w, h₂⟩) : W)
    rw [el.apply_symm_apply]

include eu heu el hel in
/-- **An `O(n)`-space over `D²` made of two copies of `S^{n-1} × Dⁿ` is some `Σ_k^{2n-1}`,
`k ≥ 0`**
(Bredon, *Introduction to Compact Transformation Groups*, Example V.7.4 (p. 265)). -/
theorem exists_sigmaSpaceOver_equivalent [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    [T2Space W] (hn : 2 ≤ n) :
    ∃ k : ℕ, (sigmaSpaceOver hn k).Equivalent s := by
  obtain ⟨φ, hφ⟩ := exists_halfTurnSpaceOver_equivalent eu heu el hel hn
  exact ⟨_, (halfTurnSpaceOver_equivalent_sigmaSpaceOver hn φ).symm.trans hφ⟩

end TopComb
