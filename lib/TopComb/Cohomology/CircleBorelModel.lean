module

public import TopComb.Cohomology.CircleBorel
public import TopComb.TransformationGroups.LashofLog
public import TopComb.TransformationGroups.TwistedBundleNumerable

/-!
# The line of a principal circle bundle

From equivariant charts we construct a complex line and identify its
punctured bundle by polar coordinates. The application uses the diagonal
action on the product with Milnor's countable join.
-/

@[expose] public section

noncomputable section

open TauCeti Bundle Module Set MulAction

namespace TopComb.CircleBorel

section Principal

variable {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
    [MulAction Circle P] {p : P → B} (h : HasEquivariantCharts Circle p)

private def c (i : B) := (h.exists_chart i).choose
private theorem ch (i : B) : (c h i).IsEquivariant := (h.exists_chart i).choose_spec.1
private theorem cm (i : B) : i ∈ (c h i).base := (h.exists_chart i).choose_spec.2

private def sec (b : B) := c h b (1, ⟨b, cm h b⟩)

private theorem psec (b : B) : p (sec h b) = b := (c h b).proj_apply _

private def tr (i j b : B) :=
  (c h j).groupCoord (sec h b) / (c h i).groupCoord (sec h b)

private theorem coord (i : B) (x : P) (hx : p x ∈ (c h i).base) (g : Circle) :
    (c h i).groupCoord (g • x) = g * (c h i).groupCoord x := by
  obtain ⟨⟨k,u⟩,rfl⟩ := (c h i).exists_apply_eq x hx
  rw [← ch h i]
  simp [BundleChart.groupCoord, (c h i).apply_mem]

private theorem changeCoord (i j : B) (x : P) (hi : p x ∈ (c h i).base)
    (hj : p x ∈ (c h j).base) :
    tr h i j (p x) * (c h i).groupCoord x = (c h j).groupCoord x := by
  obtain ⟨g,hg⟩ := h.exists_smul_eq (psec h (p x)).symm
  unfold tr
  rw [← hg, coord h i x hi, coord h j x hj]
  rw [mul_div_mul_left_eq_div, div_mul_cancel]

private theorem continuous_tr (i j : B) :
    ContinuousOn (tr h i j) ((c h i).base ∩ (c h j).base) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := (c h i).base ∩ (c h j).base
  let u : D → P := fun b => c h i (1, ⟨b.1,b.2.1⟩)
  have hu : Continuous u := (c h i).continuous_apply.comp
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))
  have up (b : D) : p (u b) = b.1 := (c h i).proj_apply _
  refine ((c h j).continuousOn_groupCoord.comp_continuous hu
    (fun b => show p (u b) ∈ _ by rw [up]; exact b.2.2)).congr fun b => ?_
  have hi : p (u b) ∈ (c h i).base := by rw [up]; exact b.2.1
  have hj : p (u b) ∈ (c h j).base := by rw [up]; exact b.2.2
  change (c h j).groupCoord (u b) = tr h i j b.1
  rw [← changeCoord h i j _ hi hj, up]
  simp [u, BundleChart.groupCoord, (c h i).apply_mem]

/-- The complex line associated to the standard representation of the circle. -/
private def line : VectorBundleCore ℂ B ℂ B where
  baseSet i := (c h i).base
  isOpen_baseSet i := (c h i).isOpen_base
  indexAt := id
  mem_baseSet_at := cm h
  coordChange i j b := ContinuousLinearMap.mul ℂ ℂ (tr h i j b)
  coordChange_self i b _ z := by change (tr h i i b : ℂ) * z = z; simp [tr]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.mul ℂ ℂ).continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (continuous_tr h i j))
  coordChange_comp i j k b _ z := by
    change (tr h j k b : ℂ) * ((tr h i j b : ℂ) * z) = (tr h i k b : ℂ) * z
    rw [← mul_assoc, ← Circle.coe_mul, show tr h j k b * tr h i j b = tr h i k b by
      unfold tr; rw [div_mul_div_cancel]]

private abbrev Pos := Ioi (0 : ℝ)
private abbrev Star := ↥(zeroSectionCompl ℂ (line h).Fiber)

private def polar (a : P × Pos) : Star h :=
  ⟨⟨p a.1, ((c h (p a.1)).groupCoord a.1 : ℂ) * (a.2.val : ℂ)⟩,
    mem_zeroSectionCompl.mpr (show (_ : ℂ) ≠ 0 from mul_ne_zero (Circle.coe_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt a.2.property)))⟩

private theorem changeVal (i : B) (a : P × Pos) (ha : p a.1 ∈ (c h i).base) :
    ((line h).localTriv i (polar h a).1).2 =
      ((c h i).groupCoord a.1 : ℂ) * (a.2.val : ℂ) := by
  change (tr h (p a.1) i (p a.1) : ℂ) * ((_ : ℂ) * _) = _
  rw [← mul_assoc, ← Circle.coe_mul, changeCoord h _ i _ (cm h _) ha]

private theorem continuous_polar : Continuous (polar h) := by
  apply Continuous.subtype_mk
  apply continuous_of_forall_isOpen
  intro a
  let i := p a.1
  let D := {z : P × Pos | p z.1 ∈ (c h i).base}
  refine ⟨D, (c h i).isOpen_base.preimage (h.continuous_proj.comp continuous_fst), cm h i, ?_⟩
  let f : D → B × ℂ := fun z => (p z.1.1, ((c h i).groupCoord z.1.1 : ℂ) * (z.1.2.val : ℂ))
  have hf : Continuous f := (h.continuous_proj.comp continuous_subtype_val.fst).prodMk
    ((continuous_subtype_val.comp ((c h i).continuousOn_groupCoord.comp_continuous
      continuous_subtype_val.fst (fun z => z.2))).mul
        (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_subtype_val.snd)))
  refine (((line h).localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    hf (fun z => ((line h).mem_localTriv_target i (f z)).mpr z.2)).congr fun z => ?_
  change ((line h).localTriv i).toOpenPartialHomeomorph.symm (f z) = (polar h z.val).val
  have he : f z = (line h).localTriv i (polar h z.val).val := Prod.ext rfl (changeVal h i _ z.2).symm
  rw [he]
  exact ((line h).localTriv i).toOpenPartialHomeomorph.left_inv z.2

private def phase (v : ℂ) (hv : v ≠ 0) : Circle :=
  ⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hv)])⟩

private theorem recover (v : ℂ) (hv : v ≠ 0) :
    (phase v hv : ℂ) * (‖v‖ : ℂ) = v :=
  div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))

private theorem polar_surj : Function.Surjective (polar h) := by
  intro v
  let b := v.val.proj
  let z : ℂ := v.val.snd
  have hz : z ≠ 0 := mem_zeroSectionCompl.mp v.property
  let u := phase z hz
  let x := c h b (u, ⟨b, cm h b⟩)
  let t : Pos := ⟨‖z‖, norm_pos_iff.mpr hz⟩
  have hx : p x = b := (c h b).proj_apply _
  refine ⟨(x, t), Subtype.ext ?_⟩
  apply ((line h).localTriv b).toOpenPartialHomeomorph.injOn
  · exact show p x ∈ (c h b).base from hx.symm ▸ cm h b
  · exact cm h b
  change (line h).localTriv b (polar h (x,t)).val = (line h).localTriv b v.val
  refine Prod.ext hx ?_
  rw [changeVal h b (x,t) ((c h b).apply_mem _)]
  have hu : (c h b).groupCoord x = u := by simp [x, BundleChart.groupCoord, (c h b).apply_mem]
  change ((c h b).groupCoord x : ℂ) * (‖z‖ : ℂ) = (tr h b b b : ℂ) * z
  rw [hu, show tr h b b b = 1 by simp [tr], Circle.coe_one, one_mul]
  exact recover z hz

private theorem norm_polar (u : Circle) (r : Pos) :
    ‖(u : ℂ) * (r.val : ℂ)‖ = r.val := by
  rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property]

private theorem polar_inj : Function.Injective (polar h) := by
  rintro ⟨x,r⟩ ⟨y,s⟩ e
  have hp : p x = p y := congrArg (fun v : Star h => v.val.proj) e
  have ey : p y ∈ (c h (p x)).base := hp ▸ cm h _
  have he := congrArg (fun v : Star h => ((line h).localTriv (p x) v.val).2) e
  change ((line h).localTriv (p x) (polar h (x,r)).val).2 = ((line h).localTriv (p x) (polar h (y,s)).val).2 at he
  rw [changeVal h (p x) (x,r) (cm h _), changeVal h (p x) (y,s) ey] at he
  have hrs := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_polar _ r, norm_polar _ s] at hrs
  have : r = s := Subtype.ext hrs
  subst s
  have hc : (c h (p x)).groupCoord x = (c h (p x)).groupCoord y :=
    Subtype.ext (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt r.property)) he)
  obtain ⟨g, rfl⟩ := h.exists_smul_eq hp
  rw [coord h _ x (cm h _)] at hc
  obtain rfl : g = 1 := mul_right_cancel (hc.symm.trans (one_mul _).symm)
  rw [one_smul]

private def eqv := Equiv.ofBijective (polar h) ⟨polar_inj h, polar_surj h⟩

private theorem continuous_inv : Continuous (eqv h).symm := by
  apply continuous_of_forall_isOpen
  intro v
  let i := v.val.proj
  let D := {z : Star h | z.val.proj ∈ (c h i).base}
  have hc : Continuous fun z : Star h => z.val.proj :=
    (FiberBundle.continuous_proj ℂ (line h).Fiber).comp continuous_subtype_val
  refine ⟨D, (c h i).isOpen_base.preimage hc, cm h i, ?_⟩
  let f : D → ℂ := fun z => ((line h).localTriv i z.val.val).2
  have hf : Continuous f :=
    (((line h).localTriv i).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.2)).snd
  have hn (z : D) : f z ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _)
    (show (z.val.val.snd : ℂ) ≠ 0 from mem_zeroSectionCompl.mp z.val.2)
  let a : D → (c h i).base := fun z => ⟨z.val.val.proj,z.2⟩
  let w : D → Circle := fun z => phase (f z) (hn z)
  let r : D → Pos := fun z => ⟨‖f z‖, norm_pos_iff.mpr (hn z)⟩
  have hw : Continuous w :=
    (hf.div (Complex.continuous_ofReal.comp hf.norm) (fun z =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn z)))).subtype_mk _
  have ha : Continuous a := (hc.comp continuous_subtype_val).subtype_mk _
  have hr : Continuous r := hf.norm.subtype_mk _
  refine (((c h i).continuous_apply.comp (hw.prodMk ha)).prodMk hr).congr fun z => ?_
  apply (eqv h).eq_symm_apply.mpr
  let x := c h i (w z, a z)
  have hp : p x = z.val.val.proj := (c h i).proj_apply _
  change polar h (x,r z) = z.val
  apply Subtype.ext
  apply ((line h).localTriv i).toOpenPartialHomeomorph.injOn
  · exact (c h i).apply_mem (w z,a z)
  · exact z.2
  change (line h).localTriv i (polar h (x,r z)).val = (line h).localTriv i z.val.val
  refine Prod.ext hp ?_
  rw [changeVal h i _ ((c h i).apply_mem _)]
  have hu : (c h i).groupCoord x = w z := by simp [x, BundleChart.groupCoord, (c h i).apply_mem]
  change ((c h i).groupCoord x : ℂ) * (‖f z‖ : ℂ) = f z
  rw [hu]
  exact recover (f z) (hn z)

variable {k X : Type} [Field k] [TopologicalSpace X]

include h in
/-- A principal circle bundle satisfies the Gysin bound, with no assumptions
on the base or on orientability. -/
theorem dimension_principal (a : ContinuousMap.HomotopyEquiv P X)
    (hX : ∀ i, FiniteDimensional k (H k X i)) (n : ℕ) :
    FiniteDimensional k (H k B n) ∧ finrank k (H k B n) ≤ paritySum k X n := by
  let e : P × Pos ≃ₜ Star h :=
    { toEquiv := eqv h, continuous_toFun := continuous_polar h, continuous_invFun := continuous_inv h }
  have : ContractibleSpace Pos := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, one_pos⟩
  let b := e.symm.toHomotopyEquiv.trans (ContinuousMap.HomotopyEquiv.prodContractible P Pos)
  exact dimension_line (line h).Fiber (b.trans a) hX n

end Principal

/-- The Borel space for a circle action using Milnor's countable join. -/
abbrev Base (X : Type) [MulAction Circle X] :=
  orbitRel.Quotient Circle (MilnorJoin Circle × X)

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- Milnor's labels give principal circle charts on the Borel projection. -/
theorem principal : HasEquivariantCharts Circle
    (Quotient.mk (orbitRel Circle (MilnorJoin Circle × X))) := by
  apply hasEquivariantCharts_of_local_maps
  intro z
  obtain ⟨n, hn⟩ := z.1.exists_pos
  let U := {w : MilnorJoin Circle × X | 0 < w.1.weight n}
  refine ⟨U, isOpen_lt continuous_const ((MilnorJoin.continuous_weight n).comp continuous_fst),
    hn, fun _ _ hw => hw, ⟨fun w => w.val.1.label n w.2, ?_⟩, fun _ _ _ => rfl⟩
  exact (MilnorJoin.continuous_label n).comp (f := fun w : U => ⟨w.val.1, w.2⟩)
    (continuous_subtype_val.fst.subtype_mk _)

/-- **tom Dieck III(4.18)** for single spaces, over any field. -/
theorem dimension_borel {k : Type} [Field k] (hX : ∀ i, FiniteDimensional k (H k X i)) (n : ℕ) :
    FiniteDimensional k (H k (Base X) n) ∧ finrank k (H k (Base X) n) ≤ paritySum k X n := by
  have := Lashof.contractible Circle
  let a := (Homeomorph.prodComm (MilnorJoin Circle) X).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible X (MilnorJoin Circle))
  exact dimension_principal principal a hX n

end TopComb.CircleBorel
