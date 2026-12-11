module

public import TopComb.MW.LML.FixedFaceColumn
public import TopComb.MW.LML.FixedSplitModel

@[expose] public section

/-! # Adjusting the gluing-face parametrization while fixing the right meridian -/

noncomputable section
open Set Metric TauCeti TopComb.Freudenthal

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ
variable {q β : ℕ} {r : ℝ}

abbrev centralFace (q β : ℕ) (r : ℝ) : Set (QPoint 0 q β) :=
  {0} ×ˢ (closedBall 0 r ×ˢ Cube β)

private def halfMap (q β : ℕ) (r : ℝ) (u : V (q+β) × ℝ) : QPoint 0 q β :=
  ((fun _ => (u.2+1)/2), r • (splitCLM q β u.1).1, (splitCLM q β u.1).2)

private theorem halfMap_pl : TauCeti.IsPLOn (halfMap q β r) (halfColumn (q+β)) := by
  let U := (splitCLM q β).comp (ContinuousLinearMap.fst ℝ (V (q+β)) ℝ)
  let t := (ContinuousLinearMap.snd ℝ (V (q+β)) ℝ).toContinuousAffineMap
  let c : ℝ →L[ℝ] V 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let s := ((1/2:ℝ) • (t + ContinuousAffineMap.const ℝ _ 1))
  let a := (c.toContinuousAffineMap.comp s).prod
    ((((r • (ContinuousLinearMap.fst ℝ (V q) (V β))).comp U).toContinuousAffineMap).prod
      (((ContinuousLinearMap.snd ℝ (V q) (V β)).comp U).toContinuousAffineMap))
  apply (isPLOn_continuousAffineMap a _).congr
  intro z _
  refine Prod.ext (funext fun i => ?_) ?_
  · change (z.2+1)/2 = 1/2*(z.2+1)
    ring
  · rfl

private theorem halfMap_inj (hr : 0 < r) : Function.Injective (halfMap q β r) := by
  intro u v he
  have hy : r • (splitCLM q β u.1).1 = r • (splitCLM q β v.1).1 := congrArg (fun z : QPoint 0 q β => z.2.1) he
  have hw : splitCLM q β u.1 = splitCLM q β v.1 := Prod.ext (smul_right_injective _ hr.ne' hy)
    (congrArg (fun z : QPoint 0 q β => z.2.2) he)
  have hz : (u.2+1)/2 = (v.2+1)/2 := congrArg (fun z : QPoint 0 q β => z.1 0) he
  exact Prod.ext (by simpa only [appendCLM_splitCLM] using congrArg (appendCLM q β) hw) (by linarith)

private theorem halfMap_image (hr : 0 < r) :
    halfMap q β r '' halfColumn (q+β) = modelSplitHalf q β r true := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hw : appendCLM q β (splitCLM q β u.1) ∈ Cube (q+β) := (appendCLM_splitCLM u.1).symm ▸ hu.1
    have hb := (mem_closedBall_append_iff (splitCLM q β u.1)).1 hw
    have hn := mem_closedBall_zero_iff.1 hb
    have ht : u.2 ∈ Icc (-1:ℝ) 3 := hu.2
    refine ⟨?_,mem_closedBall_zero_iff.2 ?_,mem_closedBall_zero_iff.2 ((norm_snd_le (splitCLM q β u.1)).trans hn)⟩
    · rw [mem_closedBall,dist_eq_norm]
      change ‖(fun _ : Fin 1 => (u.2+1)/2 - 1)‖ ≤ 1
      rw [pi_norm_const,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [ht.1,ht.2]
    · change ‖r • (splitCLM q β u.1).1‖ ≤ r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hn) hr.le
  · intro hz
    have ht := (norm_le_pi_norm (z.1-ZeroSphere.pole true) 0).trans
      (show ‖z.1-ZeroSphere.pole true‖ ≤ 1 by rw [← dist_eq_norm]; exact hz.1)
    change ‖z.1 0-1‖ ≤ 1 at ht
    rw [Real.norm_eq_abs,abs_le] at ht
    let w := (r⁻¹ • z.2.1,z.2.2)
    have hfirst : ‖r⁻¹ • z.2.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hr),inv_mul_le_iff₀ hr]
      simpa using mem_closedBall_zero_iff.1 hz.2.1
    have hw : appendCLM q β w ∈ Cube (q+β) := (mem_closedBall_append_iff w).2
      (mem_closedBall_zero_iff.2 (max_le hfirst (mem_closedBall_zero_iff.1 hz.2.2)))
    refine ⟨(appendCLM q β w,2*z.1 0-1),⟨hw,by constructor <;> linarith [ht.1,ht.2]⟩,?_⟩
    rw [halfMap,splitCLM_appendCLM]
    exact Prod.ext (funext fun i => by rw [Subsingleton.elim (α:=Fin 1) i 0]; change (2*z.1 0-1+1)/2 = z.1 0; ring) (Prod.ext (smul_inv_smul₀ hr.ne' _) rfl)

/-- Coordinates on the right half, with the dividing face at normalized height minus one. -/
private def halfToModel (q β : ℕ) {r : ℝ} (hr : 0 < r) :
    PLEquiv (halfColumn (q+β)) (modelSplitHalf q β r true) :=
  PLEquiv.ofInjOn' (UKCollar.isCompactPolyhedron_prod (isCell_closedBall _).isCompactPolyhedron
    (UKCollar.isCompactPolyhedron_Icc _ _)) halfMap_pl (halfMap_inj hr).injOn (halfMap_image hr)

private theorem halfToModel_apply (hr : 0 < r) (u : halfColumn (q+β)) :
    ((halfToModel q β hr).toHomeomorph u : QPoint 0 q β) = halfMap q β r u :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

private def bottomPoint {n : ℕ} (x : Cube n) : halfColumn n :=
  ⟨(x.val,-1),x.2,by norm_num,by norm_num⟩

private def bottomChart (q β : ℕ) {r : ℝ} (hr : 0 < r) :
    PLEquiv (Cube (q+β)) (centralFace q β r) := by
  let f (x : V (q+β)) := halfMap q β r (x,-1)
  have hmem (x : Cube (q+β)) : f x ∈ centralFace q β r := by
    have hh := ((halfToModel q β hr).toHomeomorph (bottomPoint x)).2
    rw [show ((halfToModel q β hr).toHomeomorph (bottomPoint x)).val = f x from halfToModel_apply _ _] at hh
    exact ⟨by change (fun _ : Fin 1 => ((-1:ℝ)+1)/2) = 0; funext i; norm_num,hh.2⟩
  exact PLEquiv.ofInjOn' (isCell_closedBall _).isCompactPolyhedron
    (halfMap_pl.comp ((isPLOn_id _).prodMk (Cap.isPLOn_const (-1:ℝ) _))
      (fun x hx => (bottomPoint ⟨x,hx⟩).2)) (fun _ _ _ _ h => congrArg Prod.fst (halfMap_inj hr h)) (by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hmem ⟨x,hx⟩
      · intro hz
        have hz₀ : z.1 = 0 := hz.1
        have hF : z ∈ modelSplitHalf q β r false ∩ modelSplitHalf q β r true := by rw [modelSplitHalf_inter]; exact hz
        have hH := hF.2
        obtain ⟨u,hu,he⟩ := (halfMap_image hr).ge hH
        have ht := congrArg (fun t : QPoint 0 q β => t.1 0) he
        change (u.2+1)/2 = z.1 0 at ht
        rw [hz₀] at ht
        have hs : u.2 = -1 := by change (u.2+1)/2 = 0 at ht; linarith
        have huval : (u.1,(-1:ℝ)) = u := Prod.ext rfl hs.symm
        exact ⟨u.1,hu.1,(congrArg (halfMap q β r) huval).trans he⟩)

private theorem bottomChart_apply (hr : 0 < r) (x : Cube (q+β)) :
    ((bottomChart q β hr).toHomeomorph x : QPoint 0 q β) = halfMap q β r (x.val,-1) :=
  PLEquiv.ofInjOn'_apply _ _ _ _ _

/-- Every prescribed face automorphism extends across the right half while fixing
each point of its prescribed meridian at the middle longitudinal level. -/
theorem exists_modelHalf_faceMap {q β : ℕ} (hβ : 0 < β) {r : ℝ} (hr : 0 < r)
    (f : PLEquiv (centralFace q β r) (centralFace q β r)) :
    ∃ G : PLEquiv (modelSplitHalf q β r true) (modelSplitHalf q β r true),
      (∀ z : centralFace q β r, ∀ hz : z.val ∈ modelSplitHalf q β r true,
        (G.toHomeomorph ⟨z.val,hz⟩ : QPoint 0 q β) = f.toHomeomorph z) ∧
      ∀ y : Cube q, ∀ hy : (ZeroSphere.pole true,r • y.val,(0 : V β)) ∈ modelSplitHalf q β r true,
        (G.toHomeomorph ⟨_,hy⟩ : QPoint 0 q β) = (ZeroSphere.pole true,r • y.val,0) := by
  let C := halfToModel q β hr
  let F := bottomChart q β hr
  let a := (F.trans f).trans F.symm
  obtain ⟨H,hf,hm⟩ := exists_halfColumn_faceMap hβ a
  let G := (C.symm.trans H).trans C
  have hex (x x' : halfColumn (q+β)) (hx : H.toHomeomorph x = x') :
      G.toHomeomorph (C.toHomeomorph x) = C.toHomeomorph x' := by
    change C.toHomeomorph (H.toHomeomorph (C.toHomeomorph.symm (C.toHomeomorph x))) = _
    rw [Homeomorph.symm_apply_apply,hx]
  have bottom (x : Cube (q+β)) : (C.toHomeomorph (bottomPoint x) : QPoint 0 q β) = (F.toHomeomorph x).val :=
    (halfToModel_apply hr _).trans (bottomChart_apply hr x).symm
  refine ⟨G,?_,?_⟩
  · intro z hz
    let x := F.toHomeomorph.symm z
    have v₀ : C.toHomeomorph (bottomPoint x) = ⟨z.val,hz⟩ := Subtype.ext ((bottom x).trans
      (congrArg Subtype.val (F.toHomeomorph.apply_symm_apply z)))
    have v₁ := bottom (a.toHomeomorph x)
    have hv : F.toHomeomorph (a.toHomeomorph x) = f.toHomeomorph z := by
      change F.toHomeomorph (F.toHomeomorph.symm (f.toHomeomorph (F.toHomeomorph (F.toHomeomorph.symm z)))) = _
      rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    rw [← v₀]
    exact (congrArg Subtype.val (hex (bottomPoint x) (bottomPoint (a.toHomeomorph x)) (Subtype.ext (hf x)))).trans
      (v₁.trans (congrArg Subtype.val hv))
  · intro y hy
    let u : halfColumn (q+β) := ⟨((meridianPoint β y).val,1),(meridianPoint β y).2,by norm_num,by norm_num⟩
    have hx : C.toHomeomorph u = ⟨_,hy⟩ := by
      apply Subtype.ext
      rw [halfToModel_apply]
      change ((fun _ : Fin 1 => ((1:ℝ)+1)/2),r • (splitCLM q β (meridianPoint β y).val).1,
        (splitCLM q β (meridianPoint β y).val).2) = _
      rw [show (meridianPoint β y).val = appendCLM q β (y.val,0) from fixedJoin_apply _,splitCLM_appendCLM]
      refine Prod.ext (funext fun i => ?_) rfl
      change ((1:ℝ)+1)/2 = 1
      norm_num
    rw [← hx,hex u u (Subtype.ext (hm y))]
    exact congrArg Subtype.val hx

end TopComb.MW.LinearFrame.LML
