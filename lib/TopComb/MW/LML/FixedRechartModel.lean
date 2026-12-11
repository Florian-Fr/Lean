module

public import TopComb.MW.LML.FixedRechartColumn
public import TopComb.Unknot.CubeBridge

@[expose] public section

/-!
# Reparametrizing the two marked meridians of the fixed box

A spare normal coordinate lets the two given disk maps be made concordant
without altering their values on the meridians. Linear changes put this column
back in the fixed-sheet box, where its marked radii are two.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Freudenthal Model SwapModel
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Join the two normalized fiber coordinate groups. -/
def fixedJoin (q β : ℕ) : PLEquiv (Cube q ×ˢ Cube β) (Cube (q+β)) :=
  (plEquivBallProd q β).cast (by rw [closedBall_prod_same]; rfl) rfl

theorem fixedJoin_apply {q β : ℕ} (x : Cube q ×ˢ Cube β) :
    ((fixedJoin q β).toHomeomorph x : V (q+β)) = Fin.append x.val.1 x.val.2 := by
  rw [fixedJoin,PLEquiv.cast_apply]; rfl

/-- The unit disk at zero in the normal coordinate. -/
def meridianPoint {q : ℕ} (β : ℕ) (x : Cube q) : Cube (q+β) :=
  (fixedJoin q β).toHomeomorph ⟨(x.val,0),x.2,mem_closedBall_self zero_le_one⟩

/-- Extend a meridian map by the identity on its normal directions. -/
theorem exists_fullFiber_extension {q β : ℕ} (f : PLEquiv (Cube q) (Cube q)) :
    ∃ F : PLEquiv (Cube (q+β)) (Cube (q+β)), ∀ x : Cube q,
      F.toHomeomorph (meridianPoint β x) = meridianPoint β (f.toHomeomorph x) := by
  obtain ⟨P,hP⟩ := exists_product_map f (PLEquiv.refl (Cube β))
  let j := fixedJoin q β
  refine ⟨(j.symm.trans P).trans j,fun x => ?_⟩
  change j.toHomeomorph (P.toHomeomorph (j.toHomeomorph.symm (j.toHomeomorph _))) = j.toHomeomorph _
  rw [Homeomorph.symm_apply_apply]
  exact congrArg j.toHomeomorph (Subtype.ext (hP _))

/-- A normal-coordinate reflection fixes the meridian pointwise. -/
theorem reflect_meridian {q β : ℕ} (i : Fin β) (x : Cube q) :
    (diskCoordinateReflection (i.natAdd q)).toHomeomorph (meridianPoint β x) = meridianPoint β x := by
  apply Subtype.ext
  rw [diskCoordinateReflection_apply]
  change negCoord (i.natAdd q) ((fixedJoin q β).toHomeomorph _) = (fixedJoin q β).toHomeomorph _
  rw [fixedJoin_apply]
  ext j
  by_cases h : j = i.natAdd q
  · subst j
    simp [negCoord_apply]
  · simp [negCoord_apply,h]

/-- Concordance in the full fibers after a correction invisible along the
entire meridian. -/
theorem exists_meridian_longColumn {q β : ℕ} (hβ : 0 < β)
    (f g : PLEquiv (Cube q) (Cube q)) :
    ∃ H : PLEquiv (longColumn (q+β)) (longColumn (q+β)),
      (∀ x : Cube q, (H.toHomeomorph ⟨((meridianPoint β x).val,-1),(meridianPoint β x).2,by norm_num,by norm_num⟩ :
        V (q+β) × ℝ) = ((meridianPoint β (f.toHomeomorph x)).val,-1)) ∧
      ∀ x : Cube q, (H.toHomeomorph ⟨((meridianPoint β x).val,1),(meridianPoint β x).2,by norm_num,by norm_num⟩ :
        V (q+β) × ℝ) = ((meridianPoint β (g.toHomeomorph x)).val,1) := by
  let i : Fin β := ⟨0,hβ⟩
  obtain ⟨F,hF⟩ := exists_fullFiber_extension (β:=β) f
  obtain ⟨G,hG⟩ := exists_fullFiber_extension (β:=β) g
  obtain ⟨flip,h⟩ := exists_concordant_endpoint_correction (i.natAdd q) (PLEquiv.refl _) F G
  obtain ⟨H,h0,h1⟩ := exists_longColumn h
  refine ⟨H,fun x => ?_,fun x => (h1 _).trans (Prod.ext (congrArg Subtype.val (hG x)) rfl)⟩
  rw [h0]
  congr 1
  cases flip
  · exact congrArg Subtype.val (hF x)
  · change (F.toHomeomorph ((diskCoordinateReflection (i.natAdd q)).toHomeomorph (meridianPoint β x))).val = _
    rw [reflect_meridian,hF]

/-- Write the fixed box as the long column. The horizontal meridian radius is
divided by two and the normal radius stays one. -/
def fixedBoxColumn (q β : ℕ) : PLEquiv (qBox 0 q β) (longColumn (q+β)) := by
  let X := V 1
  let H := V q × V β
  let S := ContinuousLinearMap.snd ℝ X H
  let y := (ContinuousLinearMap.fst ℝ (V q) (V β)).comp S
  let b := (ContinuousLinearMap.snd ℝ (V q) (V β)).comp S
  let t := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 1 => ℝ) 0).comp (ContinuousLinearMap.fst ℝ X H)
  let f := ((appendCLM q β).comp (((1/2:ℝ) • y).prod b)).prod t
  let U := (splitCLM q β).comp (ContinuousLinearMap.fst ℝ (V (q+β)) ℝ)
  let c : ℝ →L[ℝ] V 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  let g := (c.comp (ContinuousLinearMap.snd ℝ (V (q+β)) ℝ)).prod
    (((2:ℝ) • ((ContinuousLinearMap.fst ℝ (V q) (V β)).comp U)).prod ((ContinuousLinearMap.snd ℝ (V q) (V β)).comp U))
  have hf (z : QPoint 0 q β) : f z = (Fin.append ((1/2:ℝ) • z.2.1) z.2.2,z.1 0) := rfl
  have hg (z : V (q+β) × ℝ) : g z = ((fun _ => z.2),(2:ℝ) • (splitCLM q β z.1).1,(splitCLM q β z.1).2) := rfl
  have hhalf (v : V q) : (1/2:ℝ) • (2:ℝ) • v = v := by rw [smul_smul]; norm_num
  have htwo (v : V q) : (2:ℝ) • (1/2:ℝ) • v = v := by rw [smul_smul]; norm_num
  refine PLEquiv.ofInverse f g (isPLOn_continuousAffineMap f.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap g.toContinuousAffineMap _) ?_ ?_ ?_ ?_
  · intro z hz
    rw [hf]
    have hn : ‖(1/2:ℝ) • z.2.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [hz.2.1]
    have hpair : (((1/2:ℝ) • z.2.1),z.2.2) ∈ closedBall (0 : V q × V β) 1 :=
      mem_closedBall_zero_iff.2 (max_le hn hz.2.2)
    exact ⟨(mem_closedBall_append_iff (((1/2:ℝ) • z.2.1),z.2.2)).2 hpair,
      abs_le.1 ((norm_le_pi_norm z.1 0).trans hz.1)⟩
  · intro z hz
    rw [hg]
    have hw : appendCLM q β (splitCLM q β z.1) ∈ Cube (q+β) := (appendCLM_splitCLM z.1).symm ▸ hz.1
    have hn : ‖splitCLM q β z.1‖ ≤ 1 := mem_closedBall_zero_iff.1
      ((mem_closedBall_append_iff (splitCLM q β z.1)).1 hw)
    change ‖fun _ : Fin 1 => z.2‖ ≤ 2 ∧ ‖(2:ℝ) • (splitCLM q β z.1).1‖ ≤ 2 ∧ ‖(splitCLM q β z.1).2‖ ≤ 1
    rw [pi_norm_const,Real.norm_eq_abs,norm_smul,Real.norm_ofNat]
    exact ⟨abs_le.2 hz.2,by linarith [(norm_fst_le (splitCLM q β z.1)).trans hn],(norm_snd_le (splitCLM q β z.1)).trans hn⟩
  · intro z _
    rw [hg,hf]
    let v := (((1/2:ℝ) • z.2.1),z.2.2)
    change ((fun _ => z.1 0),(2:ℝ) • (splitCLM q β (appendCLM q β v)).1,(splitCLM q β (appendCLM q β v)).2) = z
    rw [splitCLM_appendCLM]
    change ((fun _ => z.1 0), (2:ℝ) • (1/2:ℝ) • z.2.1,z.2.2) = z
    rw [htwo]
    exact Prod.ext (funext fun j => congrArg z.1 (Subsingleton.elim (α:=Fin 1) 0 j)) rfl
  · intro z _
    rw [hf,hg]
    change (appendCLM q β ((1/2:ℝ) • (2:ℝ) • (splitCLM q β z.1).1,(splitCLM q β z.1).2),z.2) = z
    rw [hhalf,Prod.eta,appendCLM_splitCLM]

theorem fixedBoxColumn_meridian {q β : ℕ} (b : Bool) (x : Cube q) {hx : (ZeroSphere.pole b,(2:ℝ) • x.val,(0 : V β)) ∈ qBox 0 q β} :
    ((fixedBoxColumn q β).toHomeomorph ⟨(ZeroSphere.pole b,(2:ℝ) • x.val,(0 : V β)),hx⟩ :
      V (q+β) × ℝ) = ((meridianPoint β x).val, (ZeroSphere.pole b) 0) := by
  change (Fin.append ((1/2:ℝ) • (2:ℝ) • x.val) 0,_) = _
  rw [smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
  exact Prod.ext (fixedJoin_apply (q:=q) (β:=β) ⟨(x.val,0),x.2,mem_closedBall_self zero_le_one⟩).symm rfl

/-- An automorphism of the fixed box realizing arbitrary independently
parametrized changes of its two marked meridional disks. -/
theorem exists_fixedBox_endMaps {q β : ℕ} (hβ : 0 < β) (f : Bool → PLEquiv (Cube q) (Cube q)) :
    ∃ E : PLEquiv (qBox 0 q β) (qBox 0 q β), ∀ b (x : Cube q) (hx : (ZeroSphere.pole b,(2:ℝ) • x.val,(0 : V β)) ∈ qBox 0 q β),
      (E.toHomeomorph ⟨_,hx⟩ : QPoint 0 q β) =
      (ZeroSphere.pole b,(2:ℝ) • ((f b).toHomeomorph x).val,(0:V β)) := by
  let j := fixedBoxColumn q β
  obtain ⟨H,h0,h1⟩ := exists_meridian_longColumn hβ (f false) (f true)
  refine ⟨(j.trans H).trans j.symm, fun b x hx => ?_⟩
  let y := (f b).toHomeomorph x
  have hy : (ZeroSphere.pole b,(2:ℝ) • y.val,(0:V β)) ∈ qBox 0 q β := by
    have hl := mem_sphere_zero_iff_norm.1 (ZeroSphere.pole_mem b)
    refine ⟨hl.le.trans (by norm_num),?_,by simp⟩
    rw [norm_smul,Real.norm_ofNat]; linarith [mem_closedBall_zero_iff.1 y.2]
  suffices he : H.toHomeomorph (j.toHomeomorph ⟨_,hx⟩) = j.toHomeomorph ⟨_,hy⟩ by
    exact congrArg Subtype.val (j.toHomeomorph.symm_apply_eq.2 he)
  cases b
  · have h₁ := fixedBoxColumn_meridian false x (hx:=hx)
    have h₂ := fixedBoxColumn_meridian false y (hx:=hy)
    exact Subtype.ext (((congrArg (fun u => (H.toHomeomorph u : V (q+β) × ℝ)) (Subtype.ext h₁)).trans (h0 x)).trans h₂.symm)
  · have h₁ := fixedBoxColumn_meridian true x (hx:=hx)
    have h₂ := fixedBoxColumn_meridian true y (hx:=hy)
    exact Subtype.ext (((congrArg (fun u => (H.toHomeomorph u : V (q+β) × ℝ)) (Subtype.ext h₁)).trans (h1 x)).trans h₂.symm)

end TopComb.MW.LinearFrame.LML
