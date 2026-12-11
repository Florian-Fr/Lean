module

public import TopComb.MW.LML.CubeShell
public import TopComb.MW.LML.BlockHorn

@[expose] public section

/-! # Extending the fixed-sheet box across the outer angular collar -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

private def outerShell (n : ℕ) : Set (V n) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

private def doubleShell (n : ℕ) : PLEquiv (cubeShell n (1/2)) (outerShell n) := by
  let f := (2:ℝ) • ContinuousLinearMap.id ℝ (V n)
  let g := (1/2:ℝ) • ContinuousLinearMap.id ℝ (V n)
  refine PLEquiv.ofInverse f g (isPLOn_continuousAffineMap f.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap g.toContinuousAffineMap _) ?_ ?_ ?_ ?_
  · intro x hx
    change 1 ≤ ‖(2:ℝ) • x‖ ∧ ‖(2:ℝ) • x‖ ≤ 2
    rw [norm_smul,Real.norm_ofNat]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro x hx
    change 1/2 ≤ ‖(1/2:ℝ) • x‖ ∧ ‖(1/2:ℝ) • x‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro x _
    change (1/2:ℝ) • (2:ℝ) • x = x
    rw [smul_smul];norm_num
  · intro x _
    change (2:ℝ) • (1/2:ℝ) • x = x
    rw [smul_smul];norm_num

private theorem outerShell_poly (n : ℕ) : IsCompactPolyhedron (outerShell n) := by
  have h := (isCell_closedBall_zero (q:=n) 2).isCompactPolyhedron.inter_preimage
    (isPLOn_norm _) (isCompactPolyhedron_Icc 1 2)
  have eq : (closedBall (0:V n) 2 ∩ (fun x => ‖x‖) ⁻¹' Icc (1:ℝ) 2) = outerShell n := by
    ext x
    change (x ∈ closedBall 0 2 ∧ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2
    rw [mem_closedBall_zero_iff]
    tauto
  exact eq ▸ h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Set E} {n : ℕ}

private theorem exists_outer_chart (n : ℕ) (Y : Set E) :
    ∃ C : PLEquiv ((CubeBd n ×ˢ Y) ×ˢ Icc (1/2:ℝ) 1) (outerShell n ×ˢ Y),
      ∀ x : CubeBd n ×ˢ Y, (C.toHomeomorph ⟨(x.val,1/2),x.2,le_rfl,by norm_num⟩).val = x.val := by
  let e := (cubeShellEquiv n (1/2) (by norm_num) (by norm_num)).trans (doubleShell n)
  obtain ⟨s,hs⟩ := TopComb.MW.LML.BlockHorn.exists_swap (CubeBd n) Y (Icc (1/2:ℝ) 1)
  obtain ⟨t,ht⟩ := exists_product_map e (PLEquiv.refl Y)
  refine ⟨s.trans t,fun x => ?_⟩
  let z : (CubeBd n ×ˢ Y) ×ˢ Icc (1/2:ℝ) 1 := ⟨(x.val,1/2),x.2,le_rfl,by norm_num⟩
  have eq : s.toHomeomorph z = ⟨((x.val.1,1/2),x.val.2),⟨x.2.1,le_rfl,by norm_num⟩,x.2.2⟩ := Subtype.ext (hs z)
  change (t.toHomeomorph (s.toHomeomorph z)).val = _
  rw [eq,ht]
  refine Prod.ext ?_ rfl
  change (2:ℝ) • ((cubeShellEquiv n (1/2) (by norm_num) (by norm_num)).toHomeomorph ⟨(x.val.1,1/2),x.2.1,le_rfl,by norm_num⟩).val = x.val.1
  rw [cubeShellEquiv_inner n (1/2) (by norm_num) (by norm_num) ⟨x.val.1,x.2.1⟩,smul_smul];norm_num

/-- A homeomorphism of the inner angular disk times a polyhedron preserving the
whole angular wall extends over radius two and agrees everywhere at radius one
and below. Its boundary parametrization may change the angular coordinate. -/
theorem exists_extend_angular_collar (hY : IsCompactPolyhedron Y) (H : PLEquiv (Cube n ×ˢ Y) (Cube n ×ˢ Y))
    (wall : H.MapsPair (CubeBd n ×ˢ Y) (CubeBd n ×ˢ Y)) :
    ∃ G : PLEquiv (closedBall (0:V n) 2 ×ˢ Y) (closedBall (0:V n) 2 ×ˢ Y),
      ∀ x : Cube n ×ˢ Y, (G.toHomeomorph ⟨x.val,closedBall_subset_closedBall (by norm_num) x.2.1,x.2.2⟩).val =
        (H.toHomeomorph x).val := by
  let A := Cube n ×ˢ Y
  let B := outerShell n ×ˢ Y
  let P := CubeBd n ×ˢ Y
  let J := Icc (1/2:ℝ) 1
  have sub : P ⊆ A := fun _ h => ⟨sphere_subset_closedBall h.1,h.2⟩
  have sh : P ⊆ B := fun z h => ⟨⟨(mem_sphere_zero_iff_norm.1 h.1).ge,
    (mem_sphere_zero_iff_norm.1 h.1).le.trans (by norm_num)⟩,h.2⟩
  have both {z : V n × E} (ha : z ∈ A) (hb : z ∈ B) : z ∈ P :=
    ⟨mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 ha.1) hb.1.1),ha.2⟩
  let h := H.restrictPair sub sub wall
  obtain ⟨C,inner⟩ := exists_outer_chart n Y
  obtain ⟨f,hf⟩ := exists_product_map h (PLEquiv.refl J)
  let b := C.symm.trans (f.trans C)
  let u (x : P) : P ×ˢ J := ⟨(x.val,1/2),x.2,le_rfl,by norm_num⟩
  have onP (x : P) : (b.toHomeomorph ⟨x.val,sh x.2⟩).val = (H.toHomeomorph ⟨x.val,sub x.2⟩).val := by
    have eq : (⟨x.val,sh x.2⟩ : B) = C.toHomeomorph (u x) := Subtype.ext (inner x).symm
    have act : f.toHomeomorph (u x) = u (h.toHomeomorph x) := Subtype.ext (hf (u x))
    change (C.toHomeomorph (f.toHomeomorph (C.toHomeomorph.symm _))).val = _
    rw [eq,Homeomorph.symm_apply_apply,act]
    exact (inner _).trans (H.restrictPair_apply sub sub wall x)
  obtain ⟨G,g,_⟩ := PLEquiv.exists_union (isCompactPolyhedron_prod (isCell_closedBall n).isCompactPolyhedron hY)
    (isCompactPolyhedron_prod (outerShell_poly n) hY) H b
    (fun z ha hb => (onP ⟨z,both ha hb⟩).symm) (fun z hz => by
      let t := H.toHomeomorph.symm ⟨z,hz.1⟩
      have he : H.toHomeomorph t = ⟨z,hz.1⟩ := H.toHomeomorph.apply_symm_apply _
      exact ⟨t,t.2,sh ((wall t).1 (he ▸ both hz.1 hz.2)),(congrArg Subtype.val he).symm⟩)
  have union : A ∪ B = closedBall (0:V n) 2 ×ˢ Y := by
    ext z
    constructor
    · rintro (h|h)
      · exact ⟨closedBall_subset_closedBall (by norm_num) h.1,h.2⟩
      · exact ⟨mem_closedBall_zero_iff.2 h.1.2,h.2⟩
    · intro h
      rcases le_total ‖z.1‖ 1 with hi | ho
      · exact Or.inl ⟨mem_closedBall_zero_iff.2 hi,h.2⟩
      · exact Or.inr ⟨⟨ho,mem_closedBall_zero_iff.1 h.1⟩,h.2⟩
  exact ⟨G.cast union union,fun x => (PLEquiv.cast_apply ..).trans (g _ x.2)⟩

end TopComb.MW.LinearFrame.LML
