module

public import TopComb.MW.LML.FixedRechartModel

@[expose] public section

/-!
# A prescribed end map with a fixed meridian in the middle of a column

A reflection in a free normal coordinate fixes the full meridian. This lets
either concordance class of end maps occur on the dividing face.
-/

noncomputable section
open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

def halfColumn (n : ℕ) := Cube n ×ˢ Icc (-1:ℝ) 3

/-- A whole end map on a column can be prescribed while fixing its middle meridian. -/
theorem exists_halfColumn_faceMap {q β : ℕ} (hβ : 0 < β)
    (a : PLEquiv (Cube (q+β)) (Cube (q+β))) :
    ∃ H : PLEquiv (halfColumn (q+β)) (halfColumn (q+β)),
      (∀ x : Cube (q+β), (H.toHomeomorph ⟨(x.val,-1),x.2,by norm_num,by norm_num⟩ : V (q+β) × ℝ) =
        ((a.toHomeomorph x).val,-1)) ∧
      ∀ y : Cube q, (H.toHomeomorph ⟨((meridianPoint β y).val,1),(meridianPoint β y).2,by norm_num,by norm_num⟩ :
        V (q+β) × ℝ) = ((meridianPoint β y).val,1) := by
  let i : Fin β := ⟨0,hβ⟩
  obtain ⟨g,c,hg⟩ : ∃ g : PLEquiv (Cube (q+β)) (Cube (q+β)), DiskConcordant a g ∧
      ∀ y : Cube q, g.toHomeomorph (meridianPoint β y) = meridianPoint β y := by
    rcases diskConcordant_or_reflection (i.natAdd q) a with h|h
    · exact ⟨_,h,fun _ => rfl⟩
    · exact ⟨_,h,reflect_meridian i⟩
  obtain ⟨m,h₀,h₁⟩ := c
  let M := symmetricColumn (q+β)
  let R := Cube (q+β) ×ˢ Icc (1:ℝ) 3
  have ip (x y : ℝ) : IsCompactPolyhedron (Cube (q+β) ×ˢ Icc x y) :=
    UKCollar.isCompactPolyhedron_prod (isCell_closedBall _).isCompactPolyhedron (UKCollar.isCompactPolyhedron_Icc x y)
  have hm : IsCompactPolyhedron M := by rw [show M = _ from symmetricColumn_eq_prod]; exact ip (-1) 1
  obtain ⟨p,hp⟩ := exists_product_map g (PLEquiv.refl (Icc (1:ℝ) 3))
  have hpair : p.MapsPair M M := by
    intro u
    rw [hp]
    change (_ ∈ symmetricColumn (q+β)) ↔ u.val ∈ symmetricColumn (q+β)
    rw [symmetricColumn_eq_prod]
    exact ⟨fun h => ⟨u.2.1,h.2⟩,fun h => ⟨(g.toHomeomorph _).2,h.2⟩⟩
  obtain ⟨K,_,hK⟩ := PLEquiv.exists_union (ip 1 3) hm p m (by
    rintro ⟨x,t⟩ hR hM
    have hM' : (x,t) ∈ Cube (q+β) ×ˢ Icc (-1:ℝ) 1 := symmetricColumn_eq_prod ▸ hM
    have ht : t = 1 := le_antisymm hM'.2.2 hR.2.1
    subst t
    exact (hp _).trans (h₁ ⟨x,hM'.1⟩).symm) (by
      intro y hy
      let u := p.toHomeomorph.symm ⟨y,hy.1⟩
      exact ⟨u,u.2,(hpair.symm ⟨y,hy.1⟩).2 hy.2,(congrArg Subtype.val (p.toHomeomorph.apply_symm_apply ⟨y,hy.1⟩)).symm⟩)
  have heq : R ∪ M = halfColumn (q+β) := by
    ext u
    change u ∈ Cube (q+β) ×ˢ Icc 1 3 ∨ u ∈ symmetricColumn (q+β) ↔ u ∈ Cube (q+β) ×ˢ Icc (-1:ℝ) 3
    rw [symmetricColumn_eq_prod]
    simp only [mem_prod,mem_Icc]
    constructor
    · rintro (⟨hx,h,h'⟩|⟨hx,h,h'⟩) <;> exact ⟨hx,by linarith,by linarith⟩
    · rintro ⟨hx,h,h'⟩
      exact (le_total u.2 1).elim (fun e => Or.inr ⟨hx,h,e⟩) (fun e => Or.inl ⟨hx,e,h'⟩)
  refine ⟨K.cast heq heq,fun x => ?_,fun y => ?_⟩
  · rw [PLEquiv.cast_apply,hK _ (diskEndMem x (-1) (by norm_num)),h₀]
  · rw [PLEquiv.cast_apply,hK _ (diskEndMem (meridianPoint β y) 1 (by norm_num)),h₁,hg]

end TopComb.MW.LinearFrame.LML
