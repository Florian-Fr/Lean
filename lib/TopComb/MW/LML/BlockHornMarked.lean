module

public import TopComb.MW.LML.BlockHorn

@[expose] public section

/-! # A marked transverse horn extension

The horn product extends the wall relative to the entire bottom. Every marked
set of parameters is preserved and a complete parameter section on the top is
fixed, at an interior point of the transverse ball.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.BlockHorn

open LinearFrame.LML

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} {B : Set E} {S : Set F}

/-- The transverse horn preserves every parameter marking and fixes all
parameters over an interior point of its new top. -/
theorem extend_marked (hB : IsPLBallE d B) (v : PLEquiv (horn d B ×ˢ S) (horn d B ×ˢ S))
    (edge : v.MapsPair (rim d B ×ˢ S) (rim d B ×ˢ S)) (o : B)
    (fix : ∀ s : S, v.toHomeomorph ⟨((o.val,0),s.val),Or.inl ⟨o.2,rfl⟩,s.2⟩ = ⟨((o.val,0),s.val),Or.inl ⟨o.2,rfl⟩,s.2⟩) :
    ∃ (V : PLEquiv ((B ×ˢ times) ×ˢ S) ((B ×ˢ times) ×ˢ S)) (c : B),
      V.MapsPair (level B 1 ×ˢ S) (level B 1 ×ˢ S) ∧
      (∀ z : horn d B ×ˢ S, (V.toHomeomorph ⟨z.val,horn_subset z.2.1,z.2.2⟩).val = (v.toHomeomorph z).val) ∧
      (∀ (A : Set F), (∀ z : horn d B ×ˢ S, (v.toHomeomorph z).val.2 ∈ A ↔ z.val.2 ∈ A) →
        ∀ z : (B ×ˢ times) ×ˢ S, (V.toHomeomorph z).val.2 ∈ A ↔ z.val.2 ∈ A) ∧
      c.val ∉ plBoundary d B ∧
      ∀ z : (B ×ˢ times) ×ˢ S, z.val.1 = (c.val,1) → V.toHomeomorph z = z := by
  obtain ⟨C⟩ := exists_chart hB
  let H := horn d B
  obtain ⟨σ,hσ⟩ := exists_swap H S times
  obtain ⟨f,hf⟩ := exists_product_map C.map (PLEquiv.refl S)
  let g := σ.trans f
  have coord (w : (H ×ˢ S) ×ˢ times) : (g.toHomeomorph w).val =
      ((C.map.toHomeomorph ⟨(w.val.1.1,w.val.2),w.2.1.1,w.2.2⟩).val,w.val.1.2) := by
    change (f.toHomeomorph (σ.toHomeomorph w)).val = _
    have e : σ.toHomeomorph w = ⟨((w.val.1.1,w.val.2),w.val.1.2),⟨w.2.1.1,w.2.2⟩,w.2.1.2⟩ := Subtype.ext (hσ w)
    rw [e,hf]; rfl
  obtain ⟨a,ha⟩ := exists_product_map v (PLEquiv.refl times)
  let V := g.symm.trans (a.trans g)
  have top (w : (H ×ˢ S) ×ˢ times) : (g.toHomeomorph w).val∈level B 1 ×ˢ S ↔
      w.val.2=1 ∨ w.val.1∈rim d B ×ˢ S := by
    rw [coord]
    change (_∈level B 1 ∧ w.val.1.2∈S) ↔ w.val.2=1 ∨ (w.val.1.1∈rim d B ∧ w.val.1.2∈S)
    rw [and_iff_left w.2.1.2,and_iff_left w.2.1.2,C.top]
  let u : H := ⟨(o.val,0),Or.inl ⟨o.2,rfl⟩⟩
  let c' := C.map.toHomeomorph ⟨(u.val,1),u.2,zero_le_one,le_rfl⟩
  let c : B := ⟨c'.val.1,c'.2.1⟩
  have ctop : c'.val.2 = 1 := ((C.top _).2 (Or.inl rfl)).2
  have cf : c'.val = (c.val,1) := Prod.ext rfl ctop
  have cint : c.val ∉ plBoundary d B := by
    intro cb
    let q : H := ⟨c'.val,Or.inr ⟨cb,c'.2.2⟩⟩
    have he : C.map.toHomeomorph ⟨(q.val,0),q.2,le_rfl,zero_le_one⟩ = c' := Subtype.ext (C.bottom q)
    have hi := C.map.toHomeomorph.injective he
    exact zero_ne_one (congrArg (fun z => z.val.2) hi)
  refine ⟨V,c,?_,?_,?_,cint,?_⟩
  · intro x
    obtain ⟨w,rfl⟩ := g.toHomeomorph.surjective x
    change (g.toHomeomorph (a.toHomeomorph (g.toHomeomorph.symm (g.toHomeomorph w)))).val ∈ _ ↔ _
    rw [Homeomorph.symm_apply_apply,top,top,ha]
    change (w.val.2=1 ∨ (v.toHomeomorph ⟨w.val.1,w.2.1⟩).val∈rim d B ×ˢ S) ↔ _
    rw [edge]
  · intro z
    let zeroLevel (x : H ×ˢ S) : (H ×ˢ S) ×ˢ times := ⟨(x.val,0),x.2,le_rfl,zero_le_one⟩
    have bottom (x : H ×ˢ S) : (g.toHomeomorph (zeroLevel x)).val=x.val := by
      rw [coord]
      change ((C.map.toHomeomorph ⟨(x.val.1,0),x.2.1,le_rfl,zero_le_one⟩).val,x.val.2)=x.val
      rw [C.bottom ⟨_,x.2.1⟩]
    have eq : (⟨z.val,horn_subset z.2.1,z.2.2⟩ : (B ×ˢ times) ×ˢ S)=g.toHomeomorph (zeroLevel z) := Subtype.ext (bottom z).symm
    have act : a.toHomeomorph (zeroLevel z)=zeroLevel (v.toHomeomorph z) := Subtype.ext (ha (zeroLevel z))
    change (g.toHomeomorph (a.toHomeomorph (g.toHomeomorph.symm _))).val = _
    rw [eq,Homeomorph.symm_apply_apply,act,bottom]
  · intro A pres z
    obtain ⟨w,rfl⟩ := g.toHomeomorph.surjective z
    change (g.toHomeomorph (a.toHomeomorph (g.toHomeomorph.symm (g.toHomeomorph w)))).val.2 ∈ A ↔ _
    rw [Homeomorph.symm_apply_apply,coord,coord]
    change (a.toHomeomorph w).val.1.2 ∈ A ↔ w.val.1.2 ∈ A
    rw [ha]
    exact pres ⟨w.val.1,w.2.1⟩
  · intro z h
    let w : (H ×ˢ S) ×ˢ times := ⟨((u.val,z.val.2),1),⟨u.2,z.2.2⟩,zero_le_one,le_rfl⟩
    have ez : g.toHomeomorph w = z := Subtype.ext (by
      rw [coord];exact Prod.ext (cf.trans h.symm) rfl)
    have aw : a.toHomeomorph w = w := Subtype.ext ((ha w).trans
      (Prod.ext (congrArg Subtype.val (fix ⟨z.val.2,z.2.2⟩)) rfl))
    have eq : V.toHomeomorph (g.toHomeomorph w) = g.toHomeomorph w := by
      change g.toHomeomorph (a.toHomeomorph (g.toHomeomorph.symm (g.toHomeomorph w))) = _
      rw [Homeomorph.symm_apply_apply,aw]
    exact ez ▸ eq

end TopComb.MW.LML.BlockHorn
