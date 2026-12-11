module

public import TopComb.MW.LML.BlockConcordance
public import TopComb.MW.LML.AssemblyDiskConcordance

@[expose] public section

/-! # Lifting a fixed normal-disk concordance and conjugating it on the full rim -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ}

private theorem exists_normalColumn (k p : ℕ) :
    ∃ q : PLEquiv (rimCylinder k p) (CubeBd (k+1) ×ˢ symmetricColumn p),
      ∀ z : rimCylinder k p, (q.toHomeomorph z).val = (z.val.2.1,(z.val.2.2,2*z.val.1-1)) := by
  let D := rimCylinder k p
  let Y := CubeBd (k+1) ×ˢ symmetricColumn p
  let f (z : ℝ × V (k+1) × V p) := (z.2.1,(z.2.2,2*z.1-1))
  let g (z : V (k+1) × V p × ℝ) := ((1/2:ℝ)*(z.2.2+1),(z.1,z.2.1))
  have h := isPLOn_prod_iff.1 (isPLOn_id D)
  have h' := isPLOn_prod_iff.1 h.2
  have hF : TauCeti.IsPLOn f D := (h'.1.prodMk (h'.2.prodMk
    (isPLOn_add (isPLOn_const_mul h.1 2) (isPLOn_const' (-1) _)))).congr (fun z _ => by
      change (z.2.1,(z.2.2,2*z.1-1))=(z.2.1,(z.2.2,2*z.1+ -1)); rw [sub_eq_add_neg])
  have h := isPLOn_prod_iff.1 (isPLOn_id Y)
  have h' := isPLOn_prod_iff.1 h.2
  have hG : TauCeti.IsPLOn g Y := (isPLOn_const_mul (isPLOn_add h'.2 (isPLOn_const' 1 _)) (1/2)).prodMk (h.1.prodMk h'.1)
  refine ⟨PLEquiv.ofInverse f g hF hG ?_ ?_ ?_ ?_,fun _ => rfl⟩
  · rintro ⟨t,x,y⟩ hz
    refine ⟨hz.2.1,(symmetricColumn_eq_prod (n := p)).ge ⟨hz.2.2,?_⟩⟩
    change -1 ≤ 2*t-1 ∧ 2*t-1 ≤ 1
    exact ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  · rintro ⟨x,y,t⟩ hz
    have ch := (symmetricColumn_eq_prod (n := p)).le hz.2
    refine ⟨?_,hz.1,ch.1⟩
    change 0 ≤ (1/2:ℝ)*(t+1) ∧ (1/2:ℝ)*(t+1) ≤ 1
    exact ⟨by linarith [ch.2.1],by linarith [ch.2.2]⟩
  · rintro ⟨t,x,y⟩ _
    exact Prod.ext (by change (1/2:ℝ)*(2*t-1+1)=t; ring) rfl
  · rintro ⟨x,y,t⟩ _
    exact Prod.ext rfl (Prod.ext rfl (by change 2*((1/2:ℝ)*(t+1))-1=t; ring))

/-- A null concordance in the normal disk induces a null concordance on the entire rim
when the coordinate change acts independently of the base. -/
theorem exists_rimConcordance_of_normal {c : PLEquiv (Cube p) (Cube p)}
    (hc : DiskConcordant c (PLEquiv.refl _)) (g : PLEquiv (diskRim k p) (diskRim k p))
    (hg : ∀ x : diskRim k p, (g.toHomeomorph x).val=(x.val.1,(c.toHomeomorph ⟨x.val.2,x.2.2⟩).val)) :
    Nonempty (RimConcordance g) := by
  obtain ⟨H,hH0,hH1⟩ := hc
  obtain ⟨q,hq⟩ := exists_normalColumn k p
  obtain ⟨G,hG⟩ := exists_product_map (PLEquiv.refl (CubeBd (k+1))) H
  let C := q.trans (G.trans q.symm)
  have start (x : diskRim k p) : (q.toHomeomorph (rimStart x)).val=(x.val.1,(x.val.2,-1)) := by
    rw [hq]; change (x.val.1,(x.val.2,2*(0:ℝ)-1))=_; norm_num
  have finish (x : diskRim k p) : (q.toHomeomorph (rimEnd x)).val=(x.val.1,(x.val.2,1)) := by
    rw [hq]; change (x.val.1,(x.val.2,2*(1:ℝ)-1))=_; norm_num
  refine ⟨⟨C,fun x => ?_,fun x => ?_⟩⟩
  · apply q.toHomeomorph.injective
    change q.toHomeomorph (q.toHomeomorph.symm (G.toHomeomorph _)) = _
    rw [Homeomorph.apply_symm_apply]; apply Subtype.ext
    rw [hG,start (g.toHomeomorph x),hg x]
    have e : q.toEquiv (rimStart x) = ⟨(x.val.1,(x.val.2,-1)),x.2.1,diskEndMem ⟨x.val.2,x.2.2⟩ _ (by norm_num)⟩ := Subtype.ext (start x)
    rw [e]; exact Prod.ext rfl (hH0 ⟨x.val.2,x.2.2⟩)
  · apply q.toHomeomorph.injective
    change q.toHomeomorph (q.toHomeomorph.symm (G.toHomeomorph _)) = _
    rw [Homeomorph.apply_symm_apply]; apply Subtype.ext
    rw [hG,finish x]
    have e : q.toEquiv (rimEnd x) = ⟨(x.val.1,(x.val.2,1)),x.2.1,diskEndMem ⟨x.val.2,x.2.2⟩ _ (by norm_num)⟩ := Subtype.ext (finish x)
    rw [e]; exact Prod.ext rfl (hH1 ⟨x.val.2,x.2.2⟩)

/-- Null-concordant rim changes remain null-concordant after arbitrary PL conjugation. -/
theorem RimConcordance.exists_conjugate {u : PLEquiv (diskRim k p) (diskRim k p)} (C : RimConcordance u)
    (v : PLEquiv (diskRim k p) (diskRim k p)) : Nonempty (RimConcordance ((v.trans u).trans v.symm)) := by
  obtain ⟨g,hg⟩ := exists_product_map (PLEquiv.refl (Icc (0:ℝ) 1)) v
  have g0 (x : diskRim k p) : g.toHomeomorph (rimStart x)=rimStart (v.toHomeomorph x) := Subtype.ext (hg _)
  have g1 (x : diskRim k p) : g.toHomeomorph (rimEnd x)=rimEnd (v.toHomeomorph x) := Subtype.ext (hg _)
  refine ⟨⟨(g.trans C.equiv).trans g.symm,fun x => ?_,fun x => ?_⟩⟩
  · change g.toHomeomorph.symm (C.equiv.toHomeomorph (g.toHomeomorph (rimStart x)))=_
    apply g.toHomeomorph.symm_apply_eq.2
    rw [g0,C.start,g0]
    change rimStart _ = rimStart (v.toHomeomorph (v.toHomeomorph.symm _))
    rw [Homeomorph.apply_symm_apply]; rfl
  · change g.toHomeomorph.symm (C.equiv.toHomeomorph (g.toHomeomorph (rimEnd x)))=_
    rw [g1,C.finish,← g1,Homeomorph.symm_apply_apply]

end TopComb.MW.LinearFrame.LML
