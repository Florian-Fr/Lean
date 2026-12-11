module

public import TopComb.MW.LML.BlockHornChart

@[expose] public section

/-! # Extension from a prism horn times an arbitrary parameter space -/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML.BlockHorn

open LinearFrame.LML

/-- Reorder the last two factors in a product chart. -/
theorem exists_swap {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (A : Set E) (B : Set F) (C : Set G) :
    ∃ v : PLEquiv ((A ×ˢ B) ×ˢ C) ((A ×ˢ C) ×ˢ B),
      ∀ x : (A ×ˢ B) ×ˢ C, (v.toHomeomorph x).val = ((x.val.1.1,x.val.2),x.val.1.2) := by
  let L := (LinearEquiv.prodAssoc ℝ E F G).trans
    (((LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.prodComm ℝ F G)).trans (LinearEquiv.prodAssoc ℝ E G F).symm)
  exact ⟨PLEquiv.ofInverse L L.symm
    (isPLOn_continuousAffineMap L.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap L.symm.toContinuousLinearEquiv.toContinuousLinearMap.toContinuousAffineMap _)
    (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    (fun _ _ => L.symm_apply_apply _) (fun _ _ => L.apply_symm_apply _),fun _ => rfl⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} {B : Set E} {S : Set F}

/-- Any edge-preserving PL automorphism of the horn times `S` extends over the
whole prism times `S`, carrying the entire top onto itself. -/
theorem extend (hB : IsPLBallE d B) (v : PLEquiv (horn d B ×ˢ S) (horn d B ×ˢ S))
    (edge : v.MapsPair (rim d B ×ˢ S) (rim d B ×ˢ S)) :
    ∃ V : PLEquiv ((B ×ˢ times) ×ˢ S) ((B ×ˢ times) ×ˢ S),
      V.MapsPair (level B 1 ×ˢ S) (level B 1 ×ˢ S) ∧
      ∀ z : horn d B ×ˢ S, (V.toHomeomorph ⟨z.val,horn_subset z.2.1,z.2.2⟩).val = (v.toHomeomorph z).val := by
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
  refine ⟨V,?_,?_⟩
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

end TopComb.MW.LML.BlockHorn
