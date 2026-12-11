module

public import TopComb.MW.LML.BlockNormalizedAction
public import TopComb.MW.LML.BlockDescent

@[expose] public section

/-! # Extending a prescribed change of the fixed ribbon over the inner box

In the coordinates where the spare normal directions come first, a correction in
those directions fixes every point of the prescribed ribbon. The corrected change
extends over the full angular disk, and its entire angular boundary is preserved.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k q β : ℕ}

private def groupInner (U : Set (V (k+1))) (q β : ℕ) :
    PLEquiv (U ×ˢ (Cube q ×ˢ Cube β)) ((U ×ˢ Cube q) ×ˢ Cube β) := by
  let a := (ContinuousLinearEquiv.prodAssoc ℝ (V (k+1)) (V q) (V β)).symm
  exact PLEquiv.ofInverse a a.symm
    (isPLOn_continuousAffineMap a.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap a.symm.toContinuousLinearMap.toContinuousAffineMap _)
    (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun z _ => a.symm_apply_apply z) (fun z _ => a.apply_symm_apply z)

private theorem mapsRim_of_exact {δ : PLEquiv (diskRim k q) (diskRim k q)}
    {G : PLEquiv (Cube (k+1) ×ˢ Cube q) (Cube (k+1) ×ˢ Cube q)}
    (eq : ∀ x : diskRim k q, (G.toHomeomorph (rimInProduct x)).val = (δ.toHomeomorph x).val) :
    G.MapsPair (diskRim k q) (diskRim k q) := by
  intro z
  constructor
  · intro hz
    let x := δ.toHomeomorph.symm ⟨(G.toHomeomorph z).val,hz⟩
    have he : G.toHomeomorph (rimInProduct x) = G.toHomeomorph z :=
      Subtype.ext ((eq x).trans (congrArg Subtype.val (δ.toHomeomorph.apply_symm_apply _)))
    exact G.toHomeomorph.injective he ▸ x.2
  · intro hz
    let x : diskRim k q := ⟨z.val,hz⟩
    exact (eq x).symm ▸ (δ.toHomeomorph x).2

/-- Extension over the inner box from rank correction in the spare normal
coordinates. It prescribes the complete old ribbon and its angular boundary. -/
theorem exists_block_fixedInner_of_step (hr : k+2 ≤ β)
    (step : ∀ (n : ℕ), k+2 ≤ n → ∀ δ : BlockRim k (n+1),
      ∃ a : BlockRim k n, RimExtends ((stabilizeLast a.val).trans δ.val))
    (f : BlockRim k q) :
    ∃ H : PLEquiv (Cube (k+1) ×ˢ (Cube q ×ˢ Cube β)) (Cube (k+1) ×ˢ (Cube q ×ˢ Cube β)),
      H.MapsPair (CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β)) (CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β)) ∧
      ∀ u : diskRim k q, (H.toHomeomorph ⟨(u.val.1,u.val.2,0),sphere_subset_closedBall u.2.1,
        u.2.2,mem_closedBall_self zero_le_one⟩).val =
          ((f.val.toHomeomorph u).val.1,(f.val.toHomeomorph u).val.2,(0 : V β)) := by
  let s := fixedNormalFactors (CubeBd (k+1)) q β
  let D := fixedNormalFactors (Cube (k+1)) q β
  let P := (groupInner (Cube (k+1)) q β).trans D.symm
  obtain ⟨δ,hd⟩ := exists_sheet_block_lift f β
  obtain ⟨a,G,he⟩ := exists_initial_block_correction hr step q δ
  let t := (stabilizeMany a.val q).trans δ.val
  have fg (x : diskRim k (β+q)) : (G.toHomeomorph (rimInProduct x)).val = (t.toHomeomorph x).val := he x
  have mark := mapsRim_of_exact fg
  let H := (P.trans G).trans P.symm
  have pb (z) : (P.toHomeomorph z).val ∈ diskRim k (β+q) ↔ z.val ∈ CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β) :=
    ⟨fun h => ⟨h.1,z.2.2⟩,fun h => ⟨h.1,(P.toHomeomorph z).2.2⟩⟩
  refine ⟨H,fun z => ?_,fun u => ?_⟩
  · have eq : P.toHomeomorph (H.toHomeomorph z) = G.toHomeomorph (P.toHomeomorph z) :=
      P.toHomeomorph.apply_symm_apply _
    exact ((pb _).symm.trans (eq.symm ▸ mark (P.toHomeomorph z))).trans (pb z)
  · let v : (CubeBd (k+1) ×ˢ Cube q) ×ˢ Cube β := ⟨(u.val,0),u.2,mem_closedBall_self zero_le_one⟩
    let x := s.toHomeomorph.symm v
    have sx : s.toHomeomorph x = v := s.toHomeomorph.apply_symm_apply _
    have x0 : (rimPrefix q x).val.2 = 0 := congrArg (fun w => (Subtype.val w).2) sx
    have xp : sheetPoint x = u := Subtype.ext (congrArg (fun w => (Subtype.val w).1) sx)
    have fx := stabilizeMany_fix_zeroBlock a x x0
    have gx : G.toHomeomorph (rimInProduct x) = rimInProduct (δ.val.toHomeomorph x) :=
      Subtype.ext ((fg x).trans (congrArg (fun w => (δ.val.toHomeomorph w).val) fx))
    have dx := hd x
    change (s.toHomeomorph (δ.val.toHomeomorph x)).val = ((f.val.toHomeomorph (sheetPoint x)).val,(s.toHomeomorph x).val.2) at dx
    rw [sx,xp] at dx
    let regroup := fun z : ((V (k+1) × V q) × V β) => (z.1.1,z.1.2,z.2)
    change regroup (D.toHomeomorph (G.toHomeomorph (rimInProduct x))).val = _
    rw [gx]
    exact congrArg regroup dx

/-- A marked block change of the fixed ribbon extends over the actual inner box
in the positive-dimensional stable range, preserving its angular boundary. -/
theorem exists_block_fixedInner (hk : 0 < k) (hr : k+2 ≤ β) (f : BlockRim k q) :
    ∃ H : PLEquiv (Cube (k+1) ×ˢ (Cube q ×ˢ Cube β)) (Cube (k+1) ×ˢ (Cube q ×ˢ Cube β)),
      H.MapsPair (CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β)) (CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β)) ∧
      ∀ u : diskRim k q, (H.toHomeomorph ⟨(u.val.1,u.val.2,0),sphere_subset_closedBall u.2.1,
        u.2.2,mem_closedBall_self zero_le_one⟩).val =
          ((f.val.toHomeomorph u).val.1,(f.val.toHomeomorph u).val.2,(0 : V β)) :=
  exists_block_fixedInner_of_step hr (fun _ hn δ => exists_blockRim_descent hk hn δ) f

end TopComb.MW.LinearFrame.LML
