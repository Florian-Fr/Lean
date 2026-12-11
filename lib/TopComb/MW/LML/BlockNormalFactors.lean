module

public import TopComb.MW.LML.BlockStabilizeCoordinates
public import TopComb.MW.LML.RibbonBoundary

@[expose] public section

/-! # Changing a group of coordinates in a normalized block rim -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti Model SwapModel
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k q β : ℕ}

/-- Separate the sheet and spare normal variables for an arbitrary base. The spare
directions come first in the ordered disk and last in the product chart. -/
def fixedNormalFactors {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (q β : ℕ) : PLEquiv (U ×ˢ Cube (β+q)) ((U ×ˢ Cube q) ×ˢ Cube β) := by
  let s := (rimVerticalSplit β q).toContinuousLinearEquiv
  let L := ((ContinuousLinearEquiv.refl ℝ E).prodCongr s).trans (ContinuousLinearEquiv.prodAssoc ℝ E (V q) (V β)).symm
  refine PLEquiv.ofInverse L L.symm
    (isPLOn_continuousAffineMap L.toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap L.symm.toContinuousLinearMap.toContinuousAffineMap _) ?_ ?_
    (fun z _ => L.symm_apply_apply z) (fun z _ => L.apply_symm_apply z)
  · intro z hz
    have hn : max ‖(s z.2).1‖ ‖(s z.2).2‖ ≤ 1 :=
      ((rimVerticalSplit β q).norm_map z.2).le.trans (mem_closedBall_zero_iff.1 hz.2)
    exact ⟨⟨hz.1,mem_closedBall_zero_iff.2 ((max_le_iff.1 hn).1)⟩,mem_closedBall_zero_iff.2 (max_le_iff.1 hn).2⟩
  · intro z hz
    refine ⟨hz.1.1,mem_closedBall_zero_iff.2 ?_⟩
    change ‖s.symm (z.1.2,z.2)‖ ≤ 1
    rw [← (rimVerticalSplit β q).norm_map]
    change ‖s (s.symm _)‖ ≤ 1
    rw [ContinuousLinearEquiv.apply_symm_apply,Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.1 hz.1.2) (mem_closedBall_zero_iff.1 hz.2)

def sheetPoint (z : diskRim k (β+q)) : diskRim k q :=
  let w := (fixedNormalFactors (CubeBd (k+1)) q β).toHomeomorph z
  ⟨w.val.1,w.2.1⟩

/-- Stabilizing an actual block automorphism in the spared directions acts only
on the sheet variables, also when the angular base moves away from the core. -/
theorem exists_sheet_block_lift (f : BlockRim k q) (β : ℕ) :
    ∃ δ : BlockRim k (β+q), ∀ z : diskRim k (β+q),
      let s := fixedNormalFactors (CubeBd (k+1)) q β
      (s.toHomeomorph (δ.val.toHomeomorph z)).val =
        ((f.val.toHomeomorph (sheetPoint z)).val,(s.toHomeomorph z).val.2) := by
  let s := fixedNormalFactors (CubeBd (k+1)) q β
  obtain ⟨P,hP⟩ := exists_product_map f.val (PLEquiv.refl (Cube β))
  let δ := (s.trans P).trans s.symm
  have val (z : diskRim k (β+q)) : (s.toHomeomorph (δ.toHomeomorph z)).val =
      ((f.val.toHomeomorph (sheetPoint z)).val,(s.toHomeomorph z).val.2) :=
    (congrArg Subtype.val (s.toHomeomorph.apply_symm_apply _)).trans (hP (s.toHomeomorph z))
  obtain ⟨K,tri,blocks⟩ := f.2.blocks
  have hδ : IsBlockRim δ := by
    refine ⟨fun x => s.toHomeomorph.injective (Subtype.ext ?_),diskRim_maps_side δ,K,tri,fun σ hσ z => ?_⟩
    · rw [val]
      have eq : sheetPoint (zeroOfRim x (β+q)) = zeroOfRim x q := rfl
      rw [eq,f.2.zero]
      rfl
    · have first := congrArg (fun v : (V (k+1) × V q) × V β => v.1.1) (val z)
      have h := blocks σ hσ (sheetPoint z)
      change (δ.toHomeomorph z).val.1 = (f.val.toHomeomorph (sheetPoint z)).val.1 at first
      change ((δ.toHomeomorph z).val.1 ∈ _ ∧ _) ↔ _
      rw [first]
      exact ⟨fun hy => ⟨((h.1 ⟨hy.1,(f.val.toHomeomorph (sheetPoint z)).2.2⟩).1),z.2.2⟩,
        fun hx => ⟨(h.2 ⟨hx.1,(sheetPoint z).2.2⟩).1,(δ.toHomeomorph z).2.2⟩⟩
  exact ⟨⟨δ,hδ⟩,val⟩

/-- A stabilized block correction fixes the complete slice where its own normal
coordinates vanish, for all values of the spared directions. -/
theorem stabilizeMany_fix_zeroBlock (a : BlockRim k β) (z : diskRim k (β+q))
    (hz : (rimPrefix q z).val.2 = 0) : (stabilizeMany a.val q).toHomeomorph z = z := by
  obtain ⟨base,vars,spare⟩ := stabilizeMany_coords a.val q z
  have eq : rimPrefix q z = zeroOfRim ⟨z.val.1,z.2.1⟩ β := Subtype.ext (Prod.ext rfl hz)
  have fix : a.val.toHomeomorph (rimPrefix q z) = rimPrefix q z := eq.symm ▸ a.2.zero _
  rw [fix] at base vars
  exact Subtype.ext (Prod.ext base (funext (Fin.addCases vars spare)))

end TopComb.MW.LinearFrame.LML
