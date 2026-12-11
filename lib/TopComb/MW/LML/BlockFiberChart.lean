module

public import TopComb.MW.LML.BlockFraming
public import TopComb.MW.LML.AssemblyProduct
public import TopComb.Unknot.CubeForms

@[expose] public section

/-! # A constant change of normal disk coordinates on the entire core -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k n : ℕ}

/-- Use the same change of normal coordinates over each point of the sphere. -/
def rimFiberMap (k : ℕ) (g : PLEquiv (Cube n) (Cube n)) : PLEquiv (diskRim k n) (diskRim k n) :=
  (exists_product_map (PLEquiv.refl (CubeBd (k+1))) g).choose

theorem rimFiberMap_apply (g : PLEquiv (Cube n) (Cube n)) (x : diskRim k n) :
    ((rimFiberMap k g).toHomeomorph x : V (k+1) × V n) =
      (x.val.1,(g.toHomeomorph ⟨x.val.2,x.2.2⟩).val) :=
  (exists_product_map (PLEquiv.refl (CubeBd (k+1))) g).choose_spec x

theorem rimExtends_fiberMap (g : PLEquiv (Cube n) (Cube n)) : RimExtends (rimFiberMap k g) := by
  obtain ⟨G,hG⟩ := exists_product_map (PLEquiv.refl (Cube (k+1))) g
  refine ⟨G,fun x => ?_⟩
  rw [rimFiberMap_apply,hG]
  rfl

theorem rimFiberMap_symm (g : PLEquiv (Cube n) (Cube n)) (x : diskRim k n) :
    (rimFiberMap k g.symm).toHomeomorph ((rimFiberMap k g).toHomeomorph x) = x := by
  apply Subtype.ext
  rw [rimFiberMap_apply]
  have first := congrArg Prod.fst (rimFiberMap_apply g x)
  have second : (⟨((rimFiberMap k g).toHomeomorph x).val.2,((rimFiberMap k g).toHomeomorph x).2.2⟩ : Cube n) =
      g.toHomeomorph ⟨x.val.2,x.2.2⟩ := Subtype.ext (congrArg Prod.snd (rimFiberMap_apply g x))
  refine Prod.ext first ?_
  change (g.toHomeomorph.symm ⟨_,_⟩).val = x.val.2
  rw [second,Homeomorph.symm_apply_apply]

/-- A constant normal chart fixing the origin respects the given base triangulation;
its inverse can therefore be inserted before a block transition. -/
theorem isBlockRim_precomposeFiber (g : PLEquiv (Cube n) (Cube n))
    (zero : g.toHomeomorph ⟨0,mem_closedBall_self zero_le_one⟩ = ⟨0,mem_closedBall_self zero_le_one⟩)
    (δ : BlockRim k n) : IsBlockRim ((rimFiberMap k g).trans δ.val) := by
  have fix (x : CubeBd (k+1)) : (rimFiberMap k g).toHomeomorph (zeroOfRim x n) = zeroOfRim x n := by
    apply Subtype.ext
    rw [rimFiberMap_apply]
    exact Prod.ext rfl (congrArg Subtype.val zero)
  have side : (rimFiberMap k g).MapsPair (CubeBd (k+1) ×ˢ CubeBd n) (CubeBd (k+1) ×ˢ CubeBd n) := by
    intro x
    change (((rimFiberMap k g).toHomeomorph x).val.1 ∈ CubeBd (k+1) ∧
      ((rimFiberMap k g).toHomeomorph x).val.2 ∈ CubeBd n) ↔ _
    rw [rimFiberMap_apply]
    have h := g.image_plBoundary (isPLBall_closedBall n) ⟨x.val.2,x.2.2⟩
    rw [plBoundary_closedBall] at h
    exact Iff.rfl.and h
  obtain ⟨K,tri,blocks⟩ := δ.2.blocks
  refine ⟨fun x => (congrArg δ.val.toHomeomorph (fix x)).trans (δ.2.zero x),
    side.trans δ.2.side,K,tri,fun σ hs => PLEquiv.MapsPair.trans ?_ (blocks σ hs)⟩
  intro x
  change (((rimFiberMap k g).toHomeomorph x).val.1 ∈ convexHull ℝ (σ : Set (V (k+1))) ∧
    ((rimFiberMap k g).toHomeomorph x).val.2 ∈ Cube n) ↔ _
  rw [rimFiberMap_apply]
  exact ⟨fun h => ⟨h.1,x.2.2⟩,fun h => ⟨h.1,(g.toHomeomorph _).2⟩⟩

end TopComb.MW.LinearFrame.LML
