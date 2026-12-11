module

public import TopComb.MW.LML.BlockNormalFactors
public import TopComb.MW.LML.BlockRankReduction

@[expose] public section

/-! # Block structure of the actual normalized change of annular coordinates -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k s : ℕ}

theorem IsBlockRim.stabilizeMany {a : PLEquiv (diskRim k s) (diskRim k s)} (h : IsBlockRim a)
    (r : ℕ) : IsBlockRim (LML.stabilizeMany a r) := by
  obtain ⟨K,tri,blocks⟩ := h.blocks
  refine ⟨fun x => stabilizeMany_fix_zeroBlock ⟨a,h⟩ _ rfl,diskRim_maps_side _,K,tri,fun σ hσ z => ?_⟩
  have hb := (stabilizeMany_coords a r z).1
  have b := blocks σ hσ (rimPrefix r z)
  change (((LML.stabilizeMany a r).toHomeomorph z).val.1 ∈ _ ∧ _) ↔ _
  rw [hb]
  exact ⟨fun hy => ⟨(b.1 ⟨hy.1,(a.toHomeomorph _).2.2⟩).1,z.2.2⟩,
    fun hx => ⟨(b.2 ⟨hx.1,(rimPrefix r z).2.2⟩).1,((LML.stabilizeMany a r).toHomeomorph z).2.2⟩⟩

/-- Changing ray coordinates and adding vertical directions preserves the actual
simplex blocks of the annular framing even if the map changes base off its zero. -/
theorem isBlockRim_normalizedAction {q : ℕ} (hq : 0 < q) (c : RayCoordinates q)
    (a : BlockRim k (q-1)) (ca : ℕ) : IsBlockRim ((c.change a.radiusChange).onDiskRim ca) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let G := stabilizedChart c ca
  let g := rimFiberMap k G
  let e := (c.change a.radiusChange).onDiskRim ca
  let std := stabilizeMany (stabilizeLast a.val) ca
  have one : IsBlockRim (stabilizeLast a.val) := a.2.stabilizeMany 1
  have st : IsBlockRim std := one.stabilizeMany ca
  have eq (z) : g.toHomeomorph (e.toHomeomorph z) = std.toHomeomorph (g.toHomeomorph z) :=
    stabilizedChart_intertwines c a ca z
  have gz (x) : g.toHomeomorph (zeroOfRim x (s+1+ca)) = zeroOfRim x (s+1+ca) := by
    apply Subtype.ext
    rw [rimFiberMap_apply]
    exact Prod.ext rfl (congrArg Subtype.val (stabilizedChart_fix_zero c ca))
  have gb (L : Set (V (k+1))) : g.MapsPair (L ×ˢ Cube (s+1+ca)) (L ×ˢ Cube (s+1+ca)) := by
    intro z
    change ((g.toHomeomorph z).val.1 ∈ L ∧ (g.toHomeomorph z).val.2 ∈ Cube _) ↔ _
    rw [rimFiberMap_apply]
    exact ⟨fun h => ⟨h.1,z.2.2⟩,fun h => ⟨h.1,(G.toHomeomorph _).2⟩⟩
  obtain ⟨K,tri,blocks⟩ := st.blocks
  refine ⟨fun x => g.toHomeomorph.injective ?_,diskRim_maps_side _,K,tri,fun σ hσ z => ?_⟩
  · rw [eq,gz,st.zero]
  · let S := convexHull ℝ (σ : Set (V (k+1)))
    exact ((gb S (e.toHomeomorph z)).symm.trans ((eq z).symm ▸ blocks σ hσ (g.toHomeomorph z))).trans (gb S z)

end TopComb.MW.LinearFrame.LML
