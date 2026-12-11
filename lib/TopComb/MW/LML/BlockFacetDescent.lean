module

public import TopComb.MW.LML.BlockFacetOrientation
public import TopComb.MW.LML.BlockNormalConcordance
public import TopComb.MW.LML.BlockStabilizeLast

@[expose] public section

/-! # One-rank descent after straightening the north-pole section -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k m : ℕ}

private theorem remove_conjugation {c a t : PLEquiv (diskRim k m) (diskRim k m)} (C : RimConcordance c)
    (h : RimExtends (t.trans ((c.trans a).trans c.symm))) : RimExtends (t.trans a) := by
  obtain ⟨u⟩ := C.exists_conjugate t
  apply (u.extends.symm.trans (h.trans C.extends)).congr
  intro x
  change c.toHomeomorph (c.toHomeomorph.symm (a.toHomeomorph (c.toHomeomorph (t.toHomeomorph
    (t.toHomeomorph.symm (c.toHomeomorph.symm (t.toHomeomorph x))))))) = a.toHomeomorph (t.toHomeomorph x)
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

private theorem correction_of_aligned_cap {r : ℝ} {C : PLEquiv (Cube (m+1)) (Cube (m+1))}
    (hC : FacetRescale.Change m r C) (hnul : DiskConcordant C (PLEquiv.refl _)) (a : BlockRim k (m+1))
    (hcap : a.val.MapsPair (poleCapLevel k m r) (poleCapLevel k m r))
    (hedge : a.val.MapsPair (poleCapEdge k m r) (poleCapEdge k m r))
    (pole : ∀ z : diskRim k (m+1), z.val.2=northPole m → a.val.toHomeomorph z=z) :
    ∃ b : BlockRim k m, RimExtends ((stabilizeLast b.val).trans a.val) := by
  obtain ⟨e,he⟩ := exists_product_map (PLEquiv.refl (CubeBd (k+1))) C
  have act (x : diskRim k (m+1)) : (e.toHomeomorph x).val = (x.val.1,(C.toHomeomorph ⟨x.val.2,x.2.2⟩).val) := he x
  obtain ⟨con⟩ := exists_rimConcordance_of_normal hnul e act
  have fixes (x : diskRim k (m+1)) {v : V (m+1)} (hv : v∈Cube (m+1)) (hx : x.val.2=v)
      (fix : (C.toHomeomorph ⟨v,hv⟩).val=v) : e.toHomeomorph x=x := by
    apply Subtype.ext; rw [act]; refine Prod.ext ?_ ?_
    · rfl
    have eq : (⟨x.val.2,x.2.2⟩ : Cube (m+1)) = ⟨v,hv⟩ := Subtype.ext hx
    exact (congrArg (fun u : Cube (m+1) => (C.toHomeomorph u).val) eq).trans (fix.trans hx.symm)
  have ez (x : CubeBd (k+1)) := fixes (zeroOfRim x (m+1)) FacetRescale.cubeZero rfl hC.zero
  have ep (x : diskRim k (m+1)) (hx : x.val.2=northPole m) := fixes x (FacetRescale.north_mem_face m).1 hx hC.pole
  have base (D : Set (V (k+1))) : e.MapsPair (D ×ˢ Cube (m+1)) (D ×ˢ Cube (m+1)) := by
    intro z; rw [act]
    change (_ ∈ D ∧ _∈Cube (m+1)) ↔ (z.val.1∈D ∧ z.val.2∈Cube (m+1))
    rw [and_iff_left (C.toHomeomorph ⟨z.val.2,z.2.2⟩).2,and_iff_left z.2.2]
  have side : e.MapsPair (CubeBd (k+1) ×ˢ CubeBd (m+1)) (CubeBd (k+1) ×ˢ CubeBd (m+1)) := by
    intro z; rw [act]
    have s := C.image_plBoundary (isPLBall_closedBall (m+1)) ⟨z.val.2,z.2.2⟩
    rw [plBoundary_closedBall] at s
    exact and_congr_right fun _ => s
  have cap (x : diskRim k (m+1)) : x.val∈poleCapLevel k m r ↔ x.val.2∈FacetRescale.cap m r := by
    change ((x.val.1∈CubeBd (k+1) ∧ x.val.2∈CubeBd (m+1)) ∧ _) ↔ (x.val.2∈CubeBd (m+1) ∧ _)
    rw [and_iff_right x.2.1]; rfl
  have edge (x : diskRim k (m+1)) : x.val∈poleCapEdge k m r ↔ x.val.2∈FacetRescale.capEdge m r := by
    change ((x.val.1∈CubeBd (k+1) ∧ x.val.2∈CubeBd (m+1)) ∧ _) ↔ (x.val.2∈CubeBd (m+1) ∧ _)
    rw [and_iff_right x.2.1]; rfl
  have north (x : diskRim k (m+1)) : x.val∈northRim k m ↔ x.val.2 ∈ FacetRescale.face m := by
    change (x.val∈diskRim k (m+1) ∧ _) ↔ (x.val.2 ∈ Cube (m+1) ∧ _)
    rw [and_iff_right x.2,and_iff_right x.2.2]; rfl
  have northE (x : diskRim k (m+1)) : x.val∈northRimEdge k m ↔ x.val.2 ∈ FacetRescale.edge m :=
    (north x).and Iff.rfl
  have capPair : e.MapsPair (northRim k m) (poleCapLevel k m r) := by
    intro z; rw [cap,north,act]; exact hC.facet ⟨z.val.2,z.2.2⟩
  have edgePair : e.MapsPair (northRimEdge k m) (poleCapEdge k m r) := by
    intro z; rw [edge,northE,act]; exact hC.rim ⟨z.val.2,z.2.2⟩
  let d := (e.trans a.val).trans e.symm
  obtain ⟨K,tr,blocks⟩ := a.property.blocks
  have hd : IsBlockRim d := by
    refine ⟨fun x => ?_,(side.trans a.property.side).trans side.symm,K,tr,fun s hs => ((base _).trans (blocks s hs)).trans (base _).symm⟩
    change e.toHomeomorph.symm (a.val.toHomeomorph (e.toHomeomorph _)) = _
    rw [ez,a.property.zero]; exact e.toHomeomorph.symm_apply_eq.2 (ez x).symm
  have dn : d.MapsPair (northRim k m) (northRim k m) := (capPair.trans hcap).trans capPair.symm
  have de : d.MapsPair (northRimEdge k m) (northRimEdge k m) := (edgePair.trans hedge).trans edgePair.symm
  obtain ⟨b,hb⟩ := exists_north_block_correction ⟨d,hd⟩ dn de (fun x => by
    let z := rimNorthPoint (zeroOfRim x m)
    have hz : z.val.2=northPole m := rfl
    change e.toHomeomorph.symm (a.val.toHomeomorph (e.toHomeomorph z))=z
    rw [ep z hz,pole z hz]; exact e.toHomeomorph.symm_apply_eq.2 (ep z hz).symm)
  exact ⟨b,remove_conjugation con hb⟩

/-- A block change fixing the north-pole section pointwise admits an actual one-rank
correction on its original rim. The ambient cap comparison is removed from the answer. -/
theorem exists_north_block_correction_of_fixed_pole (hm : 0 < m) (δ : BlockRim k (m+1))
    (pole : ∀ z : diskRim k (m+1), z.val.2=northPole m → δ.val.toHomeomorph z=z) :
    ∃ b : BlockRim k m, RimExtends ((stabilizeLast b.val).trans δ.val) := by
  obtain ⟨r,⟨H,a,ha,hc,he,hp⟩,hr⟩ := ((eventually_align_pole_caps δ pole).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨C,hC,hn⟩ := FacetRescale.exists_concordant hm hr.1 hr.2
  obtain ⟨b,J,hJ⟩ := correction_of_aligned_cap hC hn a hc he hp
  refine ⟨b,J.trans H.symm,fun x => ?_⟩
  let y := (stabilizeLast b.val).toHomeomorph x
  apply congrArg Subtype.val (show H.toHomeomorph.symm (J.toHomeomorph (rimInProduct x)) = rimInProduct (δ.val.toHomeomorph y) from ?_)
  exact H.toHomeomorph.symm_apply_eq.2 (Subtype.ext ((hJ x).trans (ha y)))

end TopComb.MW.LinearFrame.LML
