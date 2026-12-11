module

public import TopComb.MW.LML.BlockStabilizeLast
public import TopComb.MW.LML.BlockEndpointCoordinates
public import TopComb.MW.LML.BlockFiberChart

@[expose] public section

/-! # The effect of repeated stabilization in disk coordinates

Separating the annulus direction and all the vertical directions gives the
same unit-radius action as the addition of trailing coordinates on the rim.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {k s : ℕ}

/-- Restrict the normal coordinate to its first s entries. -/
def rimPrefix (r : ℕ) (x : diskRim k (s+r)) : diskRim k s :=
  ⟨(x.val.1,fun i => x.val.2 (i.castAdd r)),x.2.1,
    mem_closedBall_iff_abs.2 (fun i => mem_closedBall_iff_abs.1 x.2.2 (i.castAdd r))⟩

theorem stabilizeMany_coords (a : PLEquiv (diskRim k s) (diskRim k s)) (r : ℕ)
    (z : diskRim k (s+r)) :
    let x := a.toHomeomorph (rimPrefix r z)
    let y := (stabilizeMany a r).toHomeomorph z
    y.val.1 = x.val.1 ∧ (∀ i : Fin s, y.val.2 (i.castAdd r) = x.val.2 i) ∧
      (∀ j : Fin r, y.val.2 (j.natAdd s) = z.val.2 (j.natAdd s)) := by
  induction r with
  | zero => exact ⟨rfl,fun _ => rfl,fun j => Fin.elim0 j⟩
  | succ r ih =>
    let f := stabilizeMany a r
    let y := (stabilizeLast f).toHomeomorph z
    obtain ⟨h0,h1,ht⟩ := ih (rimInit z)
    have hh := rimInit_stabilizeLast f z
    have hfst := congrArg (fun u : diskRim k (s+r) => u.val.1) hh
    have hcoord (i : Fin (s+r)) := congrArg (fun u : diskRim k (s+r) => u.val.2 i) hh
    refine ⟨hfst.trans h0,fun i => (hcoord (i.castAdd r)).trans (h1 i),?_⟩
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact last_stabilizeLast f z
    · exact (hcoord (j.natAdd s)).trans (ht j)

/-- In split coordinates the changed block acts on the first s normal directions.
The distinguished longitudinal coordinate and all vertical coordinates survive. -/
theorem stabilizeMany_rawAxes (a : PLEquiv (diskRim k s) (diskRim k s)) (ca : ℕ)
    (w : diskRim k (s+1+ca)) :
    let l := rimInit (rimPrefix ca w)
    let x := a.toHomeomorph l
    let y := (stabilizeMany (stabilizeLast a) ca).toHomeomorph w
    y.val.1 = x.val.1 ∧ rawAxes s ca y.val.2 =
      ((rawAxes s ca w.val.2).1,(rawAxes s ca w.val.2).2.1,x.val.2) := by
  let b := (stabilizeLast a).toHomeomorph (rimPrefix ca w)
  have first := rimInit_stabilizeLast a (rimPrefix ca w)
  obtain ⟨base,leftCoordinates,rightCoordinates⟩ := stabilizeMany_coords (stabilizeLast a) ca w
  refine ⟨base.trans (congrArg (fun u : diskRim k s => u.val.1) first),Prod.ext (funext rightCoordinates) ?_⟩
  refine Prod.ext ((leftCoordinates (Fin.last s)).trans (last_stabilizeLast a _)) (funext fun i => ?_)
  exact (leftCoordinates i.castSucc).trans (congrArg (fun u : diskRim k s => u.val.2 i) first)

/-- The ray-coordinate change identifies the actual surgery action with adding
a longitudinal and then ca vertical identity coordinates. Values of the base
component are tracked throughout. -/
theorem stabilizedChart_intertwines (c : RayCoordinates (s+1)) (a : BlockRim k s) (ca : ℕ)
    (z : diskRim k (s+1+ca)) :
    let g := rimFiberMap k (stabilizedChart c ca)
    g.toHomeomorph (((c.change a.radiusChange).onDiskRim ca).toHomeomorph z) =
      (stabilizeMany (stabilizeLast a.val) ca).toHomeomorph (g.toHomeomorph z) := by
  let G := stabilizedChart c ca
  let w := (rimFiberMap k G).toHomeomorph z
  let l := rimInit (rimPrefix ca w)
  let m := a.val.toHomeomorph l
  let v := split (q:=s+1) (ca:=ca) ((2:ℝ) • z.val.2)
  let u := c.equiv v.1
  have wx : w.val.1 = z.val.1 := by
    change ((rimFiberMap k G).toHomeomorph z).val.1 = _
    rw [rimFiberMap_apply]
  have wy : w.val.2 = (G.toHomeomorph ⟨z.val.2,z.2.2⟩).val := congrArg Prod.snd (rimFiberMap_apply G z)
  have wax : rawAxes s ca w.val.2 = (1/2:ℝ) • (v.2,u.1,u.2) := by
    rw [wy]
    exact stabilizedChart_axes c _
  have l₂ : (2:ℝ) • l.val.2 = u.2 := by
    have h := congrArg (fun q : V ca × ℝ × V s => q.2.2) wax
    change l.val.2 = (1/2:ℝ) • u.2 at h
    rw [h,smul_smul]
    norm_num
  let d := rimDilation k s
  have dl : (d.toHomeomorph l).val = (z.val.1,u.2) := Prod.ext wx l₂
  have changeMap : a.radiusChange.map (z.val.1,u.2) = (m.val.1,(2:ℝ) • m.val.2) := by
    rw [← dl,a.radiusChange_apply]
    change (d.toHomeomorph (a.val.toHomeomorph (d.toHomeomorph.symm (d.toHomeomorph l)))).val = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  let t := ((c.change a.radiusChange).onDiskRim ca).toHomeomorph z
  obtain ⟨tx,ty⟩ := (c.change a.radiusChange).onDiskRim_coords z
  change t.val.1 = (a.radiusChange.map (z.val.1,u.2)).1 at tx
  change split ((2:ℝ) • t.val.2) = (c.equiv.symm (u.1,(a.radiusChange.map (z.val.1,u.2)).2),v.2) at ty
  rw [changeMap] at tx ty
  have tr : rawRay c ca ((2:ℝ) • t.val.2) = (v.2,u.1,(2:ℝ) • m.val.2) := by
    change ((split (q:=s+1) ((2:ℝ) • t.val.2)).2,c.equiv (split (q:=s+1) ((2:ℝ) • t.val.2)).1) = _
    rw [ty,Equiv.apply_symm_apply]
  obtain ⟨ax,ay⟩ := stabilizeMany_rawAxes a.val ca w
  apply Subtype.ext
  change ((rimFiberMap k G).toHomeomorph t).val = _
  rw [rimFiberMap_apply]
  refine Prod.ext (tx.trans ax.symm) ((rawAxes s ca).injective ?_)
  rw [stabilizedChart_axes,ay,wax,tr]
  change ((1/2:ℝ) • v.2,(1/2:ℝ) • u.1,(1/2:ℝ) • (2:ℝ) • m.val.2) =
    ((1/2:ℝ) • v.2,(1/2:ℝ) • u.1,m.val.2)
  rw [smul_smul]
  norm_num

end TopComb.MW.LinearFrame.LML
