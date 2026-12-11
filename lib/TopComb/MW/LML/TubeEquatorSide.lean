module

public import TopComb.MW.LML.BlockSectionMove
public import TopComb.MW.LML.BlockStabilizeLast
public import TopComb.MW.LML.BlockFacetGauge

@[expose] public section

/-! # Removing one stabilizing direction from an equatorial clutching map

An extension across the next normal cube has a spherical side. Its pole disk
can be straightened while keeping the entire exterior rim pointwise prescribed.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar
open TopComb.MW.LML.BlockHorn
local notation "V" => fun n : ℕ => Fin n → ℝ

namespace TubeEquator

variable {k m : ℕ}

/-- Restriction of a level-preserving PL isotopy to its top level. -/
private theorem exists_top_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    (H : PLEquiv (X ×ˢ times) (X ×ˢ times))
    (time : ∀ z : X ×ˢ times, (H.toHomeomorph z).val.2=z.val.2) :
    ∃ h : PLEquiv X X, ∀ x : X, (h.toHomeomorph x).val=
      (H.toHomeomorph ⟨(x.val,1),x.2,zero_le_one,le_rfl⟩).val.1 := by
  let t : PLEquiv X (level X 1) := PLEquiv.ofInverse (fun x => (x,(1:ℝ))) Prod.fst
    ((isPLOn_id _).prodMk (isPLOn_const' 1 _)) (isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
    (fun _ hx => ⟨hx,rfl⟩) (fun _ hx => hx.1) (fun _ _ => rfl) (fun _ hx => Prod.ext rfl hx.2.symm)
  have mark : H.MapsPair (level X 1) (level X 1) := fun z =>
    (and_iff_right (H.toHomeomorph z).2.1).trans (by rw [time];exact (and_iff_right z.2.1).symm)
  let U := H.restrictPair top_subset top_subset mark
  exact ⟨(t.trans U).trans t.symm,fun x => congrArg Prod.fst (H.restrictPair_apply top_subset top_subset mark (t.toHomeomorph x))⟩

/-- A self-map of the spherical side fixing the rim pole can be changed to fix
its entire marked disk, with precisely its original values on every rim point. -/
theorem exists_fix_pole {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d n : ℕ}
    {B : Set E} {S : Set F} (dim : d ≤ n) (codim : 3 ≤ n+1) (hB : IsPLBallE d B)
    (hS : IsPLSphere (n+1) S) {p : F} (hp : p ∈ S) (g : PLEquiv (B ×ˢ S) (B ×ˢ S))
    (side : g.MapsPair (plBoundary d B ×ˢ S) (plBoundary d B ×ˢ S))
    (fixed : ∀ x : B, x.val ∈ plBoundary d B → (g.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = (x.val,p)) :
    ∃ G : PLEquiv (B ×ˢ S) (B ×ˢ S),
      (∀ z : B ×ˢ S, z.val.1 ∈ plBoundary d B → G.toHomeomorph z = g.toHomeomorph z) ∧
      ∀ x : B, (G.toHomeomorph ⟨(x.val,p),x.2,hp⟩).val = (x.val,p) := by
  obtain ⟨H,time,_,wall,track⟩ := exists_straighten_block_section dim codim hB hS hp g side fixed
  obtain ⟨h,form⟩ := exists_top_map H time
  refine ⟨g.trans h,fun z hz => ?_,fun x => (form _).trans (track x)⟩
  apply Subtype.ext
  exact (form _).trans (congrArg (fun a => a.val.1) (wall _ ((side z).2 ⟨hz,z.2.2⟩).1))

private theorem last_sphere {y : V (m+1)} (hy : y ∈ Cube (m+1)) :
    y ∈ CubeBd (m+1) ↔ Fin.init y ∈ CubeBd m ∨ |y (Fin.last m)|=1 := by
  have h := mem_closedBall_iff_abs.1 hy
  have hi := mem_closedBall_iff_abs.1 ((mem_cube_split_last _).1 hy).1
  constructor
  · intro hs
    obtain ⟨j,hj⟩ := (mem_sphere_iff_exists.1 hs).2
    exact Fin.lastCases (motive := fun j => |y j|=1 → _) Or.inr
      (fun j hj => Or.inl (mem_sphere_iff_exists.2 ⟨hi,j,hj⟩)) j hj
  · rintro (hs|ht)
    · obtain ⟨j,hj⟩ := (mem_sphere_iff_exists.1 hs).2
      exact mem_sphere_iff_exists.2 ⟨h,j.castSucc,hj⟩
    · exact mem_sphere_iff_exists.2 ⟨h,Fin.last m,ht⟩

abbrev side (k m : ℕ) := Cube (k+1) ×ˢ CubeBd (m+1)
abbrev corner (k m : ℕ) := CubeBd (k+1) ×ˢ CubeBd (m+1)

private theorem stabilize_corner (f : PLEquiv (diskRim k m) (diskRim k m))
    (mark : f.MapsPair (CubeBd (k+1) ×ˢ CubeBd m) (CubeBd (k+1) ×ˢ CubeBd m))
    (x : diskRim k (m+1)) : ((stabilizeLast f).toHomeomorph x).val.2 ∈ CubeBd (m+1) ↔ x.val.2 ∈ CubeBd (m+1) := by
  have sp (u : diskRim k m) : (f.toHomeomorph u).val.2 ∈ CubeBd m ↔ u.val.2 ∈ CubeBd m :=
    (and_iff_right (f.toHomeomorph u).2.1).symm.trans ((mark u).trans (and_iff_right u.2.1))
  rw [last_sphere ((stabilizeLast f).toHomeomorph x).2.2,last_sphere x.2.2,stabilizeLast_apply]
  simp only [Fin.init_snoc,Fin.snoc_last,sp]

/-- A compact rim filling induces a filling of the spherical side, whose
boundary is the given change on the entire corner. -/
theorem exists_sphericalSide_of_filling {f : PLEquiv (diskRim k m) (diskRim k m)}
    (corner_iff : ∀ x : diskRim k m, (f.toHomeomorph x).val.2 ∈ CubeBd m ↔ x.val.2 ∈ CubeBd m)
    (filling : RimExtends f) :
    ∃ F : PLEquiv (Cube (k+1) ×ˢ CubeBd m) (Cube (k+1) ×ˢ CubeBd m),
      F.MapsPair (CubeBd (k+1) ×ˢ CubeBd m) (CubeBd (k+1) ×ˢ CubeBd m) ∧
      ∀ z : Cube (k+1) ×ˢ CubeBd m, ∀ h : z.val.1 ∈ CubeBd (k+1),
        (F.toHomeomorph z).val = (f.toHomeomorph ⟨z.val,h,sphere_subset_closedBall z.2.2⟩).val := by
  obtain ⟨G,gwall⟩ := filling
  let P := Cube (k+1) ×ˢ Cube m
  let S := Cube (k+1) ×ˢ CubeBd m
  have wall := TopComb.MW.LML.mapsPair_of_extends G f diskRim_subset (fun z h => gwall ⟨z,h⟩)
  have face (x : P) : (G.toHomeomorph x).val.1 ∈ CubeBd (k+1) ↔ x.val.1 ∈ CubeBd (k+1) :=
    (and_iff_left (G.toHomeomorph x).2.2).symm.trans ((wall x).trans (and_iff_left x.2.2))
  have sub : S ⊆ P := Set.prod_mono_right sphere_subset_closedBall
  have sm : G.MapsPair (S) (S) := by
    intro z
    refine (and_iff_right (G.toHomeomorph z).2.1).trans (Iff.trans ?_ (and_iff_right z.2.1).symm)
    by_cases h : z.val.1 ∈ CubeBd (k+1)
    · let x : diskRim k m := ⟨z.val,h,z.2.2⟩
      rw [show (G.toHomeomorph z).val=(f.toHomeomorph x).val from gwall x]
      exact corner_iff x
    · have bd := G.image_plBoundary (cupProduct_ball (k:=k) (q:=m) (ca:=0)) z
      rw [cupProduct_boundary_iff (q:=m) (ca:=0) (G.toHomeomorph z).2,
        cupProduct_boundary_iff (q:=m) (ca:=0) z.2,or_iff_right h,or_iff_right (mt (face z).1 h)] at bd
      exact bd
  let F := G.restrictPair sub sub sm
  have fr (z : S) : (F.toHomeomorph z).val=(G.toHomeomorph ⟨z.val,sub z.2⟩).val := G.restrictPair_apply ..
  exact ⟨F,fun z => (and_iff_left (F.toHomeomorph z).2.2).trans
    (((fr z) ▸ face ⟨z.val,sub z.2⟩).trans (and_iff_left z.2.2).symm),
    fun z h => (fr z).trans (gwall ⟨z.val,h,sphere_subset_closedBall z.2.2⟩)⟩

/-- A stable filling restricts to the whole spherical side. Over the exterior
wall its value is the stabilized clutching map with its exact last coordinate. -/
theorem exists_side {f : PLEquiv (diskRim k m) (diskRim k m)}
    (mark : f.MapsPair (CubeBd (k+1) ×ˢ CubeBd m) (CubeBd (k+1) ×ˢ CubeBd m))
    (stable : RimExtends (stabilizeLast f)) : ∃ F : PLEquiv (side k m) (side k m),
    F.MapsPair (corner k m) (corner k m) ∧ ∀ z : side k m, ∀ h : z.val.1 ∈ CubeBd (k+1),
      (F.toHomeomorph z).val = ((stabilizeLast f).toHomeomorph ⟨z.val,h,sphere_subset_closedBall z.2.2⟩).val :=
  exists_sphericalSide_of_filling (stabilize_corner f mark) stable

/-- The side of a stable null extension can be chosen to fix the whole pole disk.
Its entire boundary map remains the original stabilized transition. -/
theorem exists_fixed_side {f : PLEquiv (diskRim k m) (diskRim k m)} (dim : k+2 ≤ m) (codim : 3 ≤ m)
    (zero : ∀ x : CubeBd (k+1), f.toHomeomorph (zeroOfRim x m) = zeroOfRim x m)
    (mark : f.MapsPair (CubeBd (k+1) ×ˢ CubeBd m) (CubeBd (k+1) ×ˢ CubeBd m))
    (stable : RimExtends (stabilizeLast f)) : ∃ (hp : northPole m ∈ CubeBd (m+1))
      (G : PLEquiv (side k m) (side k m)),
      (∀ z : side k m, ∀ h : z.val.1 ∈ CubeBd (k+1),
        (G.toHomeomorph z).val = ((stabilizeLast f).toHomeomorph ⟨z.val,h,sphere_subset_closedBall z.2.2⟩).val) ∧
      ∀ x : Cube (k+1), (G.toHomeomorph ⟨(x.val,northPole m),x.2,hp⟩).val = (x.val,northPole m) := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
  obtain ⟨F,fc,fw⟩ := exists_side mark stable
  have hp : northPole (j+1) ∈ CubeBd (j+2) := mem_sphere_iff_exists.2
    ⟨mem_closedBall_iff_abs.1 (snoc_mem_cube.2 ⟨mem_closedBall_self zero_le_one,by norm_num⟩),
      Fin.last _,by rw [northPole,Fin.snoc_last,abs_one]⟩
  have bdy := plBoundary_closedBall (k+1)
  have fixed (x : Cube (k+1)) (hx : x.val ∈ CubeBd (k+1)) :
      (F.toHomeomorph ⟨(x.val,northPole (j+1)),x.2,hp⟩).val = (x.val,northPole (j+1)) := by
    rw [fw _ hx]
    let u := zeroOfRim ⟨x.val,hx⟩ (j+1)
    change ((stabilizeLast f).toHomeomorph (rimNorthPoint u)).val = _
    rw [stabilizeLast_north,zero];rfl
  obtain ⟨G,gr,gp⟩ := exists_fix_pole (by omega : k+1 ≤ j) codim (isPLBall_closedBall (k+1))
    (isPLSphere_sphere (j+1)) hp F (bdy.symm ▸ fc) (bdy.symm ▸ fixed)
  exact ⟨hp,G,fun z h => (congrArg Subtype.val (gr z (bdy.symm ▸ h))).trans (fw z h),gp⟩

end TubeEquator
end TopComb.MW.LinearFrame.LML
