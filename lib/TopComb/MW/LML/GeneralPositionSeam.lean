module

public import TopComb.MW.LML.Assembly
public import TopComb.MW.LML.GeneralPositionSheet
public import TopComb.MW.LML.UpperCut
public import TopComb.MW.LinearFrame.Cap.PLTools

@[expose] public section

/-!
# The prescribed disk on the top face of the cut

The chart of the fixed sheet supplies the seam disk. Injectivity and its exact
trace with the slice manifold show that the moving sheet touches this disk
precisely on its PL boundary.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML LinearFrame.Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- The prescribed disk on the seam, including its location in the lower face,
its precise moving-sheet trace, and its disjointness from all other sheets. -/
theorem exists_seamDisk (Q : FixedChart T) (C : CutCoordinates D)
    (hcore : ∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x) :
    let v := C.map (1 / 2, 0)
    let S := D.u '' CubeBd (k + 1)
    ∃ B : Set ((Fin nr → ℝ) × (Fin (d - nr) → ℝ)), IsPLBallE (k + 1) B ∧
      plBoundary (k + 1) B = S ×ˢ {v} ∧ B ∩ D.fi '' Cube ni = S ×ˢ {v} ∧
      B ⊆ lowerMap Q C.toVerticalCut '' (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2}) ∧
      B ⊆ C.exterior ∧ B ⊆ Prod.snd ⁻¹' {v} ∧ Disjoint B D.others := by
  let v := C.map (1 / 2, 0)
  let S := D.u '' CubeBd (k + 1)
  let J (x : Fin (k + 1) → ℝ) : QPoint k D.q' D.β := (x, 0, 0)
  let f (x : Fin (k + 1) → ℝ) := (Q.map (J x), v)
  have hJ : MapsTo J (Cube (k + 1)) (qBox k D.q' D.β) := fun x hx => ⟨
    (mem_closedBall_zero_iff.1 hx).trans (by norm_num), by simp [J], by simp [J]⟩
  have hf : TauCeti.IsPLOn f (Cube (k + 1)) := (Q.pl.isPLOn.comp
    ((isPLOn_id _).prodMk ((Cap.isPLOn_const 0 _).prodMk (Cap.isPLOn_const 0 _))) hJ).prodMk (Cap.isPLOn_const v _)
  have hfi : InjOn f (Cube (k+1)) := by
    intro x hx y hy h
    exact congrArg Prod.fst (Q.inj (hJ hx) (hJ hy) (Prod.mk.inj h).1)
  let φ := PLEquiv.ofInjOn (isCell_closedBall _).isCompactPolyhedron hf hfi
  have hfS (x) (hx : x ∈ CubeBd (k+1)) : Q.map (J x) = D.u x := by
    rw [show Q.map (J x) = T.tube (x, 0) from Q.ribbon (x,0) ⟨hx, mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)⟩]
    simpa [hcore x hx] using T.ray ⟨x, hx⟩ 0 ⟨le_rfl, by norm_num⟩
  have hfr : f '' CubeBd (k+1) = S ×ˢ {v} := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, (hfS x hx).symm⟩, rfl⟩
    · rcases p with ⟨p, y⟩
      rintro ⟨⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, Prod.ext (hfS x hx) rfl⟩
  have hbd : plBoundary (k + 1) (f '' Cube (k+1)) = S ×ˢ {v} := by
    rw [φ.plBoundary_target (isPLBall_closedBall _), plBoundary_closedBall, ← hfr]
    ext y
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,he.symm⟩, fun ⟨x,hx,he⟩ => ⟨⟨x,sphere_subset_closedBall hx⟩,hx,he.symm⟩⟩
  have hvU : v ∈ D.U := interior_subset (C.fits (x := (1/2,0))
    (show (1 / 2, 0) ∈ cutBox D.ca from ⟨⟨by norm_num, le_rfl⟩, mem_closedBall_self (by norm_num)⟩)).1
  have hface : f '' Cube (k+1) ⊆ lowerMap Q C.toVerticalCut ''
      (modelBox k D.q' D.ca D.β ∩ {z | z.s = 1 / 2}) := by
    rintro _ ⟨x,hx,rfl⟩
    let z : D.ModelPt := (1/2, x, 0, 0, 0)
    have hz : z ∈ modelBox k D.q' D.ca D.β := ⟨by norm_num [z, Pt.s], by norm_num [z, Pt.s],
      (mem_closedBall_zero_iff.1 hx).trans (by norm_num), by simp [z, Pt.y], by simp [z, Pt.a], by simp [z, Pt.b]⟩
    exact ⟨z, ⟨hz,rfl⟩,rfl⟩
  refine ⟨f '' Cube (k+1), (isPLBall_closedBall _).of_plEquiv φ, hbd, Subset.antisymm ?_ ?_, hface,
    hface.trans ((C.lower_image_inter_exterior Q).symm ▸ inter_subset_right), ?_, disjoint_left.2 ?_⟩
  · rintro p ⟨⟨x,hx,rfl⟩, hy⟩
    have hm := (D.vert _ (ball_subset_closedBall (Q.mapsTo (hJ hx))) _ hvU).1 hy
    have hr : x ∈ CubeBd (k+1) := mem_sphere_zero_iff_norm.2 ((Q.mem_slice_iff (hJ hx)).1 hm).2
    exact hfr ▸ mem_image_of_mem _ hr
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := hfr.symm ▸ hp
    exact ⟨mem_image_of_mem _ (sphere_subset_closedBall hx),
      (D.vert _ (ball_subset_closedBall (Q.mapsTo (hJ (sphere_subset_closedBall hx)))) _ hvU).2
      ((hfS x hx).symm ▸ (D.u_mem hx).1)⟩
  · rintro _ ⟨x,_,rfl⟩
    rfl
  · rintro _ ⟨x,hx,rfl⟩ ho
    exact D.not_mem_others_of_slab (ball_subset_closedBall (Q.mapsTo (hJ hx))) hvU (Q.off _ (hJ hx)) ho

end TopComb.MW.LML
