module

public import TopComb.MW.LML.TubeEquatorCup

@[expose] public section

/-! # Filling the equatorial clutching map from its spherical side -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric TauCeti UKCollar

variable {k m : ℕ}
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Filling the transition on its spherical corner suffices to fill the entire
compact rim map with its prescribed parametrization. -/
theorem rimExtends_of_side (f : PLEquiv (diskRim k m) (diskRim k m))
    (s : PLEquiv (Cube (k+1) ×ˢ CubeBd m) (Cube (k+1) ×ˢ CubeBd m))
    (act : ∀ x : diskRim k m, ∀ h : x.val.2 ∈ CubeBd m,
      (s.toHomeomorph ⟨x.val,sphere_subset_closedBall x.2.1,h⟩).val=(f.toHomeomorph x).val) : RimExtends f := by
  let P := Cube (k+1) ×ˢ Cube m
  let S := Cube (k+1) ×ˢ CubeBd m
  let R := diskRim k m
  have pr : IsCompactPolyhedron R := isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _) (isCell_closedBall _).isCompactPolyhedron
  have ps : IsCompactPolyhedron S := isCompactPolyhedron_prod (isCell_closedBall _).isCompactPolyhedron (TopComb.MW.L4.isCompactPolyhedron_sphere _)
  have bp := blockProduct_ball_boundary (isPLBall_closedBall (k+1)) (isPLBall_closedBall m)
  have eqn : k+1+m=k+m+1 := by omega
  have hb : IsPLBallE (k+m+1) P := eqn ▸ bp.1
  have bd : R ∪ S=plBoundary (k+m+1) P := by
    ext z
    by_cases h : z ∈ P
    · rw [← eqn,(bp.2 ⟨z,h⟩),plBoundary_closedBall,plBoundary_closedBall]
      change _ ∧ _ ∨ _ ∧ _ ↔ _
      rw [and_iff_left h.2,and_iff_right h.1]
    · exact iff_of_false (fun v => h (v.elim (fun hz => diskRim_subset (k:=k) (p:=m) hz) (fun hz => ⟨hz.1,sphere_subset_closedBall hz.2⟩)))
        (fun v => h (plBoundary_subset _ _ v))
  obtain ⟨b,bf,_⟩ := PLEquiv.exists_union pr ps f s (fun z hr hs => (act ⟨z,hr⟩ hs.2).symm) (by
    intro y hy
    obtain ⟨x,hx⟩ := f.toHomeomorph.surjective ⟨y,hy.1⟩
    have hs := ((diskRim_maps_side f) x).1 (by rw [hx]; exact ⟨hy.1.1,hy.2.2⟩)
    exact ⟨x,x.2,⟨sphere_subset_closedBall x.2.1,hs.2⟩,(congrArg Subtype.val hx).symm⟩)
  obtain ⟨H,hH⟩ := PLEquiv.exists_extend_plBoundary hb hb (b.cast bd bd)
  refine ⟨H,fun x => ?_⟩
  rw [hH _ (bd.le (Or.inl x.2)),PLEquiv.cast_apply,bf _ x.2]

/-- Compress the boundary shell into the base collar and read an exact lower
spherical-side filling inside the sphere of the next normal cube. -/
theorem rimExtends_of_cup_motion {f : PLEquiv (diskRim k m) (diskRim k m)} {r : ℝ} (hr : r<1)
    (e : PLEquiv (Cube (k+1) ×ˢ CubeBd m) (cup k m r))
    (edge : ∀ z : Cube (k+1) ×ˢ CubeBd m, z.val.1 ∈ CubeBd (k+1) → (e.toHomeomorph z).val=north z.val)
    (G : PLEquiv (side k m) (side k m)) (mark : G.MapsPair (cup k m r) (cup k m r))
    (act : ∀ x : diskRim k m, x.val.2 ∈ CubeBd m →
      (G.toHomeomorph ⟨north x.val,face_mem (sphere_subset_closedBall x.2.1) x.2.2⟩).val = north (f.toHomeomorph x).val) : RimExtends f := by
  have sub := cup_sub_side (k:=k) (m:=m) hr.le
  let g := G.restrictPair sub sub mark
  let s := (e.trans g).trans e.symm
  apply rimExtends_of_side f s
  intro x hx
  let u : Cube (k+1) ×ˢ CubeBd m := ⟨x.val,sphere_subset_closedBall x.2.1,hx⟩
  let v := f.toHomeomorph x
  have hy := ((diskRim_maps_side f) x).2 ⟨x.2.1,hx⟩
  let w : Cube (k+1) ×ˢ CubeBd m := ⟨v.val,sphere_subset_closedBall v.2.1,hy.2⟩
  suffices s.toHomeomorph u=w from congrArg Subtype.val this
  apply e.toHomeomorph.symm_apply_eq.2
  apply Subtype.ext
  change (g.toHomeomorph (e.toHomeomorph u)).val=(e.toHomeomorph w).val
  rw [G.restrictPair_apply,edge w v.2.1]
  have eq : (⟨(e.toHomeomorph u).val,sub (e.toHomeomorph u).2⟩ : side k m) =
      ⟨north x.val,face_mem (sphere_subset_closedBall x.2.1) x.2.2⟩ := Subtype.ext (edge u x.2.1)
  rw [eq]
  exact act x hx

end TopComb.MW.LinearFrame.LML.TubeEquator
