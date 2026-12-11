module

public import TopComb.MW.Main.LMLTubeWallGerm
public import TopComb.MW.LML.TubeHemisphereGlueShift

@[expose] public section

/-! # A shifted wall in the actual pair of physical annular normal charts -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti

local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "Param" => fun k p : ℕ => (V (k+1) × ℝ) × V p

variable {k p n : ℕ} {J : V (k+1) × ℝ → V n} {M : Set (V n)}
variable {H K : Set (V (k+1))}


/-- The full cap chart, the actual common transition, and its compact restriction
to the same angular wall. Off the wall its local action preserves the strict sides. -/
structure PhysicalWall (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J K) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) (t : ℝ) where
  inside : t ∈ Ioo (-1) 1
  correction : PLEquiv (Q.paramBase ×ˢ Cube p) (Q.paramBase ×ˢ Cube p)
  change : PLEquiv (overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient)) (overlapDomain (Q.coordinates hJ hi) (P.ambient ∩ Q.ambient))
  preserves : correction.MapsPair (overlapDomain (Q.coordinates hJ hi) (P.ambient ∩ Q.ambient))
    (overlapDomain (Q.coordinates hJ hi) (P.ambient ∩ Q.ambient))
  fixes : ∀ z (hz : z∈Q.paramBase), (correction.toHomeomorph ⟨(z,0),hz,mem_closedBall_self zero_le_one⟩).val=(z,0)
  physical : ∀ z : overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient), ((P.coordinates hJ hi).toHomeomorph ⟨z.val,(P.coordinates hJ hi).symm.image_subset (P.ambient ∩ Q.ambient) z.2⟩ : V n) =
    (correction.symm.trans (Q.coordinates hJ hi)).toHomeomorph ⟨(change.toHomeomorph z).val,(Q.coordinates hJ hi).symm.image_subset _ (change.toHomeomorph z).2⟩
  zero : ∀ z : overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient), z.val.2=0 → (change.toHomeomorph z).val=z.val
  near : ∀ x ∈ (angularRibbonCut k inside).main ∩ (angularRibbonCut k inside).cap,
    overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient) ∩ overlapDomain (Q.coordinates hJ hi) (P.ambient ∩ Q.ambient) ∈
      𝓝[continuedBase k ×ˢ Cube p] ((x,1),0)
  sides : ∀ z : overlapDomain (P.coordinates hJ hi) (P.ambient ∩ Q.ambient), z.val.2=0 → ∀ᶠ y in 𝓝 z,
    (angularHeight k y.val.1.1≤t ↔ angularHeight k (change.toHomeomorph y).val.1.1≤t) ∧
    (angularHeight k y.val.1.1<t ↔ angularHeight k (change.toHomeomorph y).val.1.1<t)
  wall : TubeWall.Germ t change

/-- Every sufficiently small positive shift of the original cut gives a marked
physical transition with a two-sided compact germ over its entire new wall. -/
theorem eventually_physicalWall {t : ℝ} (ht : t∈Ioo (-1) 1)
    (P : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).main) (J '' continuedBase k) M)
    (Q : NormalBallPatch k p (rimFootprint J (angularRibbonCut k ht).cap) (J '' continuedBase k) M)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Nonempty (PhysicalWall P Q hJ hi (t+ε)) := by
  let e := P.coordinates hJ hi
  let f := Q.coordinates hJ hi
  let C := P.ambient ∩ Q.ambient
  let S := overlapDomain e C
  let T := overlapDomain f C
  let a := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (k+1) => ℝ) (Fin.last k)).comp (ContinuousLinearMap.fst ℝ (V (k+1)) ℝ)
  obtain ⟨δ,hδ,margin,large⟩ := (angularRibbonCut k ht).eventually_angularTransition P Q hJ hi a
    (isPLOn_continuousAffineMap a.toContinuousAffineMap _) t
  filter_upwards [large,Ioo_mem_nhdsGT (lt_min hδ (sub_pos.2 ht.2))] with ε hε he
  obtain ⟨U,g,pres,fix,physical,zero,sides⟩ := hε
  have pos := he.1
  have small := he.2.trans_le (min_le_left _ _)
  have intv : t+ε ∈ Ioo (-1) 1 := ⟨by linarith [ht.1],by linarith [he.2.trans_le (min_le_right _ _)]⟩
  have diff : |(t+ε)-t|<δ := by simpa only [add_sub_cancel_left,abs_of_pos pos] using small
  have around (x) (hx : x ∈ (angularRibbonCut k intv).main ∩ (angularRibbonCut k intv).cap) :
      S ∩ T ∈ 𝓝[continuedBase k ×ˢ Cube p] ((x,1),0) :=
    mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (sub_pos.2 diff))) self_mem_nhdsWithin)
      (angularRibbonCut_shiftedWall_margin ht intv diff margin hx)
  have cpoly := P.proper.1.1.isCompactPolyhedron'.inter Q.proper.1.1.isCompactPolyhedron'
  obtain ⟨G⟩ := TubeWall.exists_germ intv (overlapDomain_poly e cpoly inter_subset_left) (overlapDomain_poly f cpoly inter_subset_right)
    (fun _ hz => ⟨(e.symm.image_subset C hz).1.1,(e.symm.image_subset C hz).2⟩)
    (fun _ hz => ⟨(f.symm.image_subset C hz).1.1,(f.symm.image_subset C hz).2⟩) g zero (fun y h => by
      obtain ⟨⟨z,w⟩,hz⟩ := y
      change w=0 at h
      subst w
      exact (P.zero_overlap hJ hi (C:=C) inter_subset_left z).2 ((Q.zero_overlap hJ hi (C:=C) inter_subset_right z).1 hz))
    (fun x hx => around _ ((mem_angularRibbon_wall intv).2 ⟨(snoc_angular_rim intv).2 hx,Fin.snoc_last ..⟩)) sides
  exact ⟨⟨intv,U,g,pres,fix,physical,zero,around,sides,G⟩⟩

end TopComb.MW.LinearFrame.LML
