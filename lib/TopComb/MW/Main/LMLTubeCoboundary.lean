module

public import TopComb.MW.Main.LMLTubeStableOpen

@[expose] public section

/-!
# A geometric stable coboundary for the two actual annular charts

Externally stabilize each original-rank chart by the physical vertical
coordinates and the sphere-and-time coordinates of graph straightening. Both
change into one global stable chart on neighborhoods of their entire angular
footprints. Equality of the resulting stable coordinates is exactly equality
under the original transition together with equality of each added coordinate.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

section Lift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {N : Set F}

/-- The physical vertical coordinates and the extra sphere-and-time coordinates
are kept as separate factors in the two local products. -/
def withStabilizers (v k : ℕ) (ε : ℝ) (S : Set E) :=
  (S ×ˢ closedBall (0 : V v) (ε/2)) ×ˢ closedBall (0 : (V (k+1)) × ℝ) 1

theorem exists_externalChart (v k : ℕ) (ε : ℝ) (e : PLEquiv U N) :
    ∃ m : PLEquiv (withStabilizers v k ε U) (withStabilizers v k ε N), ∀ u,
      (m.toHomeomorph u).val = (((e.toHomeomorph ⟨u.val.1.1,u.2.1.1⟩).val,u.val.1.2),u.val.2) := by
  obtain ⟨a,ha⟩ := exists_product_map e (PLEquiv.refl (closedBall (0 : V v) (ε/2)))
  obtain ⟨b,hb⟩ := exists_product_map a (PLEquiv.refl (closedBall (0 : (V (k+1)) × ℝ) 1))
  exact ⟨b,fun u => (hb u).trans (Prod.ext (ha ⟨u.val.1,u.2.1⟩) rfl)⟩

/-- External stabilization of a specific coordinate chart. -/
def externalChart (v k : ℕ) (ε : ℝ) (e : PLEquiv U N) : PLEquiv (withStabilizers v k ε U) (withStabilizers v k ε N) :=
  (exists_externalChart v k ε e).choose

theorem externalChart_apply (v k : ℕ) (ε : ℝ) (e : PLEquiv U N) (u : withStabilizers v k ε U) :
    ((externalChart v k ε e).toHomeomorph u).val = (((e.toHomeomorph ⟨u.val.1.1,u.2.1.1⟩).val,u.val.1.2),u.val.2) :=
  (exists_externalChart v k ε e).choose_spec u

end Lift

section Common

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {W : Set F} {A C : Set G}

/-- Change from a local chart to common coordinates on their full overlap. -/
def comparison (e : PLEquiv U A) (c : PLEquiv W C) :
    PLEquiv (overlapDomain e (A∩C)) (overlapDomain c (A∩C)) :=
  (exists_overlapChange e c inter_subset_left inter_subset_right).choose

theorem comparison_realizes (e : PLEquiv U A) (c : PLEquiv W C) (u : overlapDomain e (A∩C)) :
    (e.toHomeomorph ⟨u.val,e.symm.image_subset _ u.2⟩ : G) =
    c.toHomeomorph ⟨((comparison e c).toHomeomorph u).val,c.symm.image_subset _ ((comparison e c).toHomeomorph u).2⟩ :=
  (exists_overlapChange e c inter_subset_left inter_subset_right).choose_spec u

end Common

section Annulus

variable {d ni nr k p : ℕ} {D : SurgeryData d ni nr k} {J : (V (k+1)) × ℝ → V nr}
variable {H K : Set (V (k+1))}

private abbrev lifted (G : ContinuedStableChart D J)
    (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1))
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :=
  externalChart (d-nr) k G.ε (P.coordinates hJ hi)

/-- The change from a hemisphere's externally stabilized product to the global stable coordinates. -/
def NormalBallPatch.toStable (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1))
    (G : ContinuedStableChart D J) (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :=
  comparison (externalChart (d-nr) k G.ε (P.coordinates hJ hi)) G.chart

private theorem lifted_sub (G : ContinuedStableChart D J)
    (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1)) :
    withStabilizers (d-nr) k G.ε P.ambient ⊆ stableSlice D G.ε := fun _ h =>
  ⟨⟨P.ambient_sub h.1.1,closedBall_subset_ball (half_lt_self G.ε_pos) h.1.2⟩,mem_univ _⟩

private theorem lifted_around (G : ContinuedStableChart D J)
    (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1))
    {x} (hx : x ∈ H) : withStabilizers (d-nr) k G.ε P.ambient ∈ 𝓝[stableSlice D G.ε] ((J (x,1),0),0) :=
  nhdsWithin_prod (nhdsWithin_prod (P.around _ ⟨x,hx,rfl⟩).1
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos G.ε_pos))))
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ one_pos))

/-- Both coordinate descriptions of the stable comparison contain a uniform
neighborhood of the whole angular footprint, including time and every normal
coordinate. -/
theorem NormalBallPatch.stable_comparison_margin (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1))
    (G : ContinuedStableChart D J) (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k))
    (hc : IsCompact H) (hs : H ⊆ CubeBd (k+1)) :
    let e := externalChart (d-nr) k G.ε (P.coordinates hJ hi)
    let C := withStabilizers (d-nr) k G.ε P.ambient ∩ G.carrier
    ∃ δ : ℝ, 0 < δ ∧
      cthickening δ ((((H ×ˢ ({1}:Set ℝ)) ×ˢ ({0}:Set (V p))) ×ˢ ({0}:Set (V (d-nr)))) ×ˢ ({0}:Set ((V (k+1))×ℝ))) ∩
        withStabilizers (d-nr) k G.ε (continuedBase k ×ˢ Cube p) ⊆ overlapDomain e C ∧
      cthickening δ (((H ×ˢ ({1}:Set ℝ)) ×ˢ ({1/2}:Set ℝ)) ×ˢ ({0}:Set (V ni))) ∩ stableParameter k ni G.r ⊆
        overlapDomain G.chart C := by
  let e := lifted G P hJ hi
  let C := withStabilizers (d-nr) k G.ε P.ambient ∩ G.carrier
  have tpos : (1:ℝ) ∈ Ioo 0 2 := by constructor <;> norm_num
  have physical (x) (hx : x ∈ H) : C ∈ 𝓝[stableSlice D G.ε] ((J (x,1),0),0) :=
    inter_mem (lifted_around G P hx) (G.around x (hs hx) 1 tpos)
  obtain ⟨a,ha,ha'⟩ := exists_relative_margin (S:=withStabilizers (d-nr) k G.ε (continuedBase k ×ˢ Cube p))
    (T:=overlapDomain e C) ((((hc.prod isCompact_singleton).prod isCompact_singleton).prod isCompact_singleton).prod isCompact_singleton)
    (fun u hu => by
      obtain ⟨⟨⟨⟨x,t⟩,w⟩,v⟩,s⟩ := u
      obtain ⟨⟨⟨⟨hx,rfl : t=1⟩,rfl : w=0⟩,rfl : v=0⟩,rfl : s=0⟩ := hu
      have hb := P.paramBase_around hJ hs hx
      have hz : (x,(1:ℝ)) ∈ P.paramBase := mem_of_mem_nhdsWithin (s:=continuedBase k) ⟨hs hx,by norm_num⟩ hb
      let u : withStabilizers (d-nr) k G.ε (P.paramBase ×ˢ Cube p) :=
        ⟨((((x,1),0),0),0),⟨⟨hz,mem_closedBall_self zero_le_one⟩,mem_closedBall_self (half_pos G.ε_pos).le⟩,mem_closedBall_self zero_le_one⟩
      have ev : (e.toHomeomorph u).val = ((J (x,1),0),0) :=
        (externalChart_apply _ _ _ _ _).trans (Prod.ext (Prod.ext (P.coordinates_zero hJ hi hz) rfl) rfl)
      exact nhdsWithin_le_of_mem (nhdsWithin_prod (nhdsWithin_prod (nhdsWithin_prod hb self_mem_nhdsWithin) self_mem_nhdsWithin)
        self_mem_nhdsWithin) (overlapDomain_mem_nhds e (lifted_sub G P) u (ev ▸ physical x hx)))
  obtain ⟨b,hb,hb'⟩ := exists_relative_margin (S:=stableParameter k ni G.r) (T:=overlapDomain G.chart C)
    (((hc.prod isCompact_singleton).prod isCompact_singleton).prod isCompact_singleton) (fun u hu => by
      obtain ⟨⟨⟨x,t⟩,s⟩,v⟩ := u
      obtain ⟨⟨⟨hx,rfl : t=1⟩,rfl : s=1/2⟩,rfl : v=0⟩ := hu
      have hz : (x,1) ∈ continuedBase k := ⟨hs hx,by norm_num⟩
      exact overlapDomain_mem_nhds G.chart G.maps _ (G.center _ hz ▸ physical x hx))
  exact ⟨min a b,lt_min ha hb,(inter_subset_inter_left _ (cthickening_mono (min_le_left a b) _)).trans ha',
    (inter_subset_inter_left _ (cthickening_mono (min_le_right a b) _)).trans hb'⟩

/-- On the overlap of the two hemispheres, the changes to the *same* global
coordinates identify precisely the original physical chart change, acting as
the identity on each added coordinate. This is the stable coboundary identity. -/
theorem stabilized_coboundary (G : ContinuedStableChart D J)
    (P : NormalBallPatch k p (rimFootprint J H) (J '' continuedBase k) (D.M ∩ ball 0 1))
    (Q : NormalBallPatch k p (rimFootprint J K) (J '' continuedBase k) (D.M ∩ ball 0 1))
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hi : InjOn J (continuedBase k)) :
    let e := P.coordinates hJ hi
    let f := Q.coordinates hJ hi
    let a := externalChart (d-nr) k G.ε e
    let b := externalChart (d-nr) k G.ε f
    let A := withStabilizers (d-nr) k G.ε P.ambient ∩ G.carrier
    let B := withStabilizers (d-nr) k G.ε Q.ambient ∩ G.carrier
    ∀ (u : overlapDomain a A) (v : overlapDomain b B),
      ((P.toStable G hJ hi).toHomeomorph u).val = ((Q.toStable G hJ hi).toHomeomorph v).val ↔
      (e.toHomeomorph ⟨u.val.1.1,(a.symm.image_subset _ u.2).1.1⟩ : V nr) =
        f.toHomeomorph ⟨v.val.1.1,(b.symm.image_subset _ v.2).1.1⟩ ∧ u.val.1.2 = v.val.1.2 ∧ u.val.2 = v.val.2 := by
  intro e f a b A B u v
  have eu := comparison_realizes a G.chart u
  have fv := comparison_realizes b G.chart v
  have eq : ((P.toStable G hJ hi).toHomeomorph u).val = ((Q.toStable G hJ hi).toHomeomorph v).val ↔
      (a.toHomeomorph ⟨u.val,a.symm.image_subset A u.2⟩).val = (b.toHomeomorph ⟨v.val,b.symm.image_subset B v.2⟩).val := by
    rw [eu,fv]
    exact ⟨fun h => congrArg (fun z => (G.chart.toHomeomorph z).val) (Subtype.ext h),
      fun h => congrArg Subtype.val (G.chart.toHomeomorph.injective (Subtype.ext h))⟩
  apply eq.trans
  change ((externalChart _ _ _ e).toHomeomorph _).val = ((externalChart _ _ _ f).toHomeomorph _).val ↔ _
  rw [externalChart_apply,externalChart_apply,Prod.mk.injEq,Prod.mk.injEq,and_assoc]

end Annulus

end TopComb.MW.LinearFrame.LML
