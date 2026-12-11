module

public import TopComb.MW.LML.FixedHandleHeight

@[expose] public section

/-!
# Cutting the fixed-sheet spine by a convex angular region

A closed half-space or a dividing hyperplane meets the parametrized spanning
disk in a convex cell. The corresponding part of the prescribed ribbon still
collapses fiberwise to its zero section, including the fibers over the cut.
Consequently the two cut spines and their common spine are each collapsible.
-/

noncomputable section
open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr}

namespace FixedHandleDisk

variable (P : FixedHandleDisk D) (T : ExtendedTube D A)

/-- Portion of the spanning disk in a prescribed angular set. -/
abbrev cap (K : Set (V (k+1))) : Set (V nr) :=
  {y | ∃ x : Cube (k+1), x.val ∈ Cube (k+1) ∩ K ∧ y = (P.chart.toHomeomorph x : V nr)}

/-- Corresponding full fibers of the original radius-two ribbon. -/
abbrev ribbonPart (T : ExtendedTube D A) (K : Set (V (k+1))) : Set (V nr) :=
  T.tube '' ((CubeBd (k+1) ∩ K) ×ˢ closedBall 0 2)

/-- The cut spine, including the whole fiber over every point on its cut. -/
abbrev piece (K : Set (V (k+1))) : Set (V nr) := ribbonPart T K ∪ P.cap K

variable {P T} (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
include hend

private theorem center_eq (x : CubeBd (k+1)) : T.tube (x,0) = D.u x := by
  simpa [hend x x.2] using T.ray x 0 ⟨by norm_num,by norm_num⟩

/-- The exact common part of the marked cap and the clipped ribbon. -/
theorem cap_inter_ribbon (K : Set (V (k+1))) : P.cap K ∩ ribbonPart T K = D.u '' (CubeBd (k+1) ∩ K) := by
  ext y
  constructor
  · rintro ⟨⟨w,_,rfl⟩,⟨⟨x,v⟩,⟨⟨hx,hK⟩,hv⟩,he⟩⟩
    have hdom : (x,v) ∈ tubeDomain k D.q' := ⟨hx,hv⟩
    obtain ⟨z,hz,ez⟩ := P.trace.le ⟨(P.chart.toHomeomorph w).2,he ▸ (T.mapsTo hdom).1⟩
    have eq : (z,(0:V D.q')) = (x,v) := T.inj ⟨hz,mem_closedBall_self (by norm_num)⟩ hdom
      ((center_eq (T:=T) hend ⟨z,hz⟩).trans (ez.trans he.symm))
    have e : z = x := congrArg Prod.fst eq
    exact ⟨z,⟨hz,e.symm ▸ hK⟩,ez⟩
  · rintro ⟨x,⟨hx,hK⟩,rfl⟩
    let w : Cube (k+1) := ⟨x,sphere_subset_closedBall hx⟩
    exact ⟨⟨w,⟨w.2,hK⟩,(P.boundary ⟨x,hx⟩).symm⟩,
      ⟨(x,0),⟨⟨hx,hK⟩,mem_closedBall_self (by norm_num)⟩,center_eq (T:=T) hend ⟨x,hx⟩⟩⟩

/-- Every nonempty convex polyhedral cut of the fixed-sheet spine collapses
onto its clipped cap, and then onto a single point. -/
theorem collapses_piece {K : Set (V (k+1))} (hK : IsConvexPolyhedron K) (hne : (Cube (k+1) ∩ K).Nonempty) :
    Collapses (P.piece T K) (P.cap K) ∧ ∃ p ∈ P.cap K, Collapses (P.piece T K) {p} := by
  let R := CubeBd (k+1) ∩ K
  have hR := (L4.isCompactPolyhedron_sphere (k+1)).inter_convexPolyhedron hK
  have c := collapses_prod_cube_zero hR (by norm_num : (0:ℝ) < 2) D.q'
  have hsub : R ×ˢ closedBall (0:V D.q') 2 ⊆ tubeDomain k D.q' := prod_mono_left inter_subset_left
  have ci := c.image (hR.isCompact.prod isCompact_singleton) (T.pl.mono hsub) (T.inj.mono hsub)
  have zeros : T.tube '' (R ×ˢ ({0} : Set (V D.q'))) = D.u '' R := by
    ext y
    constructor
    · rintro ⟨⟨x,v⟩,⟨hx,rfl : v=0⟩,rfl⟩
      exact ⟨x,hx,(center_eq (T:=T) hend ⟨x,hx.1⟩).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(x,0),⟨hx,rfl⟩,center_eq (T:=T) hend ⟨x,hx.1⟩⟩
  change Collapses (ribbonPart T K) (T.tube '' (R ×ˢ ({0} : Set (V D.q')))) at ci
  rw [zeros] at ci
  let Z := Cube (k+1) ∩ K
  let e := P.chart.restrictPair (show Z ⊆ Cube (k+1) from inter_subset_left) (P.chart.image_subset Z) (P.chart.mapsPair_image Z)
  have hZ := ((isCell_closedBall_zero 1).inter hK)
  have hcap := (isPLBall_of_isCell hZ hne).of_plEquiv e
  have meet := cap_inter_ribbon (P:=P) (T:=T) hend K
  have union := ci.union_right hcap.isCompactPolyhedron'.isClosed meet.le
  rw [union_eq_right.2 (meet.ge.trans inter_subset_left)] at union
  obtain ⟨p,hp,hpc⟩ := PairCollar.exists_collapses_of_isPLBall hcap
  exact ⟨union,p,hp,union.trans hpc⟩

omit hend

/-- The ambient height from `exists_height` cuts the physical spine exactly
at the prescribed angular values, for closed sides and for level sets alike. -/
theorem piece_eq_cut {f : V nr → ℝ} {u : V (k+1) → ℝ}
    (hc : ∀ x : Cube (k+1), f (P.chart.toHomeomorph x) = u x)
    (ht : ∀ z ∈ ribbonDomain k D.q' 3, f (T.tube z) = u z.1) (W : Set ℝ) :
    P.piece T (u ⁻¹' W) = P.piece T univ ∩ f ⁻¹' W := by
  ext y
  have ev (x : V (k+1)) (v : V D.q') (hx : x ∈ CubeBd (k+1)) (hv : v ∈ closedBall 0 2) :
      f (T.tube (x,v)) = u x := ht _ ⟨hx,closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3) hv⟩
  constructor
  · rintro (⟨⟨x,v⟩,⟨⟨hx,hw⟩,hv⟩,rfl⟩ | ⟨x,⟨_,hw⟩,rfl⟩)
    · refine ⟨Or.inl ⟨(x,v),⟨⟨hx,mem_univ _⟩,hv⟩,rfl⟩,?_⟩
      change f (T.tube (x,v)) ∈ W
      rwa [ev _ _ hx hv]
    · refine ⟨Or.inr ⟨x,⟨x.2,mem_univ _⟩,rfl⟩,?_⟩
      change f (P.chart.toHomeomorph x) ∈ W
      rwa [hc]
  · rintro ⟨(⟨⟨x,v⟩,⟨⟨hx,_⟩,hv⟩,rfl⟩ | ⟨x,_,rfl⟩),hw⟩
    · change f (T.tube (x,v)) ∈ W at hw
      rw [ev _ _ hx hv] at hw
      exact Or.inl ⟨(x,v),⟨⟨hx,hw⟩,hv⟩,rfl⟩
    · change f (P.chart.toHomeomorph x) ∈ W at hw
      rw [hc] at hw
      exact Or.inr ⟨x,⟨x.2,hw⟩,rfl⟩

end FixedHandleDisk
end TopComb.MW.LinearFrame.LML
