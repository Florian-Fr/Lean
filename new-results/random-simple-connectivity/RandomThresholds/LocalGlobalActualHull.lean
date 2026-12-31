import RandomThresholds.LocalGlobalDiskBoundaryPair

/-! Convert the exact finite outer hull and proper holes of the capped disk
into actual marked triangulated disk domains, with exact area/perimeter
and original domain labels. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

noncomputable def pullTriangles (S : Finset (Finset (Fin (D.n+1)))) : Finset (Finset (Fin D.n)) := by
  classical exact D.incidence.faces.filter fun f => D.liftFace f ∈ S

theorem pullTriangles_subset (S : Finset (Finset (Fin (D.n+1)))) : D.pullTriangles S ⊆ D.incidence.faces :=
  filter_subset _ _

theorem pullTriangles_image {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces) :
    (D.pullTriangles S).image D.liftFace = S := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp ht).2
  · intro hf
    obtain ⟨t,ht,heq⟩ := mem_image.mp (hS hf)
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,heq.symm ▸ hf⟩,heq⟩

theorem pullTriangles_card {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces) :
    (D.pullTriangles S).card = S.card := by
  rw [← card_image_of_injective _ D.liftFace_inj,D.pullTriangles_image hS]

theorem pullTriangles_perimeter {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces) :
    D.incidence.perimeter (D.pullTriangles S) = D.cappedIncidence.perimeter S := by
  have heq := congrArg Finset.card (D.capped_boundary_lift (D.pullTriangles S))
  rw [D.pullTriangles_image hS,card_image_of_injective _ D.liftFace_inj] at heq
  exact heq.symm

/-- Actual adjacency of two old lifted faces comes from an old side. -/
theorem lift_adj_pull {S : Finset (Finset (Fin (D.n+1)))} {f g : Finset (Fin D.n)}
    (hf : f ∈ D.pullTriangles S) (hg : g ∈ D.pullTriangles S)
    (h : D.cappedIncidence.Adj S (D.liftFace f) (D.liftFace g)) : D.incidence.Adj (D.pullTriangles S) f g := by
  obtain ⟨_,_,e,he,hfe,hge⟩ := h
  change e ∈ sizeFaces D.cappedComplex 2 at he
  rw [D.capped_edges] at he
  rcases mem_union.mp he with he | he
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact ⟨hf,hg,t,ht,D.lift_side_iff.mp hfe,D.lift_side_iff.mp hge⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact False.elim (D.spoke_not_side_lift i f hfe)

/-- A dual-connected old region in the cap pulls back to a dual-connected
face family in the original disk. -/
theorem pullTriangles_dualConnected {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hc : D.cappedIncidence.DualConnected S) : D.incidence.DualConnected (D.pullTriangles S) := by
  intro f hf g hg
  have hFor : ∀ x ∈ S, ∃ t ∈ D.pullTriangles S, D.liftFace t = x := by
    intro x hx
    have hx' : x ∈ (D.pullTriangles S).image D.liftFace := (D.pullTriangles_image hS).symm ▸ hx
    exact mem_image.mp hx'
  have hLift : ∀ z, Relation.ReflTransGen (D.cappedIncidence.Adj S) (D.liftFace f) z →
      ∀ t ∈ D.pullTriangles S, D.liftFace t = z → Relation.ReflTransGen (D.incidence.Adj (D.pullTriangles S)) f t := by
    intro z h
    induction h with
    | refl =>
      intro t ht heq
      have : t = f := D.liftFace_inj heq
      subst t
      exact .refl
    | @tail x y _ h ih =>
      intro t ht heq
      obtain ⟨a,ha,haeq⟩ := hFor x h.1
      exact (ih a ha haeq).tail (D.lift_adj_pull ha ht (haeq.symm ▸ heq.symm ▸ h))
  exact hLift _ (hc _ (mem_filter.mp hf).2 _ (mem_filter.mp hg).2) g hg rfl

/-- Every nonempty dual bond entirely in old disk faces gives an actual
marked subdisk, precisely the pullback of the lifted region. -/
theorem actualSubdisk_of_cappedBond {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hc : D.cappedIncidence.DualConnected S)
    (hco : D.cappedIncidence.DualConnected (D.cappedIncidence.faces \ S)) :
    ∃ c : ℕ, ∃ d : D.ActualSubdisk (D.pullTriangles S) c,
      d.domain.area = S.card ∧ d.domain.perimeter = D.cappedIncidence.perimeter S := by
  have hs := D.pullTriangles_subset S
  have hne' : (D.pullTriangles S).Nonempty := card_pos.mp (by rw [D.pullTriangles_card hS]; exact card_pos.mpr hne)
  have hmin := D.old_boundary_minimal_even hs ((D.pullTriangles_image hS).symm ▸ hc) (by rwa [D.pullTriangles_image hS])
  obtain ⟨c,⟨d⟩⟩ := D.exists_actualSubdisk hs hne' (D.pullTriangles_dualConnected hS hc) hmin
  exact ⟨c,d,d.area_eq.trans (D.pullTriangles_card hS),d.perimeter_eq.trans (D.pullTriangles_perimeter hS)⟩

/-- All proper holes of a connected old face region are actual subdisks,
with exact areas smaller than the original disk and exact perimeter. -/
theorem diskHull_actual_hole {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) {U : Finset (Finset (Fin (D.n+1)))}
    (hU : U ∈ (D.diskHull S hS hne hs).holes) :
    ∃ c : ℕ, ∃ d : D.ActualSubdisk (D.pullTriangles U) c,
      d.domain.area = U.card ∧ d.domain.area < D.area ∧ d.domain.perimeter = D.cappedIncidence.perimeter U := by
  let H := D.diskHull S hS hne hs
  have h := D.diskHull_hole_old_proper hS hne hs hU
  obtain ⟨c,d,ha,hp⟩ := D.actualSubdisk_of_cappedBond h.1 (H.hole_nonempty U hU)
    (H.hole_connected U hU) (H.hole_complement_connected U hU)
  exact ⟨c,d,ha,ha ▸ h.2,hp⟩

/-- The filled hull itself is a genuine marked subdisk. -/
theorem diskHull_actual_hull {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) :
    let H := D.diskHull S hS hne hs
    ∃ c : ℕ, ∃ d : D.ActualSubdisk (D.pullTriangles H.hull) c,
      d.domain.area = H.hull.card ∧ d.domain.perimeter = D.cappedIncidence.perimeter H.hull := by
  let H := D.diskHull S hS hne hs
  have hUn : H.hull.Nonempty := by rw [H.hull_union]; exact hne.mono subset_union_left
  have hcomp : D.cappedIncidence.faces \ H.hull = H.outside := by
    rw [H.hull_eq,sdiff_sdiff_self_left,inter_eq_right.mpr]
    exact (D.cappedIncidence.components_subsets H.outside_mem).trans sdiff_subset
  exact D.actualSubdisk_of_cappedBond (D.diskHull_old hS hne hs) hUn H.hull_connected (hcomp.symm ▸ H.outside_connected)

end DiskDomain
end RandomThresholds.LocalGlobal
