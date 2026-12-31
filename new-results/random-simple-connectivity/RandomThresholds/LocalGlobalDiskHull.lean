import RandomThresholds.LocalGlobalHull

/-! In the actual capped disk, use the cap fan to select the outside
component. All hole and hull faces then belong to the old disk, and all
of their boundaries are actual simple cycles by the disk separator's
Euler and parity proof. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

noncomputable abbrev oldFaces := D.incidence.faces.image D.liftFace

theorem oldFaces_subset_capped : D.oldFaces ⊆ D.cappedIncidence.faces := D.old_subset_lift _ subset_rfl

theorem fan_not_old (i : Fin (b+3)) : D.fan i ∉ D.oldFaces := by
  intro h
  obtain ⟨s,_,hs⟩ := mem_image.mp h
  exact D.apex_not_mem_liftFace s (hs.symm ▸ mem_insert_self _ _)

/-- In the complement of any old face region, the entire connected outer
fan remains in one dual component. -/
theorem fan_reachable_avoiding {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces) (i : Fin (b+3)) :
    Relation.ReflTransGen (D.cappedIncidence.Adj (D.cappedIncidence.faces \ S)) (D.fan 0) (D.fan i) := by
  have hfan (i : Fin (b+3)) : D.fan i ∈ D.cappedIncidence.faces \ S :=
    mem_sdiff.mpr ⟨D.fan_mem_faces i,fun h => D.fan_not_old i (hS h)⟩
  have h : ∀ k : ℕ, Relation.ReflTransGen (D.cappedIncidence.Adj (D.cappedIncidence.faces \ S))
      (D.fan 0) (D.fan (Fin.ofNat (b+3) k)) := by
    intro k
    induction k with
    | zero => simpa only [Fin.ofNat_zero] using (Relation.ReflTransGen.refl : Relation.ReflTransGen _ (D.fan 0) (D.fan 0))
    | succ k ih =>
      have heq : Fin.ofNat (b+3) k + 1 = Fin.ofNat (b+3) (k+1) := by rw [Fin.ofNat_add]; rfl
      rw [← heq]
      exact ih.tail ⟨hfan _,hfan _,(D.fan_adj_next _).2.2⟩
  simpa only [show Fin.ofNat (b+3) i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] using h i.val

/-- The actual outside component contains the entire added fan. -/
noncomputable def outsideComponent (S : Finset (Finset (Fin (D.n+1)))) : Finset (Finset (Fin (D.n+1))) :=
  D.cappedIncidence.component (D.cappedIncidence.faces \ S) (D.fan 0)

theorem outsideComponent_fan_mem {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces) (i : Fin (b+3)) :
    D.fan i ∈ D.outsideComponent S := D.cappedIncidence.mem_component.mpr
    ⟨mem_sdiff.mpr ⟨D.fan_mem_faces i,fun h => D.fan_not_old i (hS h)⟩,D.fan_reachable_avoiding hS i⟩

/-- Outer-hull decomposition of an actual nonempty connected region of
the capped disk's old triangles. -/
noncomputable def diskHull (S : Finset (Finset (Fin (D.n+1)))) (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) : D.cappedIncidence.HullData S :=
  D.cappedIncidence.hullData D.capped_closed D.capped_dual_connected (hS.trans D.oldFaces_subset_capped)
    hs hne (D.cappedIncidence.component_mem_components (mem_sdiff.mpr
      ⟨D.fan_mem_faces 0,fun h => D.fan_not_old 0 (hS h)⟩))

/-- The filled hull contains no new fan triangle. -/
theorem diskHull_old {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) : (D.diskHull S hS hne hs).hull ⊆ D.oldFaces := by
  intro f hf
  rw [(D.diskHull S hS hne hs).hull_eq] at hf
  obtain ⟨hf,hnot⟩ := mem_sdiff.mp hf
  change f ∈ sizeFaces D.cappedComplex 3 at hf
  rw [D.capped_triangles] at hf
  rcases mem_union.mp hf with hf | hf
  · exact hf
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact False.elim (hnot (D.outsideComponent_fan_mem hS i))

/-- Every hole has only disk triangles and strictly smaller area than the
original disk, because it excludes the nonempty original region. -/
theorem diskHull_hole_old_proper {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) {U : Finset (Finset (Fin (D.n+1)))}
    (hU : U ∈ (D.diskHull S hS hne hs).holes) : U ⊆ D.oldFaces ∧ U.card < D.area := by
  let H := D.diskHull S hS hne hs
  have hu : U ⊆ H.hull := fun f hf => H.hull_union ▸ mem_union_right _ (mem_biUnion.mpr ⟨U,hU,hf⟩)
  have hUold := hu.trans (D.diskHull_old hS hne hs)
  refine ⟨hUold,?_⟩
  obtain ⟨f,hf⟩ := hne
  have hne' : U ≠ D.oldFaces := fun h => disjoint_left.mp (H.hole_disjoint_region U hU) hf (h.symm ▸ hS hf)
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUold,hne'⟩)
  have hcard : D.oldFaces.card = D.area := card_image_of_injective _ D.liftFace_inj
  rwa [hcard] at hlt

/-- Every hole boundary is a genuine simple cycle of actual capped domain
edges. All these edges, like the hole triangles, are old domain edges. -/
theorem diskHull_hole_cycle {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) {U : Finset (Finset (Fin (D.n+1)))}
    (hU : U ∈ (D.diskHull S hS hne hs).holes) :
    let C := D.cappedIncidence.boundary U
    ∃ (v : ↥(C.biUnion id)) (p : (edgeFamilyGraph C).Walk v v), p.IsCycle ∧ walkLabels C p = C := by
  let H := D.diskHull S hS hne hs
  have hold := (D.diskHull_hole_old_proper hS hne hs hU).1
  exact simplex_dual_bond_is_cycle D.cappedComplex D.capped_degree_le_two D.capped_closed
    D.capped_primal_connected D.capped_dual_connected (D.capped_euler D.disk_euler) D.apex
    (hold.trans D.oldFaces_subset_capped) (H.hole_nonempty U hU)
    ⟨D.fan 0,mem_sdiff.mpr ⟨D.fan_mem_faces 0,fun h => D.fan_not_old 0 (hold h)⟩⟩
    (H.hole_connected U hU) (H.hole_complement_connected U hU)

/-- The filled outer hull likewise has a genuine single simple cycle
boundary. -/
theorem diskHull_outer_cycle {S : Finset (Finset (Fin (D.n+1)))} (hS : S ⊆ D.oldFaces)
    (hne : S.Nonempty) (hs : D.cappedIncidence.DualConnected S) :
    let C := D.cappedIncidence.boundary (D.diskHull S hS hne hs).hull
    ∃ (v : ↥(C.biUnion id)) (p : (edgeFamilyGraph C).Walk v v), p.IsCycle ∧ walkLabels C p = C := by
  let H := D.diskHull S hS hne hs
  have hU := (D.diskHull_old hS hne hs).trans D.oldFaces_subset_capped
  have hUn : H.hull.Nonempty := by
    rw [H.hull_union]
    exact hne.mono subset_union_left
  have hcomp : D.cappedIncidence.faces \ H.hull = H.outside := by
    rw [H.hull_eq]
    have hsub := (D.cappedIncidence.components_subsets H.outside_mem).trans sdiff_subset
    ext f
    simp only [mem_sdiff,not_and,not_not]
    exact ⟨fun h => h.2 h.1,fun h => ⟨hsub h,fun _ => h⟩⟩
  exact simplex_dual_bond_is_cycle D.cappedComplex D.capped_degree_le_two D.capped_closed
    D.capped_primal_connected D.capped_dual_connected (D.capped_euler D.disk_euler) D.apex hU hUn
    (hcomp.symm ▸ D.cappedIncidence.components_nonempty H.outside_mem) H.hull_connected
    (hcomp.symm ▸ H.outside_connected)

end DiskDomain
end RandomThresholds.LocalGlobal
