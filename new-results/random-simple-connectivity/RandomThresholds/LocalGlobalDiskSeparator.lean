import RandomThresholds.LocalGlobalDiskEuler

/-! Complete the balanced square-root separator on the actual disk face
family by capping it. All combinatorial sphere assumptions are proved:
closed incidence, primal connectivity, dual connectivity, and Euler
count. The topology not yet addressed is the disk hulls and surgery.
-/

namespace RandomThresholds.LocalGlobal
open Finset TopComb

namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- Old subsets preserve their actual coface counts after lifting. -/
theorem capped_degree_lift_subset (S : Finset (Finset (Fin D.n))) (e : Finset (Fin D.n)) :
    D.cappedIncidence.degree (S.image D.liftFace) (D.liftFace e) = D.incidence.degree S e := by
  classical
  have heq : (S.image D.liftFace).filter (fun f => D.liftFace e ∈ f.powersetCard 2) =
      (S.filter fun f => e ∈ f.powersetCard 2).image D.liftFace := by
    ext f
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hf⟩
      exact ⟨t,⟨ht,D.lift_side_iff.mp hf⟩,rfl⟩
    · rintro ⟨t,⟨ht,hf⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,D.lift_side_iff.mpr hf⟩
  change ((S.image D.liftFace).filter (fun f => D.liftFace e ∈ f.powersetCard 2)).card =
    (S.filter fun f => e ∈ f.powersetCard 2).card
  rw [heq,card_image_of_injective _ D.liftFace_inj]

theorem capped_degree_spoke_subset (S : Finset (Finset (Fin D.n))) (i : Fin (b+3)) :
    D.cappedIncidence.degree (S.image D.liftFace) (D.spoke i) = 0 := by
  classical
  have hzero : (S.image D.liftFace).filter (fun f => D.spoke i ∈ f.powersetCard 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    obtain ⟨t,_,rfl⟩ := mem_image.mp hf
    exact D.spoke_not_side_lift i t he
  change ((S.image D.liftFace).filter (fun f => D.spoke i ∈ f.powersetCard 2)).card = 0
  rw [hzero,card_empty]

/-- Lifting an old face region preserves its boundary exactly, not merely
up to parity. -/
theorem capped_boundary_lift (S : Finset (Finset (Fin D.n))) :
    D.cappedIncidence.boundary (S.image D.liftFace) = (D.incidence.boundary S).image D.liftFace := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he,hdeg⟩ := mem_filter.mp he
    change e ∈ sizeFaces D.cappedComplex 2 at he
    rw [D.capped_edges] at he
    rcases mem_union.mp he with h | h
    · obtain ⟨e0,he0,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨e0,mem_filter.mpr ⟨he0,by rwa [D.capped_degree_lift_subset] at hdeg⟩,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [D.capped_degree_spoke_subset] at hdeg
      contradiction
  · intro he
    obtain ⟨e0,he0,rfl⟩ := mem_image.mp he
    obtain ⟨he1,hdeg⟩ := mem_filter.mp he0
    refine mem_filter.mpr ⟨?_,by rwa [D.capped_degree_lift_subset]⟩
    change D.liftFace e0 ∈ sizeFaces D.cappedComplex 2
    rw [D.capped_edges]
    exact mem_union_left _ (mem_image.mpr ⟨e0,he1,rfl⟩)

theorem old_subset_lift (S : Finset (Finset (Fin D.n))) (hS : S ⊆ D.incidence.faces) :
    S.image D.liftFace ⊆ D.cappedIncidence.faces := by
  intro f hf
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
  change D.liftFace t ∈ sizeFaces D.cappedComplex 3
  rw [D.capped_triangles]
  exact mem_union_left _ (mem_image.mpr ⟨t,hS ht,rfl⟩)

theorem fan_mem_faces (i : Fin (b+3)) : D.fan i ∈ D.cappedIncidence.faces := by
  change D.fan i ∈ sizeFaces D.cappedComplex 3
  rw [D.capped_triangles]
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem fan_adj_next (i : Fin (b+3)) :
    D.cappedIncidence.Adj D.cappedIncidence.faces (D.fan i) (D.fan (i+1)) := by
  refine ⟨D.fan_mem_faces i,D.fan_mem_faces _,D.spoke (i+1),?_,?_,?_⟩
  · change D.spoke (i+1) ∈ sizeFaces D.cappedComplex 2
    rw [D.capped_edges]
    exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_univ _,rfl⟩)
  · exact (D.spoke_side_fan_iff _ _).mpr (Or.inr rfl)
  · exact (D.spoke_side_fan_iff _ _).mpr (Or.inl rfl)

theorem fan_reachable (i : Fin (b+3)) : Relation.ReflTransGen
    (D.cappedIncidence.Adj D.cappedIncidence.faces) (D.fan 0) (D.fan i) := by
  have h : ∀ k : ℕ, Relation.ReflTransGen (D.cappedIncidence.Adj D.cappedIncidence.faces)
      (D.fan 0) (D.fan (Fin.ofNat (b+3) k)) := by
    intro k
    induction k with
    | zero => simpa only [Fin.ofNat_zero] using (Relation.ReflTransGen.refl : Relation.ReflTransGen _ (D.fan 0) (D.fan 0))
    | succ k ih =>
      have heq : Fin.ofNat (b+3) k + 1 = Fin.ofNat (b+3) (k+1) := by rw [Fin.ofNat_add]; rfl
      rw [← heq]
      exact ih.tail (D.fan_adj_next _)
  have heq : Fin.ofNat (b+3) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [heq] using h i.val

theorem capped_closed (e : Finset (Fin (D.n+1))) (he : e ∈ D.cappedIncidence.edges) :
    D.cappedIncidence.degree D.cappedIncidence.faces e = 2 := D.capped_degree_closed e he

/-- The capped disk is dual-connected: all fan faces are joined, and a
component disjoint from the cap would be a nonempty zero-boundary family
of disk triangles, contradicting actual H_2=0. -/
theorem capped_dual_connected : D.cappedIncidence.DualConnected D.cappedIncidence.faces := by
  classical
  let A := D.cappedIncidence
  let R := A.Adj A.faces
  let Reach := Relation.ReflTransGen R (D.fan 0)
  have hsym : ∀ f g, R f g → R g f := by
    intro f g h
    exact ⟨h.2.1,h.1,h.2.2.choose,h.2.2.choose_spec.1,h.2.2.choose_spec.2.2,h.2.2.choose_spec.2.1⟩
  have hrev : ∀ f g, Relation.ReflTransGen R f g → Relation.ReflTransGen R g f := by
    intro f g h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (hsym _ _ h)).trans ih
  let S := D.incidence.faces.filter fun f => ¬ Reach (D.liftFace f)
  have hs : S ⊆ D.incidence.faces := filter_subset _ _
  have hLift : S.image D.liftFace ⊆ A.faces := D.old_subset_lift S hs
  have hb : D.incidence.boundary S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have he' : D.liftFace e ∈ A.boundary (S.image D.liftFace) := by
      rw [D.capped_boundary_lift]
      exact mem_image.mpr ⟨e,he,rfl⟩
    obtain ⟨heA,hdeg⟩ := mem_filter.mp he'
    have hSubpos : ((S.image D.liftFace).filter fun f => D.liftFace e ∈ A.sides f).Nonempty :=
      card_pos.mp (by change 0 < A.degree (S.image D.liftFace) (D.liftFace e); omega)
    have hComplement : A.degree (A.faces \ S.image D.liftFace) (D.liftFace e) = 1 := by
      have hsum := A.degree_union (S:=S.image D.liftFace) (T:=A.faces \ S.image D.liftFace) disjoint_sdiff (D.liftFace e)
      rw [union_sdiff_of_subset hLift,D.capped_closed _ heA,hdeg] at hsum
      omega
    have hComppos : ((A.faces \ S.image D.liftFace).filter fun f => D.liftFace e ∈ A.sides f).Nonempty :=
      card_pos.mp (by change 0 < A.degree (A.faces \ S.image D.liftFace) (D.liftFace e); omega)
    obtain ⟨f,hf⟩ := hSubpos
    obtain ⟨g,hg⟩ := hComppos
    obtain ⟨hf,hef⟩ := mem_filter.mp hf
    obtain ⟨hg,heg⟩ := mem_filter.mp hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    have hn := (mem_filter.mp ht).2
    have hAdj : R g (D.liftFace t) := ⟨(mem_sdiff.mp hg).1,hLift hf,_,heA,heg,hef⟩
    have hgn : ¬ Reach g := fun h => hn (h.tail hAdj)
    have hgmem := (mem_sdiff.mp hg).1
    change g ∈ sizeFaces D.cappedComplex 3 at hgmem
    rw [D.capped_triangles] at hgmem
    rcases mem_union.mp hgmem with hgmem | hgmem
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hgmem
      exact (mem_sdiff.mp hg).2 (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hgn⟩,rfl⟩)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hgmem
      exact hgn (D.fan_reachable i)
  have hzero := D.boundary_empty_implies_empty hs hb
  have hreach : ∀ f ∈ A.faces, Reach f := by
    intro f hf
    change f ∈ sizeFaces D.cappedComplex 3 at hf
    rw [D.capped_triangles] at hf
    rcases mem_union.mp hf with hf | hf
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
      by_contra hn
      have h : t ∈ S := mem_filter.mpr ⟨ht,hn⟩
      simp [hzero] at h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      exact D.fan_reachable i
  intro f hf g hg
  exact (hrev _ _ (hreach f hf)).trans (hreach g hg)

/-- The actual disk face family admits the balanced recursive separator on
its lift into the genuine simplicial cap. Every old face region has the
same perimeter before and after lifting. No geometric separator or
Euler count is assumed. -/
theorem exists_capped_balanced_tree (m : ℕ) (hm : 72900 ≤ m)
    (S : Finset (Finset (Fin D.n))) (hS : S ⊆ D.incidence.faces) :
    ∃ t : FaceSplitTree D.cappedIncidence (S.image D.liftFace), FaceSplitTree.Balanced m 135 t := by
  exact simplex_exists_balanced_tree D.cappedComplex D.capped_degree_le_two D.capped_closed
    D.capped_primal_connected D.capped_dual_connected ⟨D.fan 0,D.fan_mem_faces 0⟩
    (D.capped_euler D.disk_euler) D.apex m hm _ (D.old_subset_lift S hS)

end DiskDomain
end RandomThresholds.LocalGlobal
