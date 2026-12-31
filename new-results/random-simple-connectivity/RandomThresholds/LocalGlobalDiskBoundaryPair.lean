import RandomThresholds.LocalGlobalActualSubdisk

/-! The original `DiskDomain` has the marked boundary-pair homeomorphism
as well, not just an unmarked disk homeomorphism. Derive minimal evenness
of its explicitly indexed boundary cycle, dual connectivity from H2=0,
and full realization coverage. Then apply the checked planar hull
recognition to the whole disk. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- The two edges of the actual boundary cycle through its vertex i. -/
theorem rim_incident_iff (i j : Fin (b+3)) : D.boundaryVertex (i+1) ∈ D.rim j ↔ j = i ∨ j = i+1 := by
  simp only [rim,mem_insert,mem_singleton]
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inr (D.boundary_inj h).symm
    · exact Or.inl (add_right_cancel (D.boundary_inj h)).symm
  · intro h
    rcases h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Every even subset of the injective boundary cycle is empty or all of
it. At each vertex exactly the two neighboring sides can occur, so
parity forces their membership to agree. -/
theorem rim_boundary_minimal_even (C : Finset (Finset (Fin D.n))) (hC : C ⊆ D.incidence.boundary D.incidence.faces)
    (heven : EvenEdges id C) : C = ∅ ∨ C = D.incidence.boundary D.incidence.faces := by
  classical
  let I := (univ : Finset (Fin (b+3))).filter fun i => D.rim i ∈ C
  have hImage : I.image D.rim = C := by
    ext e
    constructor
    · rintro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      have h := hC he
      change e ∈ (simplexIncidence D.complex D.degree_le_two).boundary (sizeFaces D.complex 3) at h
      rw [D.boundary_exact] at h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hstep : ∀ i : Fin (b+3), D.rim i ∈ C ↔ D.rim (i+1) ∈ C := by
    intro i
    have hp := heven (D.boundaryVertex (i+1))
    unfold parity at hp
    have hinj : Function.Injective D.rim := D.boundarySide_inj
    rw [← hImage,sum_image (fun i _ j _ h => hinj h)] at hp
    simp only [id_eq,D.rim_incident_iff] at hp
    rw [sum_boole] at hp
    have hEq : I.filter (fun j => j = i ∨ j = i+1) = I ∩ {i,i+1} := by ext j; simp
    rw [hEq] at hp
    have hp' : i ≠ i+1 := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_add_one] at hv
      by_cases hlast : i = Fin.last (b+2)
      · simp [hlast,Fin.val_last] at hv
      · simp [hlast] at hv
    have hmem (j : Fin (b+3)) : j ∈ I ↔ D.rim j ∈ C := by simp [I]
    rw [← hmem,← hmem]
    constructor
    · intro hi
      by_contra hn
      have heq : I ∩ {i,i+1} = {i} := by ext j; simp only [mem_inter,mem_insert,mem_singleton]; aesop
      rw [heq,card_singleton] at hp
      exact one_ne_zero hp
    · intro hi
      by_contra hn
      have heq : I ∩ {i,i+1} = {i+1} := by ext j; simp only [mem_inter,mem_insert,mem_singleton]; aesop
      rw [heq,card_singleton] at hp
      exact one_ne_zero hp
  have hall : ∀ i : ℕ, D.rim (Fin.ofNat (b+3) i) ∈ C ↔ D.rim 0 ∈ C := by
    intro i
    induction i with
    | zero => simp only [Fin.ofNat_zero]
    | succ k ih =>
      have heq : Fin.ofNat (b+3) k + 1 = Fin.ofNat (b+3) (k+1) := by rw [Fin.ofNat_add]; rfl
      rw [← heq]
      exact (hstep _).symm.trans ih
  have hall' (i : Fin (b+3)) : D.rim i ∈ C ↔ D.rim 0 ∈ C := by
    simpa only [show Fin.ofNat (b+3) i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] using hall i.val
  by_cases h0 : D.rim 0 ∈ C
  · apply Or.inr
    apply Subset.antisymm hC
    intro e he
    change e ∈ (simplexIncidence D.complex D.degree_le_two).boundary (sizeFaces D.complex 3) at he
    rw [D.boundary_exact] at he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (hall' i).mpr h0
  · apply Or.inl
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hImage.symm ▸ he)
    exact h0 ((hall' i).mp he)

/-- The original disk is dual-connected: each nonempty dual component
has a nonempty mod-two boundary, necessarily all of the boundary cycle.
Distinct components have disjoint boundaries, so there is just one. -/
theorem disk_dual_connected : D.incidence.DualConnected D.incidence.faces := by
  classical
  let A := D.incidence
  have hfaces : ∀ f ∈ A.faces, EvenEdges id (A.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces _ _).mp hf).2
  have hall : ∀ C ∈ A.components A.faces, A.boundary C = A.boundary A.faces := by
    intro C hC
    have hs := A.components_subsets hC
    have hEven := A.boundary_even id hfaces hs
    rcases D.rim_boundary_minimal_even (A.boundary C) (A.component_boundary_subset subset_rfl hC) hEven with h | h
    · exact False.elim ((A.components_nonempty hC).ne_empty (D.boundary_empty_implies_empty hs h))
    · exact h
  intro f hf g hg
  have hCf := A.component_mem_components hf
  have hCg := A.component_mem_components hg
  have hEq : A.component A.faces f = A.component A.faces g := by
    by_contra hn
    have hd := A.component_boundaries_disjoint subset_rfl hCf hCg hn
    rw [hall _ hCf,hall _ hCg] at hd
    exact disjoint_left.mp hd (D.rim_mem_boundary 0) (D.rim_mem_boundary 0)
  exact (A.mem_component.mp (hEq.symm ▸ A.self_mem_component hg)).2

/-- Every old vertex lies in an actual triangle. -/
theorem disk_vertex_in_triangle (v : Fin D.n) : ∃ f ∈ D.incidence.faces, v ∈ f := by
  classical
  have hne : ∃ w : Fin D.n, w ≠ v := by
    by_cases hv : v = D.boundaryVertex 0
    · exact ⟨D.boundaryVertex 1,fun h => (Ne.symm (Fin.zero_ne_one : (0 : Fin (b+3)) ≠ 1)) (D.boundary_inj (h.trans hv))⟩
    · exact ⟨D.boundaryVertex 0,Ne.symm hv⟩
  obtain ⟨w,hw⟩ := hne
  obtain ⟨p⟩ := D.primal_connected.preconnected v w
  have hex : ∃ x, (simplexGraph D.complex).Adj v x := by
    cases p with
    | nil => exact False.elim (hw rfl)
    | cons h _ => exact ⟨_,h⟩
  obtain ⟨x,hx⟩ := hex
  have he : ({v,x}:Finset (Fin D.n)) ∈ D.incidence.edges := (mem_sizeFaces _ _).mpr ⟨hx.2,card_pair hx.1⟩
  obtain ⟨f,hf⟩ : (D.incidence.faces.filter fun f => ({v,x}:Finset (Fin D.n)) ∈ D.incidence.sides f).Nonempty :=
    card_pos.mp (D.edge_in_triangle _ he)
  obtain ⟨hf,hs⟩ := mem_filter.mp hf
  exact ⟨f,hf,(mem_powersetCard.mp hs).1 (mem_insert_self _ _)⟩

/-- The carrier of all triangles is the entire disk realization. -/
theorem disk_regionCarrier_univ : D.regionCarrier D.incidence.faces = Set.univ := by
  ext x
  constructor
  · intro _; exact Set.mem_univ _
  · intro _
    have hs := D.complex.support_mem x
    have hn : 0 < x.val.support.card := card_pos.mpr (D.complex.isRelLowerSet_faces hs).1
    have hmax := D.dimension_two _ hs
    rcases (show x.val.support.card = 1 ∨ x.val.support.card = 2 ∨ x.val.support.card = 3 by omega) with h | h | h
    · obtain ⟨v,heq⟩ := card_eq_one.mp h
      obtain ⟨f,hf,hv⟩ := D.disk_vertex_in_triangle v
      exact ⟨f,hf,heq.symm ▸ singleton_subset_iff.mpr hv⟩
    · have he : x.val.support ∈ D.incidence.edges := (mem_sizeFaces _ _).mpr ⟨hs,h⟩
      obtain ⟨f,hf⟩ : (D.incidence.faces.filter fun f => x.val.support ∈ D.incidence.sides f).Nonempty :=
        card_pos.mp (D.edge_in_triangle _ he)
      obtain ⟨hf,he⟩ := mem_filter.mp hf
      exact ⟨f,hf,(mem_powersetCard.mp he).1⟩
    · exact ⟨x.val.support,(mem_sizeFaces _ _).mpr ⟨hs,h⟩,subset_rfl⟩

/-- The original disk has a marked pair chart as well. The genuine
boundary carrier, not an arbitrary subset, maps to the sphere. -/
theorem disk_pair_homeo : ∃ h : D.complex.Realization ≃ₜ ↥(Metric.closedBall (0:ℝ × ℝ) 1),
    ∀ x, x ∈ cycleCarrier D.complex (D.incidence.boundary D.incidence.faces) ↔ ‖(h x : ℝ × ℝ)‖ = 1 := by
  obtain ⟨f,hf,_⟩ := D.disk_vertex_in_triangle (D.boundaryVertex 0)
  obtain ⟨chart,hchart⟩ := D.regionCarrier_disk_homeo (U:=D.incidence.faces) subset_rfl ⟨f,hf⟩
    D.disk_dual_connected D.rim_boundary_minimal_even
  let e := (Homeomorph.Set.univ D.complex.Realization).symm.trans (Homeomorph.setCongr D.disk_regionCarrier_univ.symm)
  exact ⟨e.trans chart,fun x => hchart (e x)⟩

end DiskDomain
end RandomThresholds.LocalGlobal
