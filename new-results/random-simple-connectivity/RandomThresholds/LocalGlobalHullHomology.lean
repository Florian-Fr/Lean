import RandomThresholds.LocalGlobalDiskHull

/-! A disk subfamily with minimally even boundary inherits actual H1=0
on its edge set. It also inherits H2=0. This avoids assuming the
Jordan-Schoenflies homeomorphism in the homological argument; the
combinatorial link recognition/topological disk and gluing obligation is
still separate. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb
namespace DiskDomain
variable {b : ℕ} (D : DiskDomain b)

/-- Lift of an even edge set remains even in the one-vertex cap. -/
theorem evenEdges_lift {C : Finset (Finset (Fin D.n))} (he : EvenEdges id C) :
    EvenEdges id (C.image D.liftFace) := by
  classical
  intro x
  unfold parity
  rw [sum_image (fun e he f hf h => D.liftFace_inj h)]
  refine Fin.lastCases ?_ (fun v => ?_) x
  · apply sum_eq_zero
    intro e _
    exact ite_eq_right (D.apex_not_mem_liftFace e)
  · have h := he v
    unfold parity at h
    change (∑ e ∈ C, if D.liftVertex v ∈ e.map D.liftVertex then (1 : ZMod 2) else 0) = 0
    simpa only [mem_map',id_eq] using h

/-- A dual bond in the capped disk implies minimal even boundary in the
old, uncapped disk. -/
theorem old_boundary_minimal_even {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hc : D.cappedIncidence.DualConnected (U.image D.liftFace))
    (hco : D.cappedIncidence.DualConnected (D.cappedIncidence.faces \ U.image D.liftFace)) :
    ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U := by
  classical
  let A := D.cappedIncidence
  let T := simplexPrimalTree D.cappedComplex D.capped_primal_connected D.apex
  have hfaces : ∀ f ∈ A.faces, EvenEdges (fun e : Finset (Fin (D.n+1)) => e) (A.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces _ _).mp hf).2
  have heul := D.capped_euler D.disk_euler
  have hcount : (A.edges \ T.edges).card + 1 = A.faces.card := by
    have hsub : T.edges ⊆ A.edges := simplexPrimalTree_edges_subset _ _ _
    have hcard := simplexPrimalTree_card _ D.capped_primal_connected D.apex
    rw [card_sdiff_of_subset hsub]
    have hle := card_le_card hsub
    change T.edges.card + 1 = D.n+1 at hcard
    change T.edges.card ≤ (sizeFaces D.cappedComplex 2).card at hle
    change (sizeFaces D.cappedComplex 2).card - T.edges.card + 1 = (sizeFaces D.cappedComplex 3).card
    omega
  intro C hC hEven
  have hLift : C.image D.liftFace ⊆ A.boundary (U.image D.liftFace) := by
    rw [D.capped_boundary_lift]
    exact image_mono D.liftFace hC
  have hEven' := D.evenEdges_lift hEven
  rcases A.even_subset_of_dual_bond id T D.capped_closed D.capped_dual_connected hfaces
      (D.fan_mem_faces 0) hcount (D.old_subset_lift U hU) hc hco hLift hEven' with hb | hb
  · exact Or.inl (image_eq_empty.mp hb)
  · rw [D.capped_boundary_lift] at hb
    exact Or.inr ((image_injective D.liftFace_inj) hb)

/-- If a triangle family has a minimal even boundary, any even edge set
in its generated subcomplex fills using only triangles of the family.
The filling in the complete disk is unique. -/
theorem even_edges_fill_in_hull {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty)
    (hminimal : ∀ C ⊆ D.incidence.boundary U, EvenEdges id C → C = ∅ ∨ C = D.incidence.boundary U)
    {Z : Finset (Finset (Fin D.n))} (hZ : Z ⊆ U.biUnion D.incidence.sides)
    (heven : EvenEdges id Z) : ∃ S ⊆ U, D.incidence.boundary S = Z := by
  classical
  let A := D.incidence
  have hZe : Z ⊆ A.edges := by
    intro e he
    obtain ⟨f,hf,hef⟩ := mem_biUnion.mp (hZ he)
    exact A.sides_subset f (hU hf) hef
  obtain ⟨S,hS,hfill⟩ := D.even_edges_fill hZe heven
  have hSU : S \ U ⊆ A.faces := sdiff_subset.trans hS
  have hbd : A.boundary (S \ U) ⊆ A.boundary U := by
    intro e he
    obtain ⟨heE,hdeg⟩ := mem_filter.mp he
    have hle := A.degree_le_two_of_subset hU heE
    refine mem_filter.mpr ⟨heE,?_⟩
    by_contra hn
    have hcases : A.degree U e = 0 ∨ A.degree U e = 2 := by omega
    rcases hcases with hzero | htwo
    · have hnoU : ∀ f ∈ U, e ∉ A.sides f := by
        intro f hf hef
        have hpos : 0 < A.degree U e := card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hef⟩⟩
        omega
      have hEq : S.filter (fun f => e ∈ A.sides f) = (S \ U).filter (fun f => e ∈ A.sides f) := by
        ext f
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1,fun hh => hnoU f hh h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      have hsdeg : A.degree S e = 1 := by
        change (S.filter fun f => e ∈ A.sides f).card = 1
        rw [hEq]
        exact hdeg
      have hz : e ∈ Z := hfill ▸ mem_filter.mpr ⟨heE,hsdeg⟩
      obtain ⟨f,hf,hef⟩ := mem_biUnion.mp (hZ hz)
      exact hnoU f hf hef
    · have hdis : Disjoint U (S \ U) := disjoint_sdiff
      have hle := A.degree_le_two_of_subset (union_subset hU hSU) heE
      rw [A.degree_union hdis,htwo,hdeg] at hle
      omega
  have hfaces : ∀ f ∈ A.faces, EvenEdges id (A.sides f) :=
    fun f hf => simplex_triangle_even ((mem_sizeFaces _ _).mp hf).2
  rcases hminimal _ hbd (A.boundary_even id hfaces hSU) with h | h
  · have hempty := D.boundary_empty_implies_empty hSU h
    exact ⟨S,sdiff_eq_empty_iff_subset.mp hempty,hfill⟩
  · have hEq := D.boundary_injective hSU hU h
    obtain ⟨f,hf⟩ := hne
    exact False.elim ((mem_sdiff.mp (hEq.symm ▸ hf)).2 hf)

/-- The capped disk bond hypotheses directly imply the intrinsic filling
property of the old hull's generated edge family. -/
theorem even_edges_fill_in_old_bond {U : Finset (Finset (Fin D.n))} (hU : U ⊆ D.incidence.faces)
    (hne : U.Nonempty)
    (hc : D.cappedIncidence.DualConnected (U.image D.liftFace))
    (hco : D.cappedIncidence.DualConnected (D.cappedIncidence.faces \ U.image D.liftFace))
    {Z : Finset (Finset (Fin D.n))} (hZ : Z ⊆ U.biUnion D.incidence.sides)
    (heven : EvenEdges id Z) : ∃ S ⊆ U, D.incidence.boundary S = Z :=
  D.even_edges_fill_in_hull hU hne (D.old_boundary_minimal_even hU hc hco) hZ heven

end DiskDomain
end RandomThresholds.LocalGlobal
