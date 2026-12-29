module

public import TopComb.DenseRips.Cover
public import TopComb.Nerve.FiniteSubcomplexes

/-!
# Finite certificates for Rips contractibility

For each finite collection of faces a closed ball contains all the chosen
centers. Restrict the indices of the auxiliary cover to a finite net of this
ball and the vertices of the given faces. The nerve gives a contractible
subcomplex containing those faces.
-/

@[expose] public section

open Set Metric TopComb.Nerve PreAbstractSimplicialComplex

namespace TopComb.DenseRips

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {v : Y → E} {δ R : ℝ}

/-- Every bounded ball admits a finite δ-net drawn from the sites. -/
def BallNets (v : Y → E) (δ : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ I : Finset Y, ∀ x ∈ closedBall (0 : E) r, ∃ i ∈ I, dist x (v i) ≤ δ

/-- Contractibility criterion for flag complexes with compatible distance
bounds on edges and circumradii. The edge relation need not be closed. -/
theorem contractible_of_centers {K : PreAbstractSimplicialComplex Y} (edge : Y → Y → Prop)
    (hm : ∀ s : Finset Y, s ∈ K ↔ s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, edge i j)
    (hne : ∃ s, s ∈ K) (hnet : BallNets v δ) (hR : δ ≤ R)
    (hfar : ∀ i j, ¬ edge i j → R + δ < dist (v i) (v j))
    (hcent : ∀ s ∈ K, ∃ c : E, ∀ i ∈ s, dist c (v i) ≤ R) :
    ContractibleSpace (Poly K) := by
  classical
  apply contractibleSpace_poly_of_finite_faces hne
  intro V hf hV
  have : Finite V := hf
  choose c hc using fun s : V => hcent s.val (hV _ s.property)
  obtain ⟨r, hr, hr'⟩ := (finite_range c).isBounded.subset_closedBall_lt 0 (0 : E)
  obtain ⟨N, hN⟩ := hnet r hr.le
  let I := N ∪ hf.toFinset.biUnion id
  let u : I → E := fun i => v i.val
  let e : I → I → Prop := fun i j => edge i.val j.val
  let C := closedBall (0 : E) r
  have hcov : ∀ x ∈ C, ∃ i, dist x (u i) ≤ δ := by
    intro x hx
    obtain ⟨i, hi, hd⟩ := hN x hx
    exact ⟨⟨i, Finset.mem_union_left _ hi⟩, hd⟩
  let M := PreAbstractSimplicialComplex.nerve univ (cell u C δ R e)
  let F := Function.Embedding.subtype (fun y => y ∈ I)
  refine ⟨M.map F, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.mp hs
    obtain ⟨ht', _, p, hp⟩ := mem_nerve_iff.mp ht
    apply (hm _).mpr
    refine ⟨ht'.image _, fun i hi j hj => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact edge_of_cell (v := u) (δ := δ) (R := R) (edge := e)
      (fun i j => hfar i.val j.val) (mem_iInter₂.mp hp a ha) (mem_iInter₂.mp hp b hb)
  · intro s hs
    have hsI : ∀ i ∈ s, i ∈ I := fun i hi =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hf.mem_toFinset.mpr hs, hi⟩)
    let t := s.subtype (· ∈ I)
    have ht : t.image F = s := by
      rw [← Finset.map_eq_image]
      exact Finset.subtype_map_of_mem hsI
    obtain ⟨hs', hed⟩ := (hm _).mp (hV _ hs)
    have ht' : t.Nonempty := by
      rw [← Finset.image_nonempty (f := F), ht]
      exact hs'
    refine mem_map_iff.mpr ⟨t, mem_nerve_iff.mpr ⟨ht', subset_univ _, ?_⟩, ht⟩
    exact inter_cell hR (fun i hi j hj => hed i.val (Finset.mem_subtype.mp hi)
      j.val (Finset.mem_subtype.mp hj)) (hr' (mem_range_self (⟨s, hs⟩ : V)))
      (fun i hi => hc ⟨s, hs⟩ i.val (Finset.mem_subtype.mp hi))
  · have : ContractibleSpace (Poly M) :=
      contractible_cells isClosed_closedBall (nonempty_closedBall.mpr hr.le)
        (convex_closedBall _ _) hR hcov e
    exact (relabelHomeomorph M F).symm.contractibleSpace

end TopComb.DenseRips
