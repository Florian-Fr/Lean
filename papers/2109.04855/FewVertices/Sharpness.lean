module

public import FewVertices.SphereObstruction

@[expose] public section

/-! # The two sharp dimension examples for the forbidden-face characterization -/

noncomputable section
namespace FewVertices
open TopComb Finset

/-- For a bipartition the forbidden-pair complex is the simplicial join of
the two boundaries: its faces are the nonempty unions of proper subfaces. -/
theorem mem_twoBlock_boundary_join {N : ℕ} {A B s : Finset (Fin (N+1))}
    (hd : Disjoint A B) (hc : A ∪ B = univ) :
    s ∈ (sigmaF ({A,B} : Set (Finset (Fin (N+1))))).faces ↔
      s.Nonempty ∧ ∃ u ⊂ A, ∃ v ⊂ B, s = u ∪ v := by
  constructor
  · intro hs
    have cut (T : Finset (Fin (N+1))) (ht : T ∈ ({A,B} : Set _)) : s ∩ T ⊂ T := by
      apply lt_of_le_of_ne inter_subset_right
      intro eq
      exact hs.2 T ht (eq ▸ inter_subset_left)
    refine ⟨hs.1,s ∩ A,cut A (by simp),s ∩ B,cut B (by simp),?_⟩
    rw [← inter_union_distrib_left,hc,inter_univ]
  · rintro ⟨hne,u,hu,v,hv,rfl⟩
    refine ⟨hne,?_⟩
    rintro T (rfl | eq) sub
    · apply hu.not_ge
      intro i hi
      rcases mem_union.mp (sub hi) with h | h
      · exact h
      · exact (disjoint_left.mp hd hi (hv.le h)).elim
    · have hT : T = B := eq
      subst T
      apply hv.not_ge
      intro i hi
      rcases mem_union.mp (sub hi) with h | h
      · exact (disjoint_left.mp hd (hu.le h) hi).elim
      · exact h

/-- The first tightness example after Theorem 1. Two complementary nonempty
blocks give an embedding in the d-sphere but none in the (d−1)-sphere.
Euclidean d-space is also impossible when d=0. -/
theorem thm1_tight_partition {d : ℕ} {A B : Finset (Fin (d+3))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B) (hc : A ∪ B = univ) :
    EmbedsInSphere (sigmaF ({A,B} : Set (Finset (Fin (d+3))))) d ∧
      ¬ EmbedsIn (sigmaF ({A,B} : Set (Finset (Fin (d+3))))) d ∧
      (0 < d → ¬ EmbedsInSphere (sigmaF ({A,B} : Set (Finset (Fin (d+3))))) (d-1)) := by
  have no := not_embeds_euclid_of_homeomorph_sphere (twoBlocksSphereHomeomorph hA hB hd hc)
  refine ⟨(embedsGeodesically_of_twoBlocks _ hA hB hd (fun _ h => h)).embedsInSphere,no,?_⟩
  rintro pos ⟨f,hf,_,hi⟩
  apply no
  have emb : EmbedsIn (sigmaF ({A,B} : Set (Finset (Fin (d+3))))) (d-1+1) := ⟨f,hf,hi⟩
  simpa only [Nat.sub_add_cancel pos] using emb

/-- The second tightness example. Forbidding the whole vertex set gives the
boundary of the (d+2)-simplex. It embeds in the (d+1)-sphere but not the d-sphere. -/
theorem thm1_tight_simplexBoundary (d : ℕ) :
    EmbedsInSphere (sigmaF ({univ} : Set (Finset (Fin (d+3))))) (d+1) ∧
      ¬ EmbedsInSphere (sigmaF ({univ} : Set (Finset (Fin (d+3))))) d := by
  let S : Fin 1 → Finset (Fin (d+3)) := fun _ => univ
  have hr : Set.range S = ({univ} : Set (Finset (Fin (d+3)))) := Set.range_const
  have hs : ∀ i, (S i).Nonempty := fun _ => univ_nonempty
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := fun i j h => (h (Subsingleton.elim i j)).elim
  refine ⟨?_,fun he => ?_⟩
  · simpa only [hr] using (embeds_blocks_of_le (D := d+1) S hs hd (by omega)).embedsInSphere
  · apply (thm1 _).1 he
    rintro _ ⟨rfl⟩ _ ⟨rfl⟩ disj
    exact disjoint_left.mp disj (mem_univ 0) (mem_univ 0)

/-- Forbidding every (d+2)-element set cuts a full simplex down to its d-skeleton. -/
theorem sigmaF_uniform_layer_eq_skel (N d : ℕ) :
    sigmaF {s : Finset (Fin (N+1)) | s.card = d+2} = (Cx.full N).skel d := by
  apply cx_eq_of_faces_eq
  ext s
  change (s.Nonempty ∧ ∀ t : Finset (Fin (N+1)), t.card = d+2 → ¬ t ⊆ s) ↔
    s.Nonempty ∧ s.card ≤ d+1
  constructor
  · rintro ⟨hne,havoid⟩
    refine ⟨hne,?_⟩
    by_contra! h
    obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (s := s) (n := d+2) (by omega)
    exact havoid t hc ht
  · exact fun ⟨hne,hsmall⟩ => ⟨hne,fun t ht hsub => by have := card_le_card hsub; omega⟩

/-- Two (d+2)-sets on 2d+3 labels cannot be disjoint. -/
theorem vanKampen_forbidden_intersecting (d : ℕ) :
    ({s : Finset (Fin (2*d+3)) | s.card = d+2} : Set _).Intersecting := by
  rintro s (hs : s.card = d+2) t (ht : t.card = d+2) disj
  have size := (s ∪ t).card_le_univ
  rw [card_union_of_disjoint disj,Fintype.card_fin,hs,ht] at size
  omega

/-- The spherical van Kampen–Flores collision from Lemma 5 applied to the
uniform forbidden family. Continuity on the skeleton suffices. -/
theorem vanKampen_sphere_collision (d : ℕ) (f : (Fin (2*d+3) → ℝ) → Point (2*d+1))
    (hf : ContinuousOn f ((Cx.full (2*d+2)).skel d).space)
    (hS : Set.MapsTo f ((Cx.full (2*d+2)).skel d).space (Metric.sphere 0 1)) :
    ∃ s ∈ ((Cx.full (2*d+2)).skel d).faces, ∃ t ∈ ((Cx.full (2*d+2)).skel d).faces,
      Disjoint s t ∧ (f '' face s ∩ f '' face t).Nonempty := by
  rw [← sigmaF_uniform_layer_eq_skel] at hf hS ⊢
  exact lemma5 _ (vanKampen_forbidden_intersecting d) f hf hS

/-- The same uniform family specializes Theorem 1 to nonembedding of the d-skeleton
of the (2d+2)-simplex into the 2d-sphere. -/
theorem vanKampen_skeleton_not_embeds (d : ℕ) : ¬ EmbedsInSphere ((Cx.full (2*d+2)).skel d) (2*d) := by
  rw [← sigmaF_uniform_layer_eq_skel]
  exact fun h => (thm1 _).1 h (vanKampen_forbidden_intersecting d)

end FewVertices
