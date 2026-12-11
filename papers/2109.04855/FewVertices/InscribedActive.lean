module

public import FewVertices.InscribedRealization
public import FewVertices.InscribedSpan

/-! # The full-dimensional inscribed hull of the surviving labels -/

@[expose] public section
noncomputable section
namespace FewVertices
open Set Function TopComb
open InscribedBlock

variable {N ν : ℕ} (S : Fin ν → Finset (Fin (N+1)))

theorem singleton_mem_sigma_blocks {v : Fin (N+1)} : {v} ∈ (sigmaF (Set.range S)).faces ↔ v ∈ surviving S :=
  ⟨fun h i => h.2 _ ⟨i, rfl⟩, fun h => ⟨Finset.singleton_nonempty _, fun _ ⟨i, h'⟩ => h' ▸ h i⟩⟩

/-- If any block contains two vertices, the normalized surviving labels themselves are exactly
the vertices of a full-dimensional inscribed polytope realizing the matching complex. -/
theorem exists_inscribed_active_blocks (hne : ∀ i, (S i).Nonempty) (hd : Pairwise (Disjoint on S))
    (hactive : ∃ i, 1 < (S i).card) :
    ∃ P : InscribedRealization (sigmaF (Set.range S)) (N+1-ν),
      (P.vertices : Set (Point (N+1-ν))) = P.position '' {v | {v} ∈ (sigmaF (Set.range S)).faces} := by
  classical
  let V := ((surviving S).toFinite.toFinset).image (vertex S hne hd)
  have Vset : (V : Set (Point (N+1-ν))) = vertex S hne hd '' surviving S := by simp [V]
  have hlabels : {v | {v} ∈ (sigmaF (Set.range S)).faces} = surviving S :=
    Set.ext fun _ => singleton_mem_sigma_blocks S
  obtain ⟨i, hi⟩ := hactive
  let P : InscribedRealization (sigmaF (Set.range S)) (N+1-ν) := {
    vertices := V
    position := vertex S hne hd
    sphere_mem := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Vset ▸ (show z ∈ (V : Set _) from hz)
      exact unit_vertex S hne hd hv
    full := Vset ▸ affineSpan_vertices S hne hd hi
    labels := by rw [hlabels, Vset]; exact mapsTo_image _ _
    injective := hlabels ▸ vertex_injOn S hne hd
    independent := fun s hs => (independent_face S hne hd s (fun j => hs.2 _ ⟨j,rfl⟩)).affineIndependent
    supports := by
      intro s hs
      have avoid : ∀ j, ¬S j ⊆ s := fun j => hs.2 _ ⟨j,rfl⟩
      obtain ⟨f, hf, hoff⟩ := face_support S hne hd s avoid
      refine ⟨f, hf, ?_, ?_⟩
      · intro z hz hznot
        obtain ⟨v, _, rfl⟩ := Vset ▸ (show z ∈ (V : Set _) from hz)
        exact (hoff v (fun hv => hznot ⟨v, hv, rfl⟩)).trans_lt zero_lt_one
      · obtain ⟨v, hv, hvs⟩ := Finset.not_subset.mp (avoid i)
        have hV : vertex S hne hd v ∈ (V : Set _) := Vset.symm ▸ ⟨v, surviving_of_large_block S hne hd hi hv, rfl⟩
        exact ⟨_, hV, (hoff v hvs).trans_lt zero_lt_one⟩ }
  exact ⟨P, Vset.trans (congrArg _ hlabels.symm)⟩

/-- When every block is a singleton, the set of all surviving labels is itself an admissible
face. Its linear independence bounds the number of labels by the target rank. -/
theorem embedding_labels_of_no_large (hne : ∀ i, (S i).Nonempty) (hd : Pairwise (Disjoint on S))
    (hall : ¬∃ i, 1 < (S i).card) :
    Nonempty ({v : Fin (N+1) // {v} ∈ (sigmaF (Set.range S)).faces} ↪ Fin (N+1-ν)) := by
  classical
  let W := (surviving S).toFinite.toFinset
  have hW {v : Fin (N+1)} : v ∈ W ↔ v ∈ surviving S := (surviving S).toFinite.mem_toFinset
  have hs : ∀ i, ¬S i ⊆ W := by
    intro i hsub
    have hle := not_lt.mp (fun hi => hall ⟨i, hi⟩)
    have hp := (hne i).card_pos
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (S i).card = 1 by omega)
    have hmem : v ∈ S i := by rw [hv]; simp
    exact (hW.mp (hsub hmem)) i hv.le
  let j (v : {v : Fin (N+1) // {v} ∈ (sigmaF (Set.range S)).faces}) : W :=
    ⟨v.val, hW.mpr ((singleton_mem_sigma_blocks S).mp v.property)⟩
  have hj : Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : W => z.val) h)
  have hcard := ((independent_face S hne hd W hs).comp j hj).fintype_card_le_finrank
  exact Function.Embedding.nonempty_of_card_le (by simpa using hcard)

end FewVertices
