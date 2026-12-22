module

public import NeuralCodes.CircuitSize
public import NeuralCodes.Label
public import NeuralCodes.Reductions
public import NeuralCodes.Collapse

/-!
# Cone codes of formulas

Consecutive labels for a finite set supporting the formula complex place it on a finite
ground set. This preserves collapsibility, dimension and the face count. The cone code has
at most five neurons active in each codeword and a linear bound on the number of words.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {m n : ℕ} (φ : Formula m n)

/-- The formula complex on consecutive labels. -/
def numbered : PreAbstractSimplicialComplex (Fin (vertices φ).card) where
  faces := {σ | σ.image (label (vertices φ)) ∈ network φ}
  isRelLowerSet_faces := by
    intro σ hs
    obtain ⟨hne, hsub⟩ := (network φ).isRelLowerSet_faces hs
    exact ⟨image_nonempty.mp hne, fun τ ht hn => hsub (image_subset_image ht) (hn.image _)⟩

theorem mem_numbered {σ : Finset (Fin (vertices φ).card)} :
    σ ∈ numbered φ ↔ σ.image (label (vertices φ)) ∈ network φ := Iff.rfl

/-- A face test for the network also tests the corresponding numbered faces. -/
@[instance_reducible]
def numbered_decide [h : DecidablePred (· ∈ network φ)] : DecidablePred (· ∈ numbered φ) :=
  fun σ => h (σ.image (label (vertices φ)))

/-- Mapping each index to its label recovers exactly the network. -/
theorem numbered_map : (numbered φ).map (label (vertices φ)) = network φ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨τ, ht, rfl⟩
    exact (mem_numbered φ).mp ht
  · intro hs
    let τ := univ.filter fun i => label (vertices φ) i ∈ σ
    have he : τ.image (label (vertices φ)) = σ := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hi).2
      · intro hv
        obtain ⟨i, rfl⟩ := label_surj (network_vertices φ hs hv)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
    exact ⟨τ, (mem_numbered φ).mpr (he.symm ▸ hs), he⟩

theorem numbered_ne_bot : numbered φ ≠ ⊥ := by
  intro h
  apply network_ne_bot φ
  rw [← numbered_map φ, h, PreAbstractSimplicialComplex.map_bot]

theorem numbered_dim {σ : Finset (Fin (vertices φ).card)} (hs : σ ∈ numbered φ) :
    σ.card ≤ 4 := by
  have hh := network_dim φ ((mem_numbered φ).mp hs)
  rwa [card_image_of_injective _ (label (vertices φ)).injective] at hh

/-- The condition from Definition 5.1 is unchanged by numbering the vertices. -/
theorem numbered_collapsible : PaperCollapsible (numbered φ) ↔ Collapsible (network φ) := by
  rw [proposition_B_2, ← numbered_map φ,
    Collapsible.map_iff_of_injective _ (label (vertices φ)).injective]

variable [DecidablePred (· ∈ numbered φ)]

/-- The cone reduction of Theorem 5.18 of arXiv:1803.11516 for the formula complex. -/
theorem numbered_great : (coneCode (numbered φ)).LocallyGreat ↔ Collapsible (network φ) :=
  (theorem_5_18_reduction (numbered_ne_bot φ)).trans (numbered_collapsible φ)

/-- Three-dimensional formula complexes give 5-sparse cone codes. -/
theorem numbered_sparse : (coneCode (numbered φ)).IsSparse 5 :=
  coneCode_isSparse (d := 3) (fun _ h => numbered_dim φ h)

/-- The bound on the size of a word is attained as soon as there is a variable. -/
theorem numbered_word_five (hm : 0 < m) : ∃ ρ ∈ coneCode (numbered φ), ρ.card = 5 := by
  let i : Fin m := ⟨0, hm⟩
  let t : Finset (Fin 6) := {0, 4, 1, 5}
  have hball : t ∈ ball :=
    Or.inl (Or.inl (Or.inl (mem_simplex.mpr ⟨insert_nonempty _ _, Subset.rfl⟩)))
  have hs : t.image (emb n i) ∈ network φ :=
    ball_le_network φ i (mem_map_iff.mpr ⟨t, hball, rfl⟩)
  rw [← numbered_map φ] at hs
  obtain ⟨σ, hσ, he⟩ := mem_map_iff.mp hs
  refine exists_card_eq_of_mem (d := 3) hσ ?_
  rw [← card_image_of_injective _ (label (vertices φ)).injective, he,
    card_image_of_injective _ (emb n i).injective]
  decide

/-- Numbering preserves the linear bound on the face count. -/
theorem numbered_faces_bound : (faceSet (numbered φ)).card ≤ faceBound m n := by
  have h := network_faces_bound φ
  rw [← numbered_map φ, faces_map,
    Set.ncard_image_of_injective _ (image_injective (label (vertices φ)).injective)] at h
  have he : (faceSet (numbered φ) : Set _) = (numbered φ).faces :=
    Set.ext fun _ => mem_faceSet
  rwa [← Set.ncard_coe_finset, he]

/-- Each face contributes at most two words to the cone code, besides the empty word. -/
theorem numbered_code_bound : (coneCode (numbered φ)).card ≤ 2 * faceBound m n + 1 := by
  rw [coneCode, two_mul]
  have h := numbered_faces_bound φ
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h))) _)

end NeuralCodes.SAT
