module

public import TopComb.TransformationGroups.FreeCover

/-!
# Invariant neighborhoods with small frontier

For finite group actions, passage to an invariant neighborhood in Lemma 1.6 of
Kushkuley and Balanov preserves the dimension bound on the frontier. Every boundary
point of the saturation comes from the boundary of at least one translate.
-/

@[expose] public section

open Set Pointwise Topology TopologicalSpace

namespace TopComb

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {U W : Set X} {n : ℕ}

/-- The closure of a saturation under a finite group is the saturation of the closure. -/
theorem closure_saturation_finite (G : Type*) [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (U : Set X) :
    closure ((univ : Set G) • U) = (univ : Set G) • closure U := by
  have he (A : Set X) : (univ : Set G) • A = ⋃ g : G, g • A := by
    ext x
    constructor
    · rintro ⟨g, -, y, hy, rfl⟩
      exact mem_iUnion.mpr ⟨g, y, hy, rfl⟩
    · intro hx
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact ⟨g, mem_univ _, y, hy, rfl⟩
  rw [he, he, closure_iUnion_of_finite]
  simp only [closure_smul]

/-- Under a finite group action, the frontier of the saturation of an open set lies
in the saturation of its frontier. -/
theorem frontier_saturation_subset (G : Type*) [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] (ho : IsOpen U) :
    frontier ((univ : Set G) • U) ⊆ (univ : Set G) • frontier U := by
  rw [(ho.smul_left (s := (univ : Set G))).frontier_eq, closure_saturation_finite,
    ho.frontier_eq]
  rintro _ ⟨⟨g, hg, y, hy, rfl⟩, hn⟩
  exact ⟨g, hg, y, ⟨hy, fun h => hn ⟨g, hg, y, h, rfl⟩⟩, rfl⟩

/-- **Invariant neighborhood with small frontier** (Kushkuley and Balanov, Lemma 1.6,
finite groups). Saturating an open set in an invariant neighborhood preserves both
the closure containment and the upper dimension bound on the frontier. -/
theorem exists_invariant_open_of_small_frontier [MetrizableSpace X] (ho : IsOpen U)
    (hc : closure U ⊆ W) (hd : HasCoveringDimLE (frontier U) n)
    (hi : ∀ (g : G), ∀ x ∈ W, g • x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ U ⊆ V ∧ closure V ⊆ W ∧
      (∀ (g : G), ∀ x ∈ V, g • x ∈ V) ∧ HasCoveringDimLE (frontier V) n := by
  refine ⟨(univ : Set G) • U, ho.smul_left, fun x hx => ⟨1, mem_univ _, x, hx, one_smul _ _⟩,
    ?_, ?_, ?_⟩
  · rw [closure_saturation_finite]
    rintro _ ⟨g, -, y, hy, rfl⟩
    exact hi g y (hc hy)
  · rintro g _ ⟨a, -, y, hy, rfl⟩
    exact ⟨g * a, mem_univ _, y, hy, mul_smul _ _ _⟩
  · have hd' : HasCoveringDimLE ((univ : Set G) • frontier U : Set X) n := by
      refine (IsEmbedding.inclusion ?_).hasCoveringDimLE (closed_dim_saturation_iUnion (G := G)
        (F := fun _ : Unit => frontier U) (fun _ => isClosed_frontier) (fun _ => hd)).2.2
      exact fun _ hx => mem_iUnion.mpr ⟨(), hx⟩
    exact (IsEmbedding.inclusion (frontier_saturation_subset G ho)).hasCoveringDimLE hd'

end TopComb
