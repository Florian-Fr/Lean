module

public import TopComb.SphereReconstruction.Coloring
public import TopComb.SphereReconstruction.FirstFacet

/-!
# Kalai's minimum and principal frames

Propositions 3.4 and 4.1 of arXiv:2401.04220. Sum the frame counts of Joswig, Kaibel and
Körner over all codimensions. A principal frame records the unique sink on the star of a
face and its neighbors there.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι : Type*} {G : SimpleGraph V} {F : V → Finset ι} {d k : ℕ}
  {O : V → V → Prop} {r : V → ℕ}

/-- Faces of codimension `k`, with the empty face in codimension `d`. -/
def codimFaces (F : V → Finset ι) (d k : ℕ) : Set (Finset ι) :=
  {σ | (star F σ).Nonempty ∧ d - σ.card = k}

/-- A frame with every edge oriented towards its root. -/
def principalFrames (O : V → V → Prop) (k : ℕ) : Set (V × Set V) :=
  {p | p.2 ⊆ inNeighbors O p.1 ∧ p.2.ncard = k}

/-- A frame represents a face when it consists of the sink and all its neighbors in the star. -/
def Represents (G : SimpleGraph V) (F : V → Finset ι) (O : V → V → Prop)
    (σ : Finset ι) (p : V × Set V) : Prop :=
  IsSink O (star F σ) p.1 ∧ G.neighborSet p.1 ∩ star F σ = p.2

/-- Proposition 4.1 of arXiv:2401.04220. The relation of representing a face is a bijection
in every codimension, including zero and `d`. -/
theorem Good.principal_frames (h : Good G (stars F) O) (a : IsFacetGraph G F d) (k : ℕ) :
    (∀ σ ∈ codimFaces F d k, ∃! p, p ∈ principalFrames O k ∧ Represents G F O σ p) ∧
    (∀ p ∈ principalFrames O k, ∃! σ, σ ∈ codimFaces F d k ∧ Represents G F O σ p) := by
  constructor
  · rintro σ ⟨⟨x, hx⟩, hk⟩
    obtain ⟨v, hv, hu⟩ := h.2 _ (mem_stars hx)
    refine ⟨(v, G.neighborSet v ∩ star F σ), ⟨⟨h.1.neighborSet_inter_subset hv,
      (a.ncard_neighbors hv.1).trans hk⟩, hv, rfl⟩, ?_⟩
    rintro ⟨w, T⟩ ⟨-, hw, he⟩
    have he' : w = v := hu _ hw
    exact Prod.ext he' (he.symm.trans (congrArg (fun u => G.neighborSet u ∩ star F σ) he'))
  · rintro ⟨v, T⟩ ⟨hv, hk⟩
    obtain ⟨σ, hσ, he⟩ := a.exists_star_frame v T (hv.trans (h.1.inNeighbors_subset v))
    have hcard := a.ncard_neighbors hσ
    rw [he, hk] at hcard
    refine ⟨σ, ⟨⟨⟨v, hσ⟩, hcard.symm⟩, ⟨hσ, ?_⟩, he⟩, ?_⟩
    · intro w hw hvw
      exact h.1.asymm hvw (hv ((Set.ext_iff.mp he w).mp
        ⟨(h.1.adj_iff v w).mpr (.inl hvw), hw⟩))
    · rintro τ ⟨-, hτ, he'⟩
      have heq := a.isStarSystem.eq_of_frame (mem_stars hτ.1) (mem_stars hσ)
        (v := v) ⟨hτ.1, hσ⟩ (he'.trans he.symm)
      exact Finset.Subset.antisymm ((a.star_subset_iff hσ).mp heq.ge)
        ((a.star_subset_iff hτ.1).mp heq.le)

/-- Kalai's sum `f^O`. -/
noncomputable def sinkWeight [Fintype V] (O : V → V → Prop) : ℕ :=
  ∑ v, 2 ^ (inNeighbors O v).ncard

variable [Fintype V]

private theorem sum_regularPart (a : IsFacetGraph G F d) :
    ∑ k ∈ Finset.range (d + 1), (regularPart G (stars F) k).ncard = (stars F).ncard := by
  classical
  let t := fun k => (regularPart G (stars F) k).toFinset
  have he : ((Finset.range (d + 1)).biUnion t) = (stars F).toFinset := by
    ext S
    rw [Finset.mem_biUnion, mem_toFinset]
    constructor
    · rintro ⟨k, -, hk⟩
      exact (mem_toFinset.mp hk).1
    · intro hS
      obtain ⟨k, hk⟩ := a.isStarSystem.mem_regularPart hS
      obtain ⟨v, hv⟩ := hS.1
      have hle : k ≤ d := by
        rw [← hk.2.2 v hv, ← a.ncard_neighborSet v]
        exact ncard_le_ncard inter_subset_left
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), mem_toFinset.mpr hk⟩
  have hdis : (↑(Finset.range (d + 1)) : Set ℕ).PairwiseDisjoint t := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro S hi hj
    have h₁ : S ∈ regularPart G (stars F) i := mem_toFinset.mp hi
    have h₂ : S ∈ regularPart G (stars F) j := mem_toFinset.mp hj
    obtain ⟨v, hv⟩ := h₁.2.1
    exact hne ((h₁.2.2 v hv).symm.trans (h₂.2.2 v hv))
  rw [ncard_eq_toFinset_card' (stars F), ← he, Finset.card_biUnion hdis]
  exact Finset.sum_congr rfl fun _ _ => ncard_eq_toFinset_card' _

omit [Fintype V] in
theorem IsFacetGraph.ncard_stars (a : IsFacetGraph G F d) :
    (stars F).ncard = {σ | (star F σ).Nonempty}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr a.starOrderIso.toEquiv).symm

/-- The inequality and equality cases of Proposition 3.4 of arXiv:2401.04220.
Every acyclic orientation gives an upper bound on the number of faces. -/
theorem IsFacetGraph.sinkWeight (a : IsFacetGraph G F d) (ho : IsAcyclicOrientation G O) :
    {σ | (star F σ).Nonempty}.ncard ≤ sinkWeight O ∧
    (Good G (stars F) O ↔ {σ | (star F σ).Nonempty}.ncard = sinkWeight O) := by
  have hd : ∀ v, (inNeighbors O v).ncard ≤ d := fun v =>
    (ncard_le_ncard (ho.inNeighbors_subset v)).trans (a.ncard_neighborSet v).le
  have hle : ∀ k ∈ Finset.range (d + 1), (regularPart G (stars F) k).ncard ≤ frameSum O k :=
    fun k _ => (a.isStarSystem.isFrameSystem k).ncard_le_frameSum ho
  rw [← a.ncard_stars, ← sum_regularPart a, SphereReconstruction.sinkWeight, ← sum_frameSum hd,
    Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨Finset.sum_le_sum hle, ?_, ?_⟩
  · intro h k _
    exact ((a.isStarSystem.isFrameSystem k).ncard_eq_frameSum_iff ho).mpr
      fun S hS => h.2 S hS.1
  · intro h
    refine ⟨ho, fun S hS => ?_⟩
    obtain ⟨k, hk⟩ := a.isStarSystem.mem_regularPart hS
    obtain ⟨v, hv⟩ := hS.1
    have hkd : k ≤ d := by
      rw [← hk.2.2 v hv, ← a.ncard_neighborSet v]
      exact ncard_le_ncard inter_subset_left
    exact ((a.isStarSystem.isFrameSystem k).ncard_eq_frameSum_iff ho).mp
      (h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd))) S hk

/-- Proposition 3.4 of arXiv:2401.04220. With a shelling, the minimum is attained,
and an acyclic orientation is good precisely when it minimizes Kalai's sum. -/
theorem Shells.minimum (hs : Shells G (stars F) r) (a : IsFacetGraph G F d) :
    IsLeast (sinkWeight '' {P | IsAcyclicOrientation G P}) {σ | (star F σ).Nonempty}.ncard ∧
    ∀ O, IsAcyclicOrientation G O → (Good G (stars F) O ↔
      ∀ P, IsAcyclicOrientation G P → sinkWeight O ≤ sinkWeight P) := by
  have hg := hs.good a.isStarSystem
  have he := (a.sinkWeight hg.1).2.mp hg
  refine ⟨⟨⟨_, hg.1, he.symm⟩, ?_⟩, fun O ho => ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact (a.sinkWeight hP).1
  rw [(a.sinkWeight ho).2]
  refine ⟨fun h P hP => h ▸ (a.sinkWeight hP).1, fun h => ?_⟩
  exact (a.sinkWeight ho).1.antisymm ((h _ hg.1).trans he.ge)

end TopComb.SphereReconstruction
