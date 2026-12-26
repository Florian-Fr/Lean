module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TopComb.Nerve.MappingCylinder

/-!
# Section 9: deletions, stars and links

A. Björner, *Topological methods*, item 9.9, p. 1845. For a simplicial complex `Δ` and
`σ ∈ Δ ∪ {∅}` the deletion of `σ` is the complex of the faces of `Δ` that are disjoint from `σ`, the
complex `Nerve.fullSub Δ σᶜ`; the star is `closedStar Δ σ` and the link is `link Δ σ`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open TopComb

namespace TopologicalMethods

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {σ : Finset V}

/-- **9.9** (p. 1845), the definitions: `dl(σ) = {τ ∈ Δ | τ ∩ σ = ∅}`, `st(σ) = {τ ∈ Δ | τ ∪ σ ∈ Δ}`
and `lk(σ) = {τ ∈ Δ | τ ∩ σ = ∅ and τ ∪ σ ∈ Δ}`. -/
theorem item_9_9_definitions (τ : Finset V) :
    (τ ∈ Nerve.fullSub K (σ : Set V)ᶜ ↔ τ ∈ K ∧ τ ∩ σ = ∅) ∧
      (τ ∈ closedStar K σ ↔ τ ∈ K ∧ τ ∪ σ ∈ K) ∧
        (τ ∈ link K σ ↔ τ ∈ K ∧ τ ∩ σ = ∅ ∧ τ ∪ σ ∈ K) := by
  refine ⟨?_, mem_closedStar, by rw [mem_link, Finset.disjoint_iff_inter_eq_empty]⟩
  rw [Nerve.mem_fullSub, ← Finset.disjoint_iff_inter_eq_empty, Set.subset_compl_iff_disjoint_right,
    Finset.disjoint_coe]

/-- **9.9** (p. 1845): `dl(σ) ∩ st(σ) = lk(σ)`. -/
theorem item_9_9_deletion_inf_star : Nerve.fullSub K (σ : Set V)ᶜ ⊓ closedStar K σ = link K σ := by
  refine SetLike.ext fun τ => ?_
  obtain ⟨h1, h2, h3⟩ := item_9_9_definitions (K := K) (σ := σ) τ
  change τ ∈ Nerve.fullSub K _ ∧ τ ∈ closedStar K σ ↔ _
  rw [h1, h2, h3]
  tauto

/-- **9.9** (p. 1845): `σ * lk(σ) = st(σ)` for `σ ∈ Δ ∪ {∅}`, where the first factor is the complex
of the nonempty subsets of `σ`: the faces of the star are the nonempty subsets of `σ`, the faces of
the link and the unions of a set of the first kind and a set of the second kind. -/
theorem item_9_9_star (hσ : σ ∈ K ∨ σ = ∅) (τ : Finset V) :
    τ ∈ closedStar K σ ↔ (τ.Nonempty ∧ τ ⊆ σ) ∨ τ ∈ link K σ ∨
      ∃ ρ ⊆ σ, ρ.Nonempty ∧ ∃ π ∈ link K σ, τ = ρ ∪ π := by
  have hK {ρ π : Finset V} (h : π ∈ K) (hle : ρ ⊆ π) (hne : ρ.Nonempty) : ρ ∈ K :=
    (K.isRelLowerSet_faces h).2 hle hne
  rw [mem_closedStar]
  constructor
  · rintro ⟨hτ, h⟩
    have hne := (K.isRelLowerSet_faces hτ).1
    by_cases h0 : (τ \ σ).Nonempty
    · have hl : τ \ σ ∈ link K σ := mem_link.2 ⟨hK hτ Finset.sdiff_subset h0,
        Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_self_eq_union]⟩
      by_cases h1 : (τ ∩ σ).Nonempty
      · refine .inr (.inr ⟨τ ∩ σ, Finset.inter_subset_right, h1, _, hl, ?_⟩)
        rw [Finset.union_comm, Finset.sdiff_union_inter]
      · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h1
        rw [Finset.sdiff_eq_self_of_disjoint h1] at hl
        exact .inr (.inl hl)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
      exact .inl ⟨hne, h0⟩
  · rintro (⟨hne, hle⟩ | hl | ⟨ρ, hρ, hne, π, hπ, rfl⟩)
    · have h : σ ∈ K := hσ.resolve_right fun h => by
        rw [h, Finset.subset_empty] at hle
        exact hne.ne_empty hle
      exact ⟨hK h hle hne, by rwa [Finset.union_eq_right.2 hle]⟩
    · exact ⟨(mem_link.1 hl).1, (mem_link.1 hl).2.2⟩
    · have h := (mem_link.1 hπ).2.2
      refine ⟨hK h (Finset.union_subset (hρ.trans Finset.subset_union_right)
        Finset.subset_union_left) (hne.mono Finset.subset_union_left), ?_⟩
      rwa [Finset.union_right_comm, Finset.union_eq_right.2 hρ, Finset.union_comm]

/-- **9.9** (p. 1845): if `σ = {v}` is a vertex, then `dl(σ) ∪ st(σ) = Δ`. -/
theorem item_9_9_vertex (v : V) :
    Nerve.fullSub K (({v} : Finset V) : Set V)ᶜ ⊔ closedStar K {v} = K := by
  refine SetLike.ext fun τ => ?_
  obtain ⟨h1, h2, -⟩ := item_9_9_definitions (K := K) (σ := {v}) τ
  change τ ∈ Nerve.fullSub K _ ∨ τ ∈ closedStar K {v} ↔ _
  rw [h1, h2]
  refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h => ?_⟩
  by_cases hv : v ∈ τ
  · exact .inr ⟨h, by rwa [Finset.union_eq_left.2 (by simpa using hv)]⟩
  · exact .inl ⟨h, Finset.inter_singleton_of_notMem hv⟩

/-- **9.9** (p. 1845): `dl(∅) = st(∅) = lk(∅) = Δ`. -/
theorem item_9_9_empty :
    Nerve.fullSub K ((∅ : Finset V) : Set V)ᶜ = K ∧ closedStar K ∅ = K ∧ link K ∅ = K := by
  refine ⟨SetLike.ext fun τ => ?_, SetLike.ext fun τ => ?_, SetLike.ext fun τ => ?_⟩ <;>
    obtain ⟨h1, h2, h3⟩ := item_9_9_definitions (K := K) (σ := ∅) τ
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp

end TopologicalMethods
