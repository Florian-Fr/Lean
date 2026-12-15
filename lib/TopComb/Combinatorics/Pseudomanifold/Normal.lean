module

public import TopComb.Combinatorics.Pseudomanifold.Basic

/-!
# Normal pseudomanifolds and their vertex links

A `d`-dimensional normal pseudomanifold (arXiv:1602.04131, Section 6) is a closed weak
`d`-pseudomanifold in the sense of PaperLib's `IsClosedWeakPseudomanifold` (pure of dimension
`d`, every face with `d` vertices in exactly two faces with `d + 1` vertices) that is connected
(`IsConnectedComplex`) and in which the link of every face with at most `d − 1` vertices is
connected (`HasConnectedLinks`): `IsNormalPseudomanifold`. No finiteness is assumed.

* `incidentFacets_link_singleton`: the `(d − 1)`-faces of the link of `v` containing a face `ρ`
  of that link correspond to the `d`-faces containing `ρ ∪ {v}`.
* `IsNormalPseudomanifold.link_singleton`: the link of a vertex of a `d`-dimensional normal
  pseudomanifold, `d ≥ 2`, is a `(d − 1)`-dimensional normal pseudomanifold.

Used by `papers/1602.04131` (Proposition 6.2, Theorem 6.3, Theorem IV).
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.Pseudomanifold

variable {ι : Type*} [DecidableEq ι]

/-- A `d`-dimensional normal pseudomanifold (arXiv:1602.04131, Section 6): a closed weak
`d`-pseudomanifold (pure of dimension `d`, every face with `d` vertices in exactly two faces with
`d + 1` vertices) that is connected and in which the link of every face of dimension at most
`d − 2` (with at most `d − 1` vertices) is connected. -/
def IsNormalPseudomanifold (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  K.IsClosedWeakPseudomanifold d ∧ IsConnectedComplex K ∧ HasConnectedLinks K d

theorem IsNormalPseudomanifold.isClosedWeakPseudomanifold {K : PreAbstractSimplicialComplex ι}
    {d : ℕ} (hK : IsNormalPseudomanifold K d) : K.IsClosedWeakPseudomanifold d :=
  hK.1

theorem IsNormalPseudomanifold.isWeakPseudomanifold {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsNormalPseudomanifold K d) : K.IsWeakPseudomanifold d :=
  (isClosedWeakPseudomanifold_iff.1 hK.1).1

theorem IsNormalPseudomanifold.isConnectedComplex {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsNormalPseudomanifold K d) : IsConnectedComplex K :=
  hK.2.1

theorem IsNormalPseudomanifold.hasConnectedLinks {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsNormalPseudomanifold K d) : HasConnectedLinks K d :=
  hK.2.2

/-- The `(d − 1)`-faces of the link of `v` containing a face `ρ` of that link correspond to the
`d`-faces of `K` containing `ρ ∪ {v}`. -/
theorem incidentFacets_link_singleton {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    {v : ι} {ρ : Finset ι} (hρ : v ∉ ρ) :
    K.incidentFacets d (insert v ρ) =
      insert v '' (link K {v}).incidentFacets (d - 1) ρ := by
  ext τ
  simp only [mem_incidentFacets_iff, Set.mem_image, mem_link, Finset.disjoint_singleton_right,
    Finset.union_comm _ {v}, Finset.singleton_union]
  constructor
  · rintro ⟨hτ, hρτ, hcard⟩
    have hvτ : v ∈ τ := hρτ (Finset.mem_insert_self v ρ)
    have hcard' : (τ.erase v).card = d := by rw [Finset.card_erase_of_mem hvτ, hcard]; rfl
    refine ⟨τ.erase v, ⟨⟨?_, Finset.notMem_erase v τ, by rwa [Finset.insert_erase hvτ]⟩,
      ?_, by omega⟩, Finset.insert_erase hvτ⟩
    · exact (K.isRelLowerSet_faces hτ).2 (Finset.erase_subset v τ)
        (Finset.card_pos.1 (by omega))
    · intro x hx
      exact Finset.mem_erase.2 ⟨fun e => hρ (e ▸ hx), hρτ (Finset.mem_insert_of_mem hx)⟩
  · rintro ⟨σ, ⟨⟨-, hvσ, hσ⟩, hρσ, hcard⟩, rfl⟩
    exact ⟨hσ, Finset.insert_subset_insert v hρσ, by rw [Finset.card_insert_of_notMem hvσ]; omega⟩

/-- The link of a vertex of a `d`-dimensional normal pseudomanifold, `d ≥ 2`, is a
`(d − 1)`-dimensional normal pseudomanifold (arXiv:1602.04131, Section 6). -/
theorem IsNormalPseudomanifold.link_singleton {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 2 ≤ d) (hK : IsNormalPseudomanifold K d) {v : ι} (hv : {v} ∈ K) :
    IsNormalPseudomanifold (link K {v}) (d - 1) := by
  obtain ⟨hcw, -, hlinks⟩ := hK
  rw [isClosedWeakPseudomanifold_iff, isWeakPseudomanifold_iff, isPure_iff] at hcw
  obtain ⟨⟨hpure, hweak⟩, hbd⟩ := hcw
  have hface : ∀ {ρ}, ρ ∈ link K {v} → v ∉ ρ ∧ insert v ρ ∈ K := fun hρ => by
    obtain ⟨-, hdis, hρv⟩ := mem_link.1 hρ
    rw [Finset.union_comm, Finset.singleton_union] at hρv
    exact ⟨Finset.disjoint_singleton_right.1 hdis, hρv⟩
  have henc : ∀ {ρ}, ρ ∈ link K {v} → ((link K {v}).incidentFacets (d - 1) ρ).encard =
      (K.incidentFacets d (insert v ρ)).encard := fun hρ => by
    rw [incidentFacets_link_singleton (by omega) (hface hρ).1, Set.InjOn.encard_image]
    intro σ hσ τ hτ h
    rw [← Finset.erase_insert (hface (mem_incidentFacets_iff.1 hσ).1).1, h,
      Finset.erase_insert (hface (mem_incidentFacets_iff.1 hτ).1).1]
  have hridge : ∀ {ρ}, (link K {v}).IsRidge (d - 1) ρ → K.IsRidge d (insert v ρ) := fun hρ => by
    rw [isRidge_iff] at hρ ⊢
    refine ⟨(hface hρ.1).2, ?_⟩
    rw [Finset.card_insert_of_notMem (hface hρ.1).1, hρ.2]
    omega
  refine ⟨isClosedWeakPseudomanifold_iff.2 ⟨isWeakPseudomanifold_iff.2
    ⟨isPure_iff.2 fun σ hσ => ?_, fun ρ hρ => ?_⟩, ?_⟩, ?_, fun σ hσ hcard => ?_⟩
  · obtain ⟨τ, hτ, hστ, hcard⟩ := hpure _ (hface hσ).2
    have hτ' : τ ∈ K.incidentFacets d (insert v σ) := mem_incidentFacets_iff.2 ⟨hτ, hστ, hcard⟩
    rw [incidentFacets_link_singleton (by omega) (hface hσ).1] at hτ'
    obtain ⟨τ', hτ', -⟩ := hτ'
    exact ⟨τ', mem_incidentFacets_iff.1 hτ'⟩
  · rw [henc (isRidge_iff.1 hρ).1]
    exact hweak (hridge hρ)
  · refine pseudomanifoldBoundary_eq_bot_iff.2 fun ρ hρ => ?_
    rw [isBoundaryRidge_iff] at hρ
    refine pseudomanifoldBoundary_eq_bot_iff.1 hbd (insert v ρ)
      (isBoundaryRidge_iff.2 ⟨hridge hρ.1, ?_⟩)
    rw [← henc (isRidge_iff.1 hρ.1).1]
    exact hρ.2
  · exact hlinks {v} hv (by simp; omega)
  · rw [link_link (Finset.disjoint_singleton_left.2 (hface hσ).1), Finset.singleton_union]
    refine hlinks _ (hface hσ).2 ?_
    rw [Finset.card_insert_of_notMem (hface hσ).1]
    omega

end TopComb.Pseudomanifold
