module

public import TopComb.Dimension.Refinement
public import TopComb.Nerve.PartitionNerve

/-!
# Nerve maps of spaces of covering dimension at most `n`

`TopComb.exists_partitionOfUnity_card_finsupport_le`: on a paracompact Hausdorff space `X` with
`dim X ≤ n` (PaperLib's `HasCoveringDimLE`), every open cover `U : ι → Set X` has a subordinate
partition of unity of which at most `n + 1` members are nonzero at every point. Its nerve
(`TopComb.Nerve.partitionNerveOn`, on any subset) has dimension at most `n`, and its barycentric
map `g : X → |N|` satisfies `g⁻¹(open star of i) ⊆ U i`
(`TopComb.exists_partitionOfUnity_nerve_dimension_le`).

`TopComb.exists_partitionOfUnity_homotopic_vertexSimplicialMap`: for a map `φ` from a closed
subset `A ⊆ X` to the realization of a finite complex `L`, a partition of unity of this kind,
subordinate to `X \ A` and to open sets meeting `A` in the inverse images of the open vertex stars
of `L`, gives a simplicial map `ψ` from its nerve on `A` to `L` such that `φ` is homotopic to `ψ`
composed with the barycentric map on `A`. This is the first part of the proof of Lemma II.9.1 in
G. E. Bredon, *Introduction to Compact Transformation Groups* (p. 104).
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex

namespace TopComb

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- **Partitions of unity of order at most `n + 1`.** On a paracompact Hausdorff space of
covering dimension at most `n`, every open cover `U` has a subordinate partition of unity, indexed
by the same type, of which at most `n + 1` members are nonzero at every point. -/
theorem exists_partitionOfUnity_card_finsupport_le [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X n) {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) :
    ∃ ρ : PartitionOfUnity ι X, ρ.IsSubordinate U ∧ ∀ x, (ρ.finsupport x).card ≤ n + 1 := by
  obtain ⟨W, hWo, hWU, -, hWc, hWord⟩ :=
    HasCoveringDimLE.exists_locallyFinite_shrinking hdim U hUo hUc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo (by rw [hWc])
  exact ⟨ρ, fun i => (hρ i).trans (hWU i),
    fun x => Nerve.card_finsupport_le_of_isSubordinate ρ hρ (hWord x)⟩

/-- **Nerve maps into complexes of dimension at most `n`.** On a paracompact Hausdorff space `X`
of covering dimension at most `n`, every open cover `U` has a subordinate partition of unity `ρ`
whose nerve on every subset `A ⊆ X` has dimension at most `n`, and whose barycentric map
`g : X → |N(ρ)|` (`TopComb.Nerve.partitionNerveMap`, with coordinates `(g x)ᵢ = ρ i x`) satisfies
`g⁻¹(open star of i) ⊆ U i` for every `i`. -/
theorem exists_partitionOfUnity_nerve_dimension_le [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X n) {ι : Type*} (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) :
    ∃ ρ : PartitionOfUnity ι X, ρ.IsSubordinate U ∧
      (∀ A : Set X, (Nerve.partitionNerveOn ρ A).dimension ≤ n) ∧
      ∀ i, Nerve.partitionNerveMap ρ ⁻¹' (Nerve.partitionNerve ρ).openStarRealization i ⊆ U i := by
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U hUo hUc
  exact ⟨ρ, hρ, fun A => Nerve.dimension_partitionNerveOn_le ρ fun a _ => hcard a,
    Nerve.preimage_openStarRealization_subset ρ hρ⟩

/-- **Maps into a finite complex factor through a nerve up to homotopy.** Let `X` be paracompact
Hausdorff with `dim X ≤ n`, let `L` be a complex with finitely many faces on a nonempty vertex
type `κ`, and let `φ : A → |L|` be a map on a closed subset `A ⊆ X`. There are a partition of
unity `ρ` on `X` indexed by `Option κ`, whose nerve on every subset has dimension at most `n`, and
a simplicial map `ψ` from the nerve of `ρ` on `A` to `L`, such that `φ` is homotopic to the
realization of `ψ` composed with the barycentric map `A → |N_A(ρ)|`. (In the proof, the index
`some v` is subordinate to an open set meeting `A` in `φ⁻¹(open star of v)`, and `none` to
`X \ A`.) -/
theorem exists_partitionOfUnity_homotopic_vertexSimplicialMap [ParacompactSpace X] [T2Space X]
    (hdim : HasCoveringDimLE X n) {κ : Type*} [DecidableEq κ] [Nonempty κ]
    {L : AbstractSimplicialComplex κ} (hL : L.faces.Finite) {A : Set X} (hA : IsClosed A)
    (φ : C(A, L.Realization)) :
    ∃ (ρ : PartitionOfUnity (Option κ) X)
      (ψ : PreAbstractSimplicialComplex.SimplicialMap
        (Nerve.partitionNerveOn ρ A).toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex),
      (∀ B : Set X, (Nerve.partitionNerveOn ρ B).dimension ≤ n) ∧
      φ.Homotopic (ψ.realizationMap.comp (Nerve.partitionNerveMapOn ρ A)) := by
  -- open sets of `X` meeting `A` in the inverse images of the open stars
  have hst : ∀ k : κ, ∃ t : Set X, IsOpen t ∧ Subtype.val ⁻¹' t = φ ⁻¹' L.openStarRealization k :=
    fun k => isOpen_induced_iff.1 ((L.isOpen_openStarRealization k).preimage φ.continuous)
  choose t hto hteq using hst
  let U : Option κ → Set X := fun o => o.elim Aᶜ t
  have hUo : ∀ o, IsOpen (U o) := fun o => by
    cases o with
    | none => exact hA.isOpen_compl
    | some k => exact hto k
  have hUc : ⋃ o, U o = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · obtain ⟨k, hk⟩ := L.exists_mem_openStarRealization (φ ⟨x, hx⟩)
      refine mem_iUnion.2 ⟨some k, ?_⟩
      change x ∈ t k
      have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' t k := by
        rw [hteq k]
        exact hk
      exact this
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨ρ, hρ, hcard⟩ := exists_partitionOfUnity_card_finsupport_le hdim U hUo hUc
  have hnone : ∀ a : A, ρ none a = 0 := fun a => by
    by_contra h
    exact Nerve.mem_of_isSubordinate ρ hρ h a.2
  let k₀ : κ := Classical.arbitrary κ
  let v : Option κ → κ := fun o => o.elim k₀ id
  have hv : ∀ o (a : A), ρ o a ≠ 0 → (φ a).1 (v o) ≠ 0 := by
    intro o a h
    cases o with
    | none => exact absurd (hnone a) h
    | some k =>
      have ha : a ∈ Subtype.val ⁻¹' t k := Nerve.mem_of_isSubordinate ρ hρ h
      rw [hteq k] at ha
      exact ne_of_gt ((mem_openStarRealization L).1 ha)
  exact ⟨ρ, Nerve.vertexSimplicialMap ρ φ v hv,
    fun B => Nerve.dimension_partitionNerveOn_le ρ fun a _ => hcard a,
    Nerve.homotopic_vertexSimplicialMap ρ hL φ v hv⟩

end TopComb
