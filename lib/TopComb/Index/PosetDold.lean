module

public import TopComb.EquivariantComparison.FreePosetMap
public import TopComb.Index.GIndexBounds

/-!
# Dold's theorem for monotone maps to free posets

Let `G` be a nontrivial finite group. The faces of the join `E_n G = G^{*(n+1)}` form a poset, on
which `G` acts by order automorphisms. If this poset has an equivariant monotone map to a finite
poset `Q` with a free action of `G`, then `Q` has a chain of at least `n + 1` elements
(`TopComb.lt_of_equivariant_monotone_of_free`). The length of the chains is bounded by a strictly
monotone rank function on `Q`.

The monotone map induces an equivariant map from the barycentric subdivision of `E_n G` to the order
complex of `Q`. The action on the order complex is free, so that its `G`-index is at most its
dimension, and the `G`-index of `E_n G` is `n`.

## References

* A. Dold, *Simple proofs of some Borsuk–Ulam results*, Contemp. Math. 19 (1983), 65–69.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.2.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike

namespace TopComb

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.faceMulAction isSimplicialAction_orderComplex_of_covariant
  faceMulActionPre covariantClass_face

/-- **Dold's theorem for free posets.** Let `G` be a nontrivial finite group and let `Q` be a finite
poset on which `G` acts freely by order automorphisms. If the face poset of `E_n G = G^{*(n+1)}` has
an equivariant monotone map to `Q`, and `Q` has a strictly monotone rank function with values below
`m`, then `n < m`. -/
theorem lt_of_equivariant_monotone_of_free {G : Type} [Group G] [Finite G] [Nontrivial G]
    {n m : ℕ} {Q : Type*} [PartialOrder Q] [Finite Q] [MulAction G Q]
    [CovariantClass G Q (· • ·) (· ≤ ·)] (hQ : ∀ (g : G) (q : Q), g • q ≤ q → g = 1)
    (rank : Q → ℕ) (hrank : StrictMono rank) (hm : ∀ q, rank q < m)
    (f : Face (GIndex.E G n).toPreAbstractSimplicialComplex →o Q)
    (hf : ∀ (g : G) (σ), f (g • σ) = g • f σ) : n < m := by
  classical
  have := IsSimplicialAction.barycentricSubdivision (K := GIndex.E G n) (G := G)
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := by
    let v : Σ _ : Fin (n + 1), G := ⟨0, 1⟩
    have := hm (f ⟨{v}, (GIndex.E G n).singleton_mem v⟩)
    exact ⟨m - 1, by omega⟩
  -- the order complex of `Q` has dimension at most `d`
  have hdim : (orderComplex Q).dimension ≤ (d : WithBot ℕ∞) := by
    rw [AbstractSimplicialComplex.dimension_le_iff]
    intro c hc
    rw [mem_orderComplex_iff] at hc
    have hinj : Set.InjOn rank (c : Set Q) := by
      intro x hx y hy hxy
      by_contra hne
      rcases hc.2.total hx hy with h | h
      · exact (hrank (lt_of_le_of_ne h hne)).ne hxy
      · exact (hrank (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy
    have hcard : c.card ≤ (Finset.range (d + 1)).card :=
      Finset.card_le_card_of_injOn rank (fun q _ => by simpa using hm q) hinj
    rw [Finset.card_range] at hcard
    exact_mod_cast (by omega : c.card - 1 ≤ d)
  have hfree : IsFreeAction G (orderComplex Q).Realization :=
    IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer (orderComplex Q) G
      fun g _ hc h => eq_one_of_map_eq_orderComplex hQ g hc h
  have hle := GIndex.gIndex_le_of_dimension_le (G := G) (orderComplex Q) hfree hdim
  -- the equivariant map from `E_n G`
  let F : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (GIndex.E G n).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := orderComplexMap f
  have hF : ∀ (g : G) (σ), F (g • σ) = g • F σ := fun g σ => by
    change orderComplexMap f (g • σ) = g • orderComplexMap f σ
    rw [orderComplexMap_apply, orderComplexMap_apply]
    exact hf g σ
  let φ : EquivariantMap G (GIndex.EG G n) (orderComplex Q).Realization :=
    { toContinuousMap := F.realizationMap.comp
        ⟨(barycentricSubdivisionRealizationHomeomorph (GIndex.E G n)).symm,
          (barycentricSubdivisionRealizationHomeomorph (GIndex.E G n)).symm.continuous⟩
      map_smul' := fun g x => by
        change F.realizationMap ((barycentricSubdivisionRealizationHomeomorph (GIndex.E G n)).symm
          (g • x)) = g • F.realizationMap
            ((barycentricSubdivisionRealizationHomeomorph (GIndex.E G n)).symm x)
        rw [barycentricSubdivisionRealizationHomeomorph_symm_smul]
        exact SimplicialJoin.realizationMap_smul _ _ F hF g _ }
  have h := (GIndex.gIndex_mono φ).trans hle
  rw [GIndex.gIndex_E] at h
  have : n ≤ d := by exact_mod_cast h
  omega

end TopComb
