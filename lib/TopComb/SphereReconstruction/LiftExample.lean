module

public import TopComb.SphereReconstruction.Main
public import TopComb.SphereReconstruction.Example
public import TopComb.SphereReconstruction.Reverse

/-!
# Lifting graph isomorphisms by a verified table

The table and order can be given on any isomorphic copy of the graph. In particular
the nine-vertex sphere of `Example` has a verified table in reverse order, and satisfies the
conclusion of Theorem 1.2 of arXiv:2401.04220.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb.SphereReconstruction

variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {n m : ℕ} {V : Type*} {G : SimpleGraph V}

private theorem mem_reindex (a : G ≃g facetRidgeGraph K n)
    {α : Type*} (F : Facet K n → Finset α) (S : Set (Facet K n)) :
      S ∈ stars F ↔ (a ⁻¹' S) ∈ stars (F ∘ a) := by
    constructor
    · rintro ⟨⟨v, hv⟩, σ, rfl⟩
      obtain ⟨u, rfl⟩ := a.surjective v
      exact ⟨⟨u, hv⟩, σ, rfl⟩
    · rintro ⟨⟨u, hu⟩, σ, he⟩
      refine ⟨⟨a u, hu⟩, σ, ?_⟩
      ext v
      obtain ⟨x, rfl⟩ := a.surjective v
      exact Set.ext_iff.mp he x

theorem stars_eq_of_reindex (a : G ≃g facetRidgeGraph K n)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m)
    (h : stars (facetMap a) = stars (facetMap (a.trans e))) :
    stars (fun v : Facet K n => v.val) = stars (facetMap e) := by
  ext S
  rw [mem_reindex a, mem_reindex a (facetMap e)]
  exact Set.ext_iff.mp h _

/-- A table verified on the ordered graph certifies the lift for any other
shellable triangulated sphere with this graph. -/
theorem lifts_of_verified [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hK : K.IsShellable n) (hL : L.IsShellable m)
    (ek : Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (el : Nerve.Poly L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (a : G ≃g facetRidgeGraph K n) (e : facetRidgeGraph K n ≃g facetRidgeGraph L m)
    {r : V → ℕ} {F : V → Finset V}
    (hs : Shells G (stars (facetMap a)) r) (hv : Verified G r F) : Lifts e := by
  have h := twoFacets_of_homeomorph_sphere hK.finite_faces ek
  have h' := twoFacets_of_homeomorph_sphere hL.finite_faces el
  obtain ⟨_, ht⟩ := exists_shells hL (a.trans e)
  exact lifts_of_stars hK hL (FaceNumbers.ne_bot_of_homeomorph_sphere ek)
    (FaceNumbers.ne_bot_of_homeomorph_sphere el) h h' e (stars_eq_of_reindex a e
      (hv.unique (h.isFacetGraph a).isStarSystem (h'.isFacetGraph (a.trans e)).isStarSystem hs ht))

namespace Example

/-- The underlying precomplex of the nine-vertex sphere. -/
abbrev complex := sphere.toPreAbstractSimplicialComplex

/-- The index graph gives the actual facet-ridge graph of the complex. -/
noncomputable def graphIso : graph ≃g facetRidgeGraph complex 3 where
  toEquiv := Equiv.ofBijective (fun i => (⟨facet i, mem_sphere_iff.mpr
    ⟨Finset.card_pos.mp (by rw [card_facet]; decide), i, Finset.Subset.rfl⟩,
    card_facet i⟩ : Facet complex 3)) (by
      constructor
      · exact fun i j h => isShellingOrder_facet.injective (congrArg Subtype.val h)
      · rintro ⟨σ, hσ, hc⟩
        obtain ⟨-, j, hj⟩ := mem_sphere_iff.mp hσ
        exact ⟨j, Subtype.ext (Finset.eq_of_subset_of_card_le hj (by rw [hc, card_facet])).symm⟩)
  map_rel_iff' := by
    intro i j
    change RidgeAdjacent 3 (facet i) (facet j) ↔ Adj i j
    rw [ridgeAdjacent_iff_card_inter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    intro he
    unfold Adj at h
    rw [he, Finset.inter_self, card_facet] at h
    contradiction

/-- Theorem 1.2 of arXiv:2401.04220 holds for the nine-vertex sphere of `Example`. -/
theorem lifts (hL : L.IsShellable m)
    (el : Nerve.Poly L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e : facetRidgeGraph complex 3 ≃g facetRidgeGraph L m) : Lifts e := by
  obtain ⟨h⟩ := nonempty_homeomorph_sphere
  exact lifts_of_verified ((AbstractSimplicialComplex.isShellable_def _ _).mp isShellable)
    hL ((Nerve.realizationHomeomorph sphere).symm.trans h) el graphIso e
    reverse_shells verified_table

end Example

end TopComb.SphereReconstruction
