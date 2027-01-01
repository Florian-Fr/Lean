module

public import TopComb.FacetTransversals.Replacement

/-!
# Polytopal spheres from lower triangulations

The original family is the boundary of a cyclic polytope with parameters
`Mi+j`. The family obtained by replacing the facets in the full blocks is
also realized by a simplicial polytope.
-/

@[expose] public section

open Finset TopComb.NearlyNeighborly TopComb.Polytope TopComb.HypergraphMatching
open scoped Classical

namespace TopComb.FacetTransversals

noncomputable section

variable {ι : Type*} [DecidableEq ι] {m r b d M : ℕ} {V : Finset ι}
  {L : List (Finset (Fin b))} {z : Fin b → ℚ}

/-- A realization of a uniform family as the facets of a polytopal PL sphere.
The map on the ground set is injective and each image point is a vertex. -/
def BoundaryRealization (V : Finset ι) (A : Finset (Finset ι))
    (p : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  let P := convexHull ℝ (p '' (V : Set ι))
  Uniform V d A ∧ Set.InjOn p V ∧ (∀ i ∈ V, IsExactOn p V {i}) ∧
    Convex.IsPolytope P ∧ IsSimplicial P ∧ Module.finrank ℝ (vectorSpan ℝ P) = d ∧
    (boundaryComplex P).IsCombinatorialSphere (d - 1) ∧
    ∀ F ⊆ V, #F = d → (F ∈ A ↔ F.image p ∈ boundaryComplex P)

theorem boundaryRealization_of_lift {A : Finset (Finset ι)} {x w : ι → ℝ}
    (hd : 2 ≤ d) (hn : d + 1 < #V) (hx : Function.Injective x)
    (hg : ∀ U, #U = d + 2 → difference x w U ≠ 0) (hun : Uniform V (d + 1) A)
    (hA : ∀ F ⊆ V, #F = d + 1 → (F ∈ A ↔ OnLift V x w F)) :
    BoundaryRealization V A (liftPoint d x w) := by
  have hv (i) (hi : i ∈ V) := liftPoint_vertex hd hx w hi
  have hg' := liftPoint_generic hx hg V
  have hsize : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) < #V := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨hp, hs, hf⟩ := hg'.isSimplicial hsize hv
  rw [finrank_euclideanSpace_fin] at hf
  refine ⟨hun, injOn_of_forall_isExactOn hv, hv, hp, hs, hf,
    isCombinatorialSphere_boundaryComplex hp hs (by omega) hf, fun F hF hc => ?_⟩
  rw [hA F hF hc, image_mem_boundaryComplex_iff hF hv, mem_supportComplex]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨card_pos.1 (by omega), (exactOn_of_sign_on hx hc hF ha).isSupportedOn
      (not_subset.1 fun h => by have := card_le_card h; omega)⟩
  exact fun h => sign_of_exactOn hx hc (h.2.isExactOn hg' hsize hv)

/-- A family given by the sign rule on a moment curve before any replacement. -/
def cyclicFamily (m b r d M : ℕ) :=
  ((ground m b r).powersetCard (d + 1)).filter (CyclicTest M r)

/-- The original sign rule gives exactly the facets of a cyclic polytope. The
highest-power coordinate is placed first. -/
theorem cyclic_realization (hM : b ≤ M) (hd : 2 ≤ d) (hn : d + 1 < #(ground m b r)) :
    BoundaryRealization (ground m b r) (cyclicFamily m b r d M)
      (liftPoint d (node M) (fun x => node M x ^ (d + 1))) := by
  refine boundaryRealization_of_lift hd hn (node_injective hM) ?_ ?_ ?_
  · intro U hu
    rw [difference_monomial (node_injective hM) hu]
    exact one_ne_zero
  · intro F h
    exact mem_powersetCard.1 (mem_filter.1 h).1
  intro F hF hc
  rw [cyclicFamily, mem_filter, and_iff_right (mem_powersetCard.2 ⟨hF, hc⟩)]
  unfold CyclicTest OnLift
  refine exists_congr fun a => forall_congr' fun i => forall_congr' fun _ =>
    forall_congr' fun hi => ?_
  rw [difference_monomial (node_injective hM) (by rw [card_insert_of_notMem hi, hc]), one_mul]

/-- The modified family realizes a triangulated sphere whenever each local
list is a lower triangulation in general position and there is at least one
vertex outside each full block. -/
theorem replacements_realization (hs : Spaced M (d + 1) z) (hl : LowerList (d + 1) z L)
    (he : Even (d + 1)) (hd : 2 ≤ d) (hn : d + 1 < #(ground m b r))
    (hm : b < #(ground m b r)) :
    BoundaryRealization (ground m b r) (replacements m r (d + 1) M L)
      (liftPoint d (node M) (patchedHeight M (d + 1) z)) :=
  boundaryRealization_of_lift hd hn (node_injective hs.large) (patched_generic hs hl)
    (fun _ h => (mem_replacements.1 h).1)
    (fun _ hF hc => onLift_replacements hs hl he (by omega) hm hF hc)

end

end TopComb.FacetTransversals
