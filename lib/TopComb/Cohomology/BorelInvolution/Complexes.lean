module

public import TopComb.Cohomology.BorelInvolution.Localization
public import TopComb.GCW.BorelFixedCells

/-!
# Involutions on complexes and integral Borel cohomology

For a finite dimensional `G`-complex `X`, `G = ℤ/2`, the fixed point set is taut for Borel
cohomology and its complement is of finite type (`BorelInvolution.taut_and_finiteType`), so the
isomorphism `H*_G(X; R) ⊗ 𝔽₂ ≅ H*(X^G; 𝔽₂)` of `TopComb.BorelInvolution.fixedPointsEquiv` holds
without further hypotheses. The number of cells is arbitrary.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.BorelInvolution

open Volovikov.Periodicity (Cg)
open CyclicCohomologyRing

variable {R : Type} [CommRing R] (π : ResidueTwo R) (s : Coh 2 1) {X : Type} [TopologicalSpace X]
  [MulAction (Cg 2) X] [ContinuousSMul (Cg 2) X]

/-- A space with the structure of a `G`-complex is a Hausdorff space. -/
theorem t2Space_of_univ (K : GCWComplex (Cg 2) (univ : Set X)) : T2Space X := by
  have := K.t2Space
  exact (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

/-- **The hypotheses of the localization theorem** hold for finite dimensional complexes with an
action of the group of order two. -/
theorem taut_and_finiteType (K : GCWComplex (Cg 2) (univ : Set X)) {d : ℕ}
    (hd : K.skeletonLT d = univ) :
    IsBorelTaut (ModuleCat.of R R) (fixedSetSubMulAction (Cg 2) X) ∧
      IsFiniteSType R (powersT π s) (subMulActionCompl (fixedSetSubMulAction (Cg 2) X)) := by
  have hs : K.IsSubcomplex (fixedSetSubMulAction (Cg 2) X : Set X) ∅ := by
    have h := ElementaryLocalization.fixed_subcomplex K ⊤
    rwa [ElementaryLocalization.fixed_top] at h
  let L := hs.rel
  have hL : L.skeletonLT d = univ := by
    change _ ∪ K.skeletonLT d = univ
    rw [hd, union_univ]
  refine ⟨isBorelTaut_of_cofibration _ _ L.isGCofibration,
    OrbitCover.finiteType_cells L hL (Set.toFinite _) fun n j => ?_⟩
  have : Fact (Nat.card (Cg 2)).Prime := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    exact Nat.prime_two⟩
  rcases (L.isotropy n j).eq_bot_or_eq_top_of_prime_card with h | h
  · rw [h]
    exact bot_mem_borelFamily_powersT π s
  · rw [← L.stabilizer_charMap_center] at h
    exact absurd (L.base_subset_skeletonLT n
      fun g => mem_stabilizer_iff.mp (h ▸ Subgroup.mem_top g)) (L.charMap_center_mem n j).2

end TopComb.BorelInvolution
