module

public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.ManifoldCells
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension

@[expose] public section

/-!
# Čech and singular cohomology relative to complements of compact sets

Let `Y` be a Hausdorff, second countable space that is locally Euclidean of dimension `n`. The
comparison maps `Ȟ^q(Y, Y ∖ K; M) → H^q(Y, Y ∖ K; M)` from Čech to singular cohomology become
bijective in the direct limit over the compact sets `K ⊆ Y`:

* `AlexanderDuality.exists_restrictMap_eq_zero`: a class of `Ȟ^q(Y, Y ∖ K; M)` whose singular class
  vanishes restricts to zero in `Ȟ^q(Y, Y ∖ L; M)` for a compact set `L ⊇ K`;
* `AlexanderDuality.exists_cechToSingularRel_eq`: every class of `H^q(Y, Y ∖ K; M)` restricts, for
  a compact set `L ⊇ K`, to the singular class of a class of `Ȟ^q(Y, Y ∖ L; M)`.

This is the five lemma for the pairs `(Y, Y ∖ K)` (`Cech.pairLadder`).

For an open embedding `j : Y → Z` into a paracompact Hausdorff space and a set `N` containing the
closure of an open neighbourhood of `Z ∖ j(Y)`, excision gives
`Ȟ^q(Z, N; M) ≅ Ȟ^q(Y, j⁻¹(N); M)` (`AlexanderDuality.isIso_cohomologyMap_openEmbedding`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology

namespace TopComb.AlexanderDuality

open Cech

section Compacts

variable {Y : TopCat.{0}}

/-- The complements of the compact sets, indexed by the compact sets ordered by reverse
inclusion. -/
def complCompacts (Y : TopCat.{0}) (K : (Compacts Y)ᵒᵈ) : Set Y :=
  ((OrderDual.ofDual K : Compacts Y) : Set Y)ᶜ

theorem monotone_complCompacts (Y : TopCat.{0}) : Monotone (complCompacts Y) :=
  fun _ _ h => compl_subset_compl.2 h

variable [T2Space Y] [SecondCountableTopology Y] {n : ℕ} (hY : IsLocallyEuclidean n Y)
  {R : Type} [CommRing R] (M : ModuleCat.{0} R) (q : ℕ)

include hY

/-- **The five lemma for the pairs `(Y, Y ∖ K)`**: the comparison maps from Čech to singular
cohomology are eventually bijective along the compact sets `K`. -/
theorem bij_cRel_complCompacts :
    GermLadder.Bij ((pairLadder (monotone_complCompacts Y) R M).cRel q) := by
  have := hY.locallyCompactSpace
  have hW : ∀ W : Set Y, IsOpen W → ∀ q, IsIso (cechToSingular (TopCat.of W) R M q) :=
    fun W hW q => isIso_cechToSingular_of_isLocallyEuclideanAt R M
      (fun x => ⟨n, le_rfl, isLocallyEuclidean_iff.1 hY x⟩) hW q
  have ho : ∀ K : (Compacts Y)ᵒᵈ, IsOpen (complCompacts Y K) := fun K =>
    (OrderDual.ofDual K).isCompact.isClosed.isOpen_compl
  refine GermLadder.bij_cRel _ (fun q => bij_cAbs_of_isIso _ R M
    (isIso_cechToSingular_of_isLocallyEuclidean R M hY q)) (bij_cInn _ R M (fun K => ?_)
      fun K q => hW _ (ho K) q) q
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset (OrderDual.ofDual K).isCompact
  refine ⟨OrderDual.toDual ⟨L, hL⟩, fun x hx => interior_subset (hKL hx), ?_⟩
  change closure (Lᶜ) ⊆ ((OrderDual.ofDual K : Compacts Y) : Set Y)ᶜ
  rw [closure_compl]
  exact compl_subset_compl.2 hKL

/-- **Classes that vanish in singular cohomology**: a class of `Ȟ^q(Y, Y ∖ K; M)` whose singular
class vanishes restricts to zero in `Ȟ^q(Y, Y ∖ L; M)` for a compact set `L ⊇ K`. -/
theorem exists_restrictMap_eq_zero (K : Compacts Y)
    (x : cohomology PUnit.{1} Y ((K : Set Y)ᶜ) M q)
    (hx : (cechToSingularRel Y R M q ((K : Set Y)ᶜ)).hom x = 0) :
    ∃ (L : Compacts Y) (h : K ≤ L),
      (restrictMap M q (compl_subset_compl.2 h : ((L : Set Y)ᶜ) ⊆ (K : Set Y)ᶜ)).hom x = 0 := by
  obtain ⟨L, h, e⟩ := (bij_cRel_complCompacts hY M q).1 (OrderDual.toDual K) x hx
  exact ⟨OrderDual.ofDual L, h, e⟩

/-- **Singular classes come from Čech classes**: every class of `H^q(Y, Y ∖ K; M)` restricts, for
a compact set `L ⊇ K`, to the singular class of a class of `Ȟ^q(Y, Y ∖ L; M)`. -/
theorem exists_cechToSingularRel_eq (K : Compacts Y)
    (y : (TopPair.ofSubset ((K : Set Y)ᶜ)).singularCohomology (ModuleCat.of R R) R M q) :
    ∃ (L : Compacts Y) (h : K ≤ L) (x : cohomology PUnit.{1} Y ((L : Set Y)ᶜ) M q),
      (cechToSingularRel Y R M q ((L : Set Y)ᶜ)).hom x =
        (Smith.cohomologyMap (singularPairMap R
          (compl_subset_compl.2 h : ((L : Set Y)ᶜ) ⊆ (K : Set Y)ᶜ)) M q).hom y := by
  obtain ⟨L, h, x, e⟩ := (bij_cRel_complCompacts hY M q).2 (OrderDual.toDual K) y
  exact ⟨OrderDual.ofDual L, h, x, e⟩

end Compacts

section Excision

variable {Y Z : TopCat.{0}} [ParacompactSpace Y] [ParacompactSpace Z] [T2Space Z] {j : Y ⟶ Z}
  (hj : IsOpenEmbedding j) {P N : Set Z} (hP : IsOpen P) (hjP : (range j)ᶜ ⊆ P)
  (hPN : closure P ⊆ N) {R : Type} [CommRing R] (M : ModuleCat.{0} R) (q : ℕ)

include hj hP hjP hPN in
/-- **Excision along an open embedding in Čech cohomology**: for an open embedding `j : Y → Z` of
paracompact Hausdorff spaces and a set `N ⊆ Z` containing the closure of an open neighbourhood
`P` of `Z ∖ j(Y)`, the map `j^* : Ȟ^q(Z, N; M) → Ȟ^q(Y, j⁻¹(N); M)` is an isomorphism. -/
theorem isIso_cohomologyMap_openEmbedding :
    IsIso (cohomologyMap (G := PUnit.{1}) .rel M q j.hom.continuous (fun _ _ => rfl)
      (subset_rfl : j ⁻¹' N ⊆ j ⁻¹' N)) := by
  let e : Y ≃ₜ range j := hj.isEmbedding.toHomeomorph
  have : ParacompactSpace (range j) := e.symm.isClosedEmbedding.paracompactSpace
  have h₁ := isIso_cohomologyMap_restrict_open (Y := Z) (A := range j) (N := N) hj.isOpen_range
    hP hjP hPN M q
  have h₂ := isIso_cohomologyMap_homeomorph (M := M) (n := q) e
    (A := j ⁻¹' N) (B := Subtype.val ⁻¹' N) (fun _ hx => hx) (fun _ hx => hx)
  exact isIso_cohomologyMap_comp (M := M) (n := q) continuous_subtype_val e.continuous
    (C := N) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) h₁ h₂

end Excision

end TopComb.AlexanderDuality
