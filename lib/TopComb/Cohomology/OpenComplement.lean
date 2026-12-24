module

public import TopComb.Cohomology.OpenCodimOne
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity

@[expose] public section

/-!
# Homology of open subsets with highly connected complements

Let `U` be open in an oriented Hausdorff `n`-manifold `M` without boundary. Suppose that `M` is
`r`-connected and every compact subset of `U` lies in a compact subset `K` of `U` with
`(r − 1)`-connected complement in `M`. Then `H_{n−i}(U; F) = 0` for `0 ≤ i ≤ r` and every abelian
group `F`. This is the duality argument for the cohomological dimension bound in Section 6 of
arXiv:1502.02975.

The inclusion of `M ∖ K` in `M` is `r`-connected, so `H^i_c(U; F) = 0` for `i ≤ r`
(`TopComb.OpenComplement.subsingleton_compactSupportCohomology_of_isNConnected`). The homology
assertion follows by Poincaré duality.
-/

noncomputable section

open CategoryTheory Limits Module Set TauCeti TopCat Topology TopologicalSpace

namespace TopComb.OpenComplement

set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

section Connected

variable {X : Type} [TopologicalSpace X] {A : Set X} {r : ℕ}

/-- The inclusion of an `(r − 1)`-connected subset in an `r`-connected space is `r`-connected. -/
theorem isNConnected_subtypeVal (hX : IsConnBelow (r + 1) X) (hA : IsConnBelow r A) :
    (ContinuousMap.subtypeVal A).IsNConnected r where
  exists_joined y := by
    have : PathConnectedSpace X := ((isConnBelow_one_iff X).1 (hX.mono (by omega))).2
    obtain ⟨a⟩ := hA.1
    exact ⟨a, PathConnectedSpace.joined _ _⟩
  injective k hk x := fun a b _ => (hA.2 x k hk).elim a b
  surjective k hk x := fun b =>
    ⟨default, (hX.2 ((ContinuousMap.subtypeVal A) x) k (Nat.lt_succ_of_le hk)).elim _ _⟩

/-- Relative homology of the pair `(X, A)` through degree `r`, with coefficients in any ring. -/
theorem isZero_singularHomology_ofSubset (hX : IsConnBelow (r + 1) X) (hA : IsConnBelow r A)
    (R : Type) [Ring R] {i : ℕ} (hi : i ≤ r) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularHomology (ModuleCat.of R R) i) :=
  isZero_singularHomology_of_isNConnected (isNConnected_subtypeVal hX hA) R hi

/-- Relative cohomology of `(X, A)` through degree `r`, with coefficients in any abelian group. -/
theorem isZero_singularCohomology_ofSubset (hX : IsConnBelow (r + 1) X) (hA : IsConnBelow r A)
    (F : ModuleCat.{0} ℤ) {i : ℕ} (hi : i ≤ r) :
    IsZero ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology ℤ₀ ℤ F i) :=
  isZero_singularCohomology_of_isNConnected (isNConnected_subtypeVal hX hA) F hi

end Connected

section Duality

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- Vanishing of compactly supported cohomology using a cofinal family of compact subsets
whose complements are `(r − 1)`-connected in the ambient `r`-connected space. -/
theorem subsingleton_compactSupportCohomology (F : ModuleCat.{0} ℤ) (U : Opens M)
    {r : ℕ} (hM : IsConnBelow (r + 1) M)
    (hK : ∀ K : Set M, IsCompact K → K ⊆ U →
      ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧ IsConnBelow r ↥(K'ᶜ))
    {i : ℕ} (hi : i ≤ r) :
    Subsingleton ((TopCat.of U).compactSupportCohomology ℤ₀ ℤ F i) :=
  subsingleton_compactSupportCohomology_of_isNConnected F U (fun K hKc hKU => (hK K hKc hKU).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, isNConnected_subtypeVal hM h.2.2.2⟩) hi

/-- **Homology in codimensions `0` through `r`** of an open subset of an `r`-connected oriented
manifold, under the cofinality hypothesis on compact subsets (arXiv:1502.02975, Section 6). -/
theorem subsingleton_singularHomology_of_isOpen {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (F : ModuleCat.{0} ℤ)
    (U : Opens M) {r : ℕ} (hM : IsConnBelow (r + 1) M)
    (hK : ∀ K : Set M, IsCompact K → K ⊆ U →
      ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧ IsConnBelow r ↥(K'ᶜ))
    {i m : ℕ} (hi : i ≤ r) (hm : i + m = n) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj F).obj
      (TopCat.of U)) := by
  have := subsingleton_compactSupportCohomology F U hM hK hi
  exact (bijective_dualityMap (o.comap U.isOpenEmbedding') hn F i m hm).2.subsingleton

end Duality

end TopComb.OpenComplement
