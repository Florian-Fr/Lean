module

public import TopComb.Cech.ManifoldSingularIso
public import TopComb.TransformationGroups.ComplementaryDimension

@[expose] public section

/-!
# Čech and singular cohomology on fixed sets of locally smooth actions

`Cech.isIso_cechToSingular_fixedPoints`: for a locally smooth action of a group `G` on a
Hausdorff, second countable `n`-manifold `X`, every point of the fixed set `X^G` has an open
neighbourhood in `X^G` homeomorphic to `ℝᵏ` for some `k ≤ n`
(`exists_isLocallyEuclideanAt_fixedPoints`), so the comparison map
`Ȟ^q(X^G; M) → H^q(X^G; M)` is an isomorphism.
-/

noncomputable section

open CategoryTheory TopologicalSpace Set Topology Module MulAction

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X]
  [MulAction G X]

/-- **The fixed set of a locally smooth action is locally Euclidean**: for a locally smooth
action on an `n`-manifold, every fixed point has an open neighbourhood in the fixed set
homeomorphic to `ℝᵏ` for some `k ≤ n`. -/
theorem exists_isLocallyEuclideanAt_fixedPoints {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (hX : IsLocallySmooth G X)
    (y : fixedPoints G X) : ∃ k ≤ n, IsLocallyEuclideanAt y k := by
  obtain ⟨U, ρ, f, hU, -, hf, hyU, -⟩ := exists_fixedPoints_chart_of_chartedSpace (n := n) hX y.2
  exact ⟨_, (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin,
    isLocallyEuclideanAt_fixedPoints_of_chart hU hf ⟨y, hyU⟩ y.2⟩

namespace Cech

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R)

/-- **Čech and singular cohomology agree on fixed sets of locally smooth actions**: for a locally
smooth action on a Hausdorff, second countable `n`-manifold `X`, the comparison map
`Ȟ^q(X^G; M) → H^q(X^G; M)` is an isomorphism. -/
theorem isIso_cechToSingular_fixedPoints (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [T2Space X] [SecondCountableTopology X]
    (hX : IsLocallySmooth G X) (q : ℕ) :
    IsIso (cechToSingular (TopCat.of (fixedPoints G X)) R M q) :=
  isIso_cechToSingular_of_forall_isLocallyEuclideanAt R M
    (exists_isLocallyEuclideanAt_fixedPoints (n := n) hX) q

end Cech

end TopComb
