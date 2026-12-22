module

public import TopComb.GCW.BorelFixedCells
public import TopComb.GroupTheory.ElementaryDimension

/-!
# Chapter III, Section 4. Fixed subpairs and the hyperplane sum

The restriction of singular Borel cohomology to a subgroup fixed pair
is an isomorphism after inverting the indicated character products. The
dimension formula for real representations uses fixed subspaces directly.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb
open scoped Classical

namespace TomDieck

section Subgroups

open ElementaryLocalization

variable {G X : Type} [CommGroup G] {p : ℕ} [Fact p.Prime]
  (hexp : ∀ g : G, g ^ p = 1) (H : Subgroup G)

include hexp

/-- The family in **(4.36)**, p. 205. Exactly the orbits whose stabilizer
does not contain `H` are killed. -/
theorem family_III_4_36 (K : Subgroup G) :
    K ∈ borelFamily (ZMod p) (denominators p H) ↔ ¬ H ≤ K :=
  mem_family hexp H K

variable [Finite G] [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] (hX : Cech.Finitistic X)

include hX

/-- **Display (4.36)**, single spaces. -/
theorem display_III_4_36_absolute (M : ModuleCat.{0} (ZMod p))
    (htaut : IsBorelTaut M (fixed H X)) :
    IsBorelLocalIso M (denominators p H) (Volovikov.subMulActionIncl (fixed H X)) :=
  localization hexp hX M H htaut

/-- **Display (4.36)**, pairs. Inverting products of characters nontrivial
on `H` makes restriction to the `H`-fixed pair an isomorphism. -/
theorem display_III_4_36 (A : SubMulAction G X) (M : ModuleCat.{0} (ZMod p))
    (hA : IsClosed (A : Set X)) (hx : IsBorelTaut M (fixed H X))
    (ha : IsBorelTaut M (fixed H A)) :
    PairLocalization.Relative M (denominators p H)
      (TopCat.ofHom (borelBaseProj G X)) (fixedIncl H A) :=
  relative H A hexp hX M hA hx ha

end Subgroups

open ElementaryLocalization

/-- **Display (4.36)** on bounded-dimensional equivariant CW complexes.
The two CW structures can be chosen independently. Their fixed sets are
automatically subcomplexes, and no separate tautness assumptions are needed. -/
theorem display_III_4_36_cells {G X : Type} [CommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ g : G, g ^ p = 1) (H : Subgroup G)
    [TopologicalSpace X] [MulAction G X] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
    [ContinuousSMul G X] (K : GCWComplex G (Set.univ : Set X)) {d : ℕ}
    (hd : K.skeletonLT d = Set.univ) (A : SubMulAction G X)
    (L : GCWComplex G (Set.univ : Set A)) {e : ℕ} (he : L.skeletonLT e = Set.univ)
    (M : ModuleCat.{0} (ZMod p)) :
    PairLocalization.Relative M (denominators p H)
      (TopCat.ofHom (borelBaseProj G X)) (fixedIncl H A) :=
  cellular_pair K H hexp hd A L he M

open BorelSmith

/-- **Theorem (4.40)** for linear spheres, p. 206. For every fixed subspace,
the difference from the global fixed dimension is the sum of the differences
over all hyperplanes containing the subgroup. This includes empty spheres. -/
theorem theorem_III_4_40_linear {G : Type*} [CommGroup G] [Fintype G] {p : ℕ}
    [Fact p.Prime] (hexp : ∀ x : G, x ^ p = 1) (V : FDRep ℝ G) (K : Subgroup G) :
    linearSphereDim V K - linearSphereDim V ⊤ =
      ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => K ≤ H ∧ H.index = p),
        (linearSphereDim V H - linearSphereDim V ⊤) :=
  linearSphere_formula hexp V K

end TomDieck
