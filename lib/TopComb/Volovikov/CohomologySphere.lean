module

public import TopComb.Volovikov.BorelComparison
public import TopComb.Volovikov.CharacterCover
public import TopComb.Volovikov.CharacterIndex
public import TopComb.Volovikov.FieldAcyclic

@[expose] public section

/-!
# Volovikov's obstruction for cohomology spheres

The comparison on chains works for any group. An equivariant map from an
acyclic-through-`n` source to a target with no cohomology above `n` forces
the target's index to be infinite. For a compact Hausdorff space acted on
by a finite elementary abelian group, the character bound then forces a
global fixed point. The proof uses singular cohomology throughout.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti Module

namespace TopComb.Volovikov

/-- Ordinary singular cohomology with coefficients in the field `k`. -/
abbrev fieldCohomology (k : Type) [Field k] (X : Type) [TopologicalSpace X] (j : ℕ) :=
  (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) j

/-- Vanishing reduced cohomology through degree `n`, with the source nonempty.
The degree-zero condition requires exactly one path component. -/
def AcyclicThrough (k : Type) [Field k] (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  finrank k (fieldCohomology k X 0) = 1 ∧
    ∀ j, 0 < j → j ≤ n → Subsingleton (fieldCohomology k X j)

/-- The singular cohomology of an `n`-sphere over a field, including the
two-dimensional degree-zero group for the zero-sphere. -/
def IsCohomologySphere (k : Type) [Field k] (Y : Type) [TopologicalSpace Y] (n : ℕ) : Prop :=
  finrank k (fieldCohomology k Y 0) = (if n = 0 then 2 else 1) ∧
    (0 < n → finrank k (fieldCohomology k Y n) = 1) ∧
    ∀ j, 0 < j → j ≠ n → Subsingleton (fieldCohomology k Y j)

variable {p : ℕ} [Fact p.Prime] {G X Y : Type} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] {n : ℕ}

/-- A map across complementary vanishing ranges makes the target's Borel
pullback injective in every degree. -/
theorem volovikovIndex_eq_top_of_equivariant (hX : AcyclicThrough (ZMod p) X n)
    (hY : ∀ j, n < j → Subsingleton (fieldCohomology (ZMod p) Y j))
    (f : EquivariantMap G X Y) : volovikovIndex p G Y = ⊤ := by
  let : PathConnectedSpace X :=
    pathConnectedSpace_of_finrank_singularCohomology_zero_eq_one (ZMod p) (TopCat.of X) hX.1
  have hepi := epi_borelBaseProj_of_equivariant (ZMod p) (n := n)
    (fun j hj hjn => isZero_singularHomology_of_subsingleton_singularCohomology
      (ZMod p) (TopCat.of X) j (hX.2 j hj hjn))
    (fun j hj => isZero_singularHomology_of_subsingleton_singularCohomology
      (ZMod p) (TopCat.of Y) j (hY j hj)) f
  exact eq_top_iff.mpr (le_iInf₂ fun j hj =>
    (hj (injective_borelBaseProj_singularCohomologyMap_of_epi (ZMod p) j (hepi j))).elim)

variable [Finite G] [CompactSpace Y] [T2Space Y]

/-- A compact Hausdorff space without global fixed points has finite index. -/
theorem volovikovIndex_lt_top_of_compactSpace
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y) : volovikovIndex p G Y < ⊤ := by
  obtain ⟨m, χ, φ, hχ, hφ, heq, hreal, hcov⟩ :=
    exists_character_cover_of_compactSpace hcomm hexp hfree
  exact (volovikovIndex_le_of_characters hcomm hexp χ hχ φ hφ heq hreal hcov).trans_lt
    (ENat.natCast_lt_top _)

/-- Volovikov's obstruction only needs vanishing *above* the cutoff in the target. -/
theorem not_equivariant_of_cohomology_vanishing
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hX : AcyclicThrough (ZMod p) X n)
    (hY : ∀ j, n < j → Subsingleton (fieldCohomology (ZMod p) Y j)) :
    ¬ Nonempty (EquivariantMap G X Y) := by
  rintro ⟨f⟩
  exact (volovikovIndex_lt_top_of_compactSpace hcomm hexp hfree).ne
    (volovikovIndex_eq_top_of_equivariant hX hY f)

/-- Volovikov's lemma for compact Hausdorff mod-`p` cohomology spheres.
Only global fixed points are excluded. Individual stabilizers may be nontrivial. -/
theorem not_equivariant_of_cohomologySphere
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hX : AcyclicThrough (ZMod p) X n) (hY : IsCohomologySphere (ZMod p) Y n) :
    ¬ Nonempty (EquivariantMap G X Y) :=
  not_equivariant_of_cohomology_vanishing hcomm hexp hfree hX
    (fun j hj => hY.2.2 j (by omega) (by omega))

end TopComb.Volovikov
