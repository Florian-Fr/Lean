module

public import TopComb.Covering.CyclicObstruction
public import TopologicalFLM.CellObstructions
public import TauCeti.Topology.CWComplex.Classical.OrbitSpace
public import TauCeti.Topology.Covering.Equivariant
public import TopComb.Covering.FiniteDold

@[expose] public section
noncomputable section

namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover

open Set Topology TauCeti EquivariantMorse ContinuousMap Postnikov Examples
open Topology.RelCWComplex
open scoped Pointwise

variable {G E B V : Type} [Group G] [Fintype G] [Nontrivial G] [Fintype V]
  [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (K : AbstractSimplicialComplex V)

/-- The group-independent bound in Corollary 25 with homotopy domination of the base. -/
theorem uniform_dominated {p : C(E,B)} (hp : IsQuotientCoveringMap p G)
    {d : ℕ} (hd : ConnectedBelow E d) (hpos : 0 < d) (a : C(B,K.Realization)) (b : C(K.Realization,B))
    (hab : (ContinuousMap.id B).Homotopic (b.comp a)) : Estimates 1 d (Fintype.card V) :=
  uniform_dominated_of_inputs K principal_classification finite_dold hp hd hpos a b hab

/-- Corollary 25 for every nontrivial finite group. -/
theorem principal_uniform {p : C(E,K.Realization)} (hp : IsQuotientCoveringMap p G)
    {d : ℕ} (hd : ConnectedBelow E d) (hpos : 0 < d) : Estimates 1 d (Fintype.card V) :=
  principal_uniform_of_inputs K principal_classification finite_dold hp hd hpos

/-- The numerical form of Corollary 25 with the constant from the Postnikov construction. -/
theorem principal_uniform_numeric {p : C(E,K.Realization)} (hp : IsQuotientCoveringMap p G)
    {d : ℕ} (hd : ConnectedBelow E d) (hpos : 0 < d) :
    (d : ℝ) ≤ 110592 * Real.log (Fintype.card V : ℝ)^2 ∧
      Real.exp (Real.sqrt ((d : ℝ) / 110592)) ≤ (Fintype.card V : ℝ) := by
  have hc : Postnikov.constant 1 = 110592 := by norm_num [constant_eq, Nat.factorial]
  simpa only [Estimates,hc] using principal_uniform K hp hd hpos

/-- The same order-independent estimate for homotopy triangulations of spherical quotients. -/
theorem spherical_uniform (d : ℕ) [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (g : G) (x : Sphere d), g • x = x → g = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Estimates 1 d (Fintype.card V) :=
  spherical_uniform_of_inputs K principal_classification finite_dold d free e

/-- In the order-dependent spherical bound the remaining external input is Morse density. -/
theorem spherical_explicit_of_density (density : DensityInput) (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (g : G) (x : Sphere d), g • x = x → g = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Bound d (Fintype.card G) (Fintype.card V) :=
  spherical_dold_explicit K density finite_cell_dold d free e

end TopologicalFLM.ConnectedCover
