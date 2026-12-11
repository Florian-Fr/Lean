module

public import TopologicalFLM.SuperlevelCW
public import TopologicalFLM.ExplicitQuotient
public import TopologicalFLM.SimplicialModel
public import TopComb.Covering.CellDold

@[expose] public section
noncomputable section
namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover

open Set Topology Finset EquivariantMorse ContinuousMap Examples

variable {G E V : Type} [Group G] [Fintype G] [Nontrivial G] [Fintype V]
    [TopologicalSpace E] [MulAction G E] (K : AbstractSimplicialComplex V)

theorem principal_dold (cl : ClassificationInput) (dold : CellDold) {p : C(E,K.Realization)}
    (hp : IsQuotientCoveringMap p G) {d : ℕ} (hd : ConnectedBelow E d) (hd' : 0 < d) :
    Postnikov.Estimates 1 d (Fintype.card V) :=
  principal_uniform_of_inputs K cl dold.toDold hp hd hd'

theorem spherical_dold (cl : ClassificationInput) (dold : CellDold) (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (t : G) (x : Sphere d), t • x = x → t = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Postnikov.Estimates 1 d (Fintype.card V) :=
  spherical_uniform_of_inputs K cl dold.toDold d free e

theorem spherical_dold_explicit (density : DensityInput) (dold : CellDold) (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (t : G) (x : Sphere d), t • x = x → t = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Bound d (Fintype.card G) (Fintype.card V) :=
  spherical_explicit_of_inputs K density covers_lift dold.toDold d free e
end TopologicalFLM.ConnectedCover
