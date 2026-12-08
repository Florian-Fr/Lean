module

public import TopologicalFLM.SuperlevelCW
public import TopologicalFLM.ExplicitQuotient
public import TopologicalFLM.SimplicialModel

@[expose] public section
noncomputable section
namespace TopologicalFLM.ConnectedCover

open Set Topology Finset EquivariantMorse ContinuousMap Examples
def CellDold := ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (E : Type) [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E],
    ∀ d, ConnectedBelow E d → ∀ m (Y : Type) [TopologicalSpace Y] [MulAction G Y], FreeCells G Y m →
    ∀ f : C(E,Y), Equivariant G f → d ≤ m

theorem CellDold.toDold (h : CellDold) : DoldInput := by
  intro G _ _ _ E B _ _ _ p hp d hd m Z W _ _ q hq f hf
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  let T : FreeModel G m := ⟨Z,W,q,hq⟩
  exact h G E d hd m W T.cells f hf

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
