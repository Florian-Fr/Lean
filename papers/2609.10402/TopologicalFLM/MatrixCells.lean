module

public import TopologicalFLM.SuperlevelCW
public import TopologicalFLM.SimplicialModel

@[expose] public section
noncomputable section
namespace TopologicalFLM.GroupMatrix
open TopComb
open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Permutations Filter
open scoped Classical Permutations Manifold ContDiff
variable {Γ I J : Type} [Group Γ] [Fintype I] [Fintype J] [MulAction Γ I] [MulAction Γ J]

variable [Fintype Γ] [Nontrivial I] [Nontrivial J] (A : Data I J)
variable {ρ η c e : ℝ}

variable {X : Type} [TopologicalSpace X] [MulAction Γ X]
def MapsToCells (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] (d : ℕ) :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction Γ T), FreeCells Γ T d ∧ ∃ j : C(X,T),Equivariant Γ j

theorem matrix_cells_of_inputs (density : DensityInput) (hρ : 0 < ρ)
    (hi : A.Invariant Γ) (hs : A.Separates Γ) (p : C(X,J → ℝ)) (hp : Equivariant Γ p)
    (hmem : ∀ x,p x ∈ A.region ρ) :
    MapsToCells Γ X (targetDim (Fintype.card I) (Fintype.card J) ρ) := by
  obtain ⟨W,j,hj⟩ := matrix_model A density covers_lift hρ hi hs p hp hmem
  exact ⟨W.total,W.top,W.act,W.cells,j,hj⟩

variable (K : AbstractSimplicialComplex J) [MulAction Γ K.Realization]
theorem simplicial_cells_of_inputs (density : DensityInput) (B : Carrier K Γ I) :
    MapsToCells Γ K.Realization ⌊4*Real.log (Fintype.card J)*Real.log (Fintype.card I)⌋₊ := by
  obtain ⟨W,j,hj⟩ := simplicial_model K density covers_lift B
  exact ⟨W.total,W.top,W.act,W.cells,j,hj⟩
end TopologicalFLM.GroupMatrix
