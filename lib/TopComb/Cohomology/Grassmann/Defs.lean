module

public import TopComb.Cohomology.Grassmann.Projective
public import TauCeti.Topology.Grassmannian.DirectSum
public import TopComb.Cohomology.Powers

@[expose] public section

/-!
# Grassmannians

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/Grassmannians.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

abbrev Gr := finiteGrassmannian
abbrev CGr := Gr ℂ
abbrev RGr := Gr ℝ
abbrev Flags (n : ℕ) := {s : (i : Fin n) → CGr i.val n // ∀ i j,i ≤ j → (s i).val ≤ (s j).val}

/-- The standard hyperplane class of a smooth projective variety has
nonzero top power (Plücker and flag embeddings; reference [17] of [2609.10402]). -/
def ComplexGrInput := ∀ k n,k ≤ n → HasPower (CGr k n) ℚ 2 (k*(n-k))

def Scaled (C : ℝ) (d N : ℕ) := (d:ℝ) ≤ C*Real.log (N:ℝ)^2 ∧ Real.exp (Real.sqrt ((d:ℝ)/C)) ≤ N

end TopComb.Geometry
