module

public import TopComb.MetricThickening.RealizationComplex

@[expose] public section

/-!
# Weak realizations and metric thickenings: Propositions 6.1 and 6.2 of arXiv:1706.04876

For a simplicial complex `K` on a metric space `X`, the barycentric map from the weak realization
`|K|` to the metric thickening `K^m` (`TopComb.ComplexThickening.ofRealization`) is a bijection
(the beginning of Section 6), continuous (`proposition_6_1`), and a homeomorphism when `X` is
finite (`proposition_6_2`).
-/

noncomputable section

open TopComb AbstractSimplicialComplex

namespace MetricReconstruction

variable {X : Type*} [MetricSpace X]

omit [MetricSpace X] in
/-- The beginning of Section 6 of arXiv:1706.04876: the map `|K| → K^m`,
`Σ λᵢ xᵢ ↦ Σ λᵢ δ_{xᵢ}`, is a bijection. -/
theorem realization_bijective (K : AbstractSimplicialComplex X) :
    Function.Bijective (ComplexThickening.ofRealization K) :=
  ComplexThickening.ofRealization_bijective K

/-- **Proposition 6.1** of arXiv:1706.04876: the map `|K| → K^m` is continuous. -/
theorem proposition_6_1 (K : AbstractSimplicialComplex X) :
    Continuous (ComplexThickening.ofRealization K) :=
  ComplexThickening.continuous_ofRealization K

/-- **Proposition 6.2** of arXiv:1706.04876: for a finite metric space `X`, the map `|K| → K^m` is a
homeomorphism. -/
theorem proposition_6_2 [Finite X] (K : AbstractSimplicialComplex X) :
    IsHomeomorph (ComplexThickening.ofRealization K) :=
  ComplexThickening.isHomeomorph_ofRealization K

end MetricReconstruction
