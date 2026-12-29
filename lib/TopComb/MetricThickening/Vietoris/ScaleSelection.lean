module

public import TopComb.MetricThickening.Vietoris.Scales

@[expose] public section

/-!
# Locally finite families of good scales

Let `F` be a map from a topological space `T` to the finitely supported probability measures on a
metric space `X`, and let `θ` be a real function on `T`. A `TopComb.ScaleSelection` is a locally
finite family of continuous functions `φ_i : T → [0, 1]` with maximum one at every point, together
with a scale `n_i` and a finite set `A_i` of functions of the `n_i`th partition of unity for every
index. Where `φ_i` is positive, `2^(-n_i) < θ` holds and `F` moves by at most `4 * 2^(-n_i)`, and
the pairs `(n_i, A_i)` with `φ_i(t) > 0` have small weighted losses at `F t`, also jointly.

Source: new; see `new-results/metric-thickenings`.
-/

noncomputable section

open Function

universe u

namespace TopComb

open FiniteProbability

variable {X : Type u} [MetricSpace X] {T : Type*} [TopologicalSpace T]

/-- A locally finite family of continuous functions `T → [0, 1]` with maximum one at every point,
indexed by pairs `(n, A)` that are admissible for `K`, with control of the map `F` where the
functions are positive. -/
structure ScaleSelection (P : ScalePartition X) (K : AbstractSimplicialComplex X) (x₀ : X)
    (F : T → FiniteProbability X) (θ : T → ℝ) where
  /-- The index set of the family. -/
  Index : Type u
  /-- The scale of an index. -/
  scale : Index → ℕ
  /-- The finite set of functions of the partition at the scale of an index. -/
  set : ∀ i, Finset (P.Index (scale i))
  isAdmissible : ∀ i, P.IsAdmissible K (scale i) (set i)
  /-- The functions of the family. -/
  weight : Index → T → ℝ
  continuous_weight : ∀ i, Continuous (weight i)
  weight_nonneg : ∀ i t, 0 ≤ weight i t
  weight_le_one : ∀ i t, weight i t ≤ 1
  locallyFinite_weight : LocallyFinite fun i => support (weight i)
  exists_weight_eq_one : ∀ t, ∃ i, weight i t = 1
  loss_lt : ∀ (t : T) (s : Finset Index) (hs : s.Nonempty), (∀ i ∈ s, 0 < weight i t) →
    linearExt (fun x => (1 - s.inf' hs fun i => P.bump (scale i) (set i) x) * radialWeight x₀ x)
      (F t) < (1 / 2) ^ s.inf' hs scale
  scale_lt : ∀ i t, 0 < weight i t → (1 / 2) ^ scale i < θ t
  dist_le : ∀ i t t', 0 < weight i t → 0 < weight i t' → dist (F t) (F t') ≤ 4 * (1 / 2) ^ scale i

namespace ScaleSelection

variable {P : ScalePartition X} {K : AbstractSimplicialComplex X} {x₀ : X}
  {F : T → FiniteProbability X} {θ : T → ℝ} (S : ScaleSelection P K x₀ F θ)

/-- The function `h_i = ∑ a ∈ A_i, λ_a` of an index. -/
def bump (i : S.Index) (x : X) : ℝ := P.bump (S.scale i) (S.set i) x

theorem continuous_bump (i : S.Index) : Continuous (S.bump i) := P.continuous_bump _ _

theorem bump_nonneg (i : S.Index) (x : X) : 0 ≤ S.bump i x := P.bump_nonneg _ _ x

theorem bump_le_one (i : S.Index) (x : X) : S.bump i x ≤ 1 := P.bump_le_one _ _ x

end ScaleSelection

end TopComb
