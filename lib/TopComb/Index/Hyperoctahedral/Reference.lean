module

public import TopComb.Index.Hyperoctahedral.Cell

@[expose] public section

/-!
# The set `θ_{k,ℓ}` of Lemma 3.13 and the hypotheses on a reference map

For `k + 1` hyperplanes and `ℓ < d` (`ℓ : Fin d`), with coordinates from `0` (arXiv:1509.02959,
Lemma 3.13):

* `sliceK ℓ`: the configurations `x ∈ (S^d)^{k+1}` whose first `ℓ` coordinates of `x₀` vanish;
* `thetaK ℓ`: the `(k + 1)`-tuples of unit normals in the slice with `x₀,ℓ > 0` and
  `x_{r},₀ < x_{r+1},₀` for all `r`, the set that Lemma 3.13 describes; it is not the image of
  the cell `θ` of Example 3.12 (in the join) under `zᵢ ↦ zᵢ/|zᵢ|`;
* `IsReferenceK ℓ φ`: `φ` is a strictly shielded `W_{k+1}`-map without zeros on the boundary of
  the closed cell in the slice (one of the defining inequalities an equality), whose zeros in
  `θ_{k,ℓ}` are finitely many, odd in number, and each has a neighbourhood on whose trace on the
  slice `φ` is injective (for instance a regular zero, by the inverse function theorem).
-/

noncomputable section

open Set Topology TopComb.MassPartition

namespace TopComb.Hyperoctahedral

variable {d j k : ℕ}

/-- The slice of `(S^d)^{k+1}` where the first `ℓ` coordinates of `x₀` vanish. -/
def sliceK (ℓ : Fin d) : Set (Fin (k + 1) → Examples.Sphere d) :=
  {x | ∀ i, i < ℓ.castSucc → (x 0 : EuclideanSpace ℝ (Fin (d + 1))) i = 0}

/-- The set `θ_{k,ℓ}` of arXiv:1509.02959, Lemma 3.13, with coordinates from `0`: the tuples of
unit normals in the slice with `x₀,ℓ > 0` whose first coordinates increase. -/
def thetaK (ℓ : Fin d) : Set (Fin (k + 1) → Examples.Sphere d) :=
  {x | x ∈ sliceK ℓ ∧ 0 < (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc ∧
    ∀ r : Fin k, (x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 <
      (x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0}

/-- **Reference hypotheses on the cell `θ_{k,ℓ}`.** A strictly shielded `W_{k+1}`-map with no
zeros on the boundary of the closed cell in the slice, whose zeros in `θ_{k,ℓ}` are finitely
many, odd in number, and locally injective on the slice. -/
structure IsReferenceK (ℓ : Fin d) (φ : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)) :
    Prop where
  isWkMap : IsWkMapOn univ φ
  isStrictShielded : IsStrictShieldedK φ
  wall : ∀ x ∈ sliceK ℓ, 0 ≤ (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc →
    (∀ r : Fin k, (x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 ≤
      (x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0) →
    ((x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc = 0 ∨
      ∃ r : Fin k, (x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 =
        (x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0) →
    φ x ≠ 0
  finite : {x | x ∈ thetaK ℓ ∧ φ x = 0}.Finite
  odd_ncard : Odd {x | x ∈ thetaK ℓ ∧ φ x = 0}.ncard
  locInj : ∀ x ∈ thetaK ℓ, φ x = 0 → ∃ U ∈ 𝓝 x, InjOn φ (U ∩ sliceK ℓ)

end TopComb.Hyperoctahedral
