module

public import TopComb.PLMfd.Polyhedron
public import TopComb.PLMfd.Manifold
public import TopComb.Unknot.AmbientStar
public import TopComb.Homotopy.Cube
public import TopComb.PL.StrongGP

@[expose] public section

/-!
# The push-off of a sphere inside a slice (the surgery-step bridge; interface)

`SurgStepStmt` is in *killing form*: the sphere `u` lies in the obstacle
`Ξ ⊆ Mᵢ`, and it may pass through `Z ⊆ Mⱼ`, while the local model (`LMLFConclusion`) surgers a
sphere **off** the obstacle and removes it from the new slice. The bridge therefore first pushes
`u` off, inside the PL manifold `Mᵢ`, along an annulus that meets `Ξ` only in `u` and the other
slices only in `u` (hence in `Z`).

* `TopComb.MW.LinearFrame.PushOffStmt k`: the push-off, as an **interface** (`Prop`). It is general
  position inside a PL submanifold, not linear-frame work. It is proved for every `k` in
  `TopComb.MW.GenPos.PushOffAll` (`pushOffStmt`).

The dimension hypotheses are the counts the push-off needs:
* the annulus has dimension `k + 1`;
* it misses the rest of `Ξ` (dimension `≤ w + 1`) since `(k + 1) + (w + 1) < m`;
* it misses the other slices `O ∩ M` (dimension `≤ m − k − 3`, from `GenPos` and
  `nⱼ + k + 3 ≤ s + c`) since `(k + 1) + (m − k − 3) < m`;
* near `u` a normal direction avoiding the link of `u` in `Ξ` exists since `w − k < m − k − 1`.
-/

namespace TopComb.MW.LinearFrame

open Set Metric

/-- **Push-off of a sphere in a PL manifold, off an obstacle** (interface; proved as `pushOffStmt`).
Let `M ⊆ ℝ^s` be a PL `m`-manifold, `Ξ ⊆ M` a compact polyhedron of dimension `≤ w + 1` in the open
unit ball, all of whose points are interior points of `M`, and `O` a set (the other slices) with
`O ∩ M` of dimension `≤ m − k − 3`. Let `u : ∂I^{k+1} → Ξ` be a PL embedding, `k ≤ w`,
`k + w + 3 ≤ m`. Then there is a PL embedded annulus `A : ∂I^{k+1} × [0, 1] → M ∩ ball 0 1` with
`A(·, 0) = u`, meeting `Ξ ∪ O` only in `u(∂I^{k+1})`. (So `u′ := A(·, 1)` misses `Ξ ∪ O`.) -/
def PushOffStmt (k : ℕ) : Prop :=
  ∀ (s m w : ℕ) (M Ξ O : Set (Fin s → ℝ)), IsPLManifold m M → k ≤ w → k + w + 3 ≤ m →
    IsCompactPolyhedron Ξ → TopComb.DimLE Ξ ((w : ℤ) + 1) → Ξ ⊆ M →
    Ξ ⊆ ball 0 1 → (∀ x ∈ Ξ, IsPLInteriorPoint m M x) →
    TopComb.DimLE (O ∩ M) ((m : ℤ) - k - 3) →
  ∀ u : (Fin (k + 1) → ℝ) → Fin s → ℝ, TauCeti.IsPiecewiseAffineOn u (CubeBd (k + 1)) →
    InjOn u (CubeBd (k + 1)) → MapsTo u (CubeBd (k + 1)) Ξ →
    ∃ A : (Fin (k + 1) → ℝ) × ℝ → Fin s → ℝ,
      TauCeti.IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Icc 0 1) ∧
      InjOn A (CubeBd (k + 1) ×ˢ Icc 0 1) ∧
      (∀ x ∈ CubeBd (k + 1), A (x, 0) = u x) ∧
      MapsTo A (CubeBd (k + 1) ×ˢ Icc 0 1) (M ∩ ball 0 1) ∧
      A '' (CubeBd (k + 1) ×ˢ Icc 0 1) ∩ (Ξ ∪ O) ⊆ u '' CubeBd (k + 1)

end TopComb.MW.LinearFrame
