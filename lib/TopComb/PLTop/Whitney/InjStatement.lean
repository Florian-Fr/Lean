module

public import TopComb.PLTop.Whitney.Statement

@[expose] public section

/-!
# The injective Whitney move (statement)

`WhitneyConeInj d` is the Whitney move of `WhitneyCone d` (`PLTop/Whitney/Statement.lean`) with
the conclusion of the classical Whitney trick: the new sheet `F'` is injective on
`b_F = {u ∈ I^p | h (F u) ≤ 0}`. It is the form the strong Whitney embedding theorem needs (a
`p`-manifold in `ℝ^{2p}`, `p ≥ 3`: `d = 2p`, `q = p`).

Compared with `WhitneyCone d`:
* `p + 3 ≤ d` (instead of `p + 2 ≤ d`): a disk spanning the Whitney circle then misses the rest of
  the `F`-sheet, and the `(p-1)`-frames along the circle extend over the disk (the Stiefel manifold
  of `(p-1)`-frames in `ℝ^{d-2}` is simply connected for `d ≥ p + 3`);
* `F'` is continuous on `b_F` and injective there; it is not claimed to be piecewise affine.

The box map of `whitneyCone` (`PLTop/Whitney/BoxMap.lean`) is not injective: on the band
`1/4 ≤ ‖y‖ ≤ 1/2` and for `0 ≤ t ≤ μ` its value does not depend on `t`. The injective move sweeps
the box of `F` around `[u_X, u_Y]` across a thickened disk instead (`PLTop/Whitney/Sweep.lean`).
-/

noncomputable section

open Set Filter Topology Module

namespace TopComb

/-- **The injective Whitney move** (statement).

Let `p + q = d`, `p + 3 ≤ d`, `q + 3 ≤ d`. Let `h` be PL on `ℝ^d`, `F` PL and injective on `I^p`,
`G` PL on `I^q` and injective on `b_G = {v ∈ I^q | h (G v) ≤ 0}`, with
`F u_X = G v_X = X ≠ Y = F u_Y = G v_Y` for interior points of the cubes. Assume that over
`{h ≤ 0}` the sheets meet only in `X` and `Y`, that they are affine near `u_X, u_Y, v_X, v_Y`,
transverse, with opposite 2-intersection signs at `X` and `Y`, and that the cone from some point
`c` over the Whitney circle `F([u_X, u_Y]) ∪ G([v_X, v_Y])` lies in `{h < 0}`. Then some map `F'`,
continuous and injective on `b_F = {u ∈ I^p | h (F u) ≤ 0}`, agrees with `F` where `h ∘ F = 0`,
maps `b_F` into `{h ≤ 0}`, and misses `G(b_G)`. -/
def WhitneyConeInj (d : ℕ) : Prop :=
  ∀ (p q : ℕ), p + 3 ≤ d → p + q = d → q + 3 ≤ d →
  ∀ (h : (Fin d → ℝ) → ℝ), TauCeti.IsPiecewiseAffineOn h univ →
  ∀ (F : (Fin p → ℝ) → Fin d → ℝ) (G : (Fin q → ℝ) → Fin d → ℝ),
    TauCeti.IsPiecewiseAffineOn F (unitCube p) → InjOn F (unitCube p) →
    TauCeti.IsPiecewiseAffineOn G (unitCube q) →
    InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0} →
  ∀ (X Y : Fin d → ℝ), X ≠ Y →
  ∀ (uX uY : Fin p → ℝ) (vX vY : Fin q → ℝ),
    uX ∈ interior (unitCube p) → uY ∈ interior (unitCube p) →
    vX ∈ interior (unitCube q) → vY ∈ interior (unitCube q) →
    F uX = X → F uY = Y → G vX = X → G vY = Y →
  -- over `{h ≤ 0}`, the sheets meet only in `X` and `Y`
  (∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F u = G v →
    F u = X ∨ F u = Y) →
  -- transverse affine sheets at `X` and `Y`, with opposite 2-intersection signs
  ∀ (AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ) (AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ),
    (∀ᶠ u in 𝓝 uX, F u = AFX u) → (∀ᶠ u in 𝓝 uY, F u = AFY u) →
    (∀ᶠ v in 𝓝 vX, G v = AGX v) → (∀ᶠ v in 𝓝 vY, G v = AGY v) →
    LinearMap.range AFX.linear ⊔ LinearMap.range AGX.linear = ⊤ →
    LinearMap.range AFY.linear ⊔ LinearMap.range AGY.linear = ⊤ →
    sign₂ AFX.linear AGX.linear = -sign₂ AFY.linear AGY.linear →
  -- a disk spanning the Whitney circle, inside `{h < 0}`
  ∀ c : Fin d → ℝ,
    coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ {z | h z < 0} →
  ∃ F' : (Fin p → ℝ) → Fin d → ℝ,
    ContinuousOn F' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∧
    InjOn F' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∧
    (∀ u ∈ unitCube p, h (F u) = 0 → F' u = F u) ∧
    (∀ u ∈ unitCube p, h (F u) ≤ 0 → h (F' u) ≤ 0) ∧
    (∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F' u ≠ G v)

end TopComb
