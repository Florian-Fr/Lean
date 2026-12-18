module

public import TopComb.PLTop.PLVocab
public import TopComb.PLTop.GenericCone

@[expose] public section

/-!
# The Whitney move for two PL cells, with the moved part inside a neighbourhood of the cone

`WhitneyMoveCellsIn d` is item 2 of track S3 of 2107.09816, Theorem 1.7(b), in the form the global
step (`PLTop/Whitney/GlobalMove.lean`) uses. Two PL cells `F : I^p → ℝ^d`, `G : I^q → ℝ^d`,
injective, meet exactly in two interior points `X ≠ Y`, transversally, with opposite signs, and
are affine near them; the cone from `c` over the Whitney circle `F[u_X, u_Y] ∪ G[v_X, v_Y]` lies
in an open set `N`. Then `F` can be replaced by a map `F'`, continuous and injective on `I^p` and
disjoint from `G(I^q)`, equal to `F` off a compact `K ⊆ I^p`, with `F(K) ⊆ N` and `F'(K) ⊆ N`.

It is the statement `WhitneyMoveCells d` of the lib (proved from `WhitneyConeInj d`), with the
additional conclusion that the moved part stays in `N` (`F'(K) ⊆ N`), which the global step needs
to keep the moved sheet away from the rest of the image. In the proof from `WhitneyConeInj d`,
`K = {u ∈ I^p | h (F u) ≤ 0}` for a PL function `h` with the cone in `{h < 0}` and
`{h ≤ 0} ⊆ N`, and `F'` maps `K` into `{h ≤ 0}`.
-/

noncomputable section

open Set Filter Topology Module

namespace TopComb

/-- **The Whitney move for two PL cells, inside a neighbourhood of the cone** (interface).

Let `p + q = d`, `p + 3 ≤ d`, `q + 3 ≤ d`, `F` PL and injective on `I^p`, `G` PL and injective on
`I^q`, meeting exactly in `X = F u_X = G v_X` and `Y = F u_Y = G v_Y`, `X ≠ Y`, at interior points,
affine near these points, transverse, with opposite 2-intersection signs. For every open `N`
containing the cone from `c` over the Whitney circle there are a compact `K ⊆ I^p` with
`F(K) ⊆ N` and a map `F'`, continuous and injective on `I^p`, equal to `F` off `K`, with
`F'(K) ⊆ N`, disjoint from `G(I^q)`. -/
def WhitneyMoveCellsIn (d : ℕ) : Prop :=
  ∀ (p q : ℕ), p + q = d → p + 3 ≤ d → q + 3 ≤ d →
  ∀ (F : (Fin p → ℝ) → Fin d → ℝ) (G : (Fin q → ℝ) → Fin d → ℝ),
    TauCeti.IsPiecewiseAffineOn F (unitCube p) → InjOn F (unitCube p) →
    TauCeti.IsPiecewiseAffineOn G (unitCube q) → InjOn G (unitCube q) →
  ∀ (uX uY : Fin p → ℝ) (vX vY : Fin q → ℝ),
    uX ∈ interior (unitCube p) → uY ∈ interior (unitCube p) →
    vX ∈ interior (unitCube q) → vY ∈ interior (unitCube q) →
    F uX = G vX → F uY = G vY → F uX ≠ F uY →
  -- the cells meet only in `X` and `Y`
  (∀ u ∈ unitCube p, ∀ v ∈ unitCube q, F u = G v → (u = uX ∧ v = vX) ∨ (u = uY ∧ v = vY)) →
  -- transverse affine sheets at `X` and `Y`, with opposite 2-intersection signs
  ∀ (AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ) (AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ),
    (∀ᶠ u in 𝓝 uX, F u = AFX u) → (∀ᶠ u in 𝓝 uY, F u = AFY u) →
    (∀ᶠ v in 𝓝 vX, G v = AGX v) → (∀ᶠ v in 𝓝 vY, G v = AGY v) →
    LinearMap.range AFX.linear ⊔ LinearMap.range AGX.linear = ⊤ →
    LinearMap.range AFY.linear ⊔ LinearMap.range AGY.linear = ⊤ →
    sign₂ AFX.linear AGX.linear = -sign₂ AFY.linear AGY.linear →
  -- an open neighbourhood of the cone over the Whitney circle
  ∀ (c : Fin d → ℝ) (N : Set (Fin d → ℝ)), IsOpen N →
    coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ N →
  ∃ (K : Set (Fin p → ℝ)) (F' : (Fin p → ℝ) → Fin d → ℝ),
    IsCompact K ∧ K ⊆ unitCube p ∧ (∀ u ∈ K, F u ∈ N ∧ F' u ∈ N) ∧
    ContinuousOn F' (unitCube p) ∧ InjOn F' (unitCube p) ∧
    (∀ u ∈ unitCube p, u ∉ K → F' u = F u) ∧
    (∀ u ∈ unitCube p, ∀ v ∈ unitCube q, F' u ≠ G v)

end TopComb
