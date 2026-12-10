module

public import AdmissiblePrescribable.PLTop.PLVocab
public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# C2♭: the Whitney move at its use site

`WhitneyCone d` is the form of C2, the Whitney trick [paper, Lemma 6.2 (ii)] =
[AMSW21, Lem. 2.1(b)], that the last step of Thm 6.1 (`PLTop/DisjWhitney.lean`) uses. It is
proved: `whitneyCone` (`PLTop/Whitney/Proof.lean`).

The literal C2 takes proper injective PL maps `F`, `G` of PL balls `b_F`, `b_G` into a PL
`d`-ball `U` that meet in exactly two points `X`, `Y` of opposite signs. Compared with it:
* the sheets are PL maps on cubes (`F` on `I^p`, injective; `G` on `I^q`, injective on `b_G`), and
  the balls are the sublevel sets `b_F = {u ∈ I^p | h (F u) ≤ 0}` and
  `b_G = {v ∈ I^q | h (G v) ≤ 0}` of one PL function `h` on `ℝ^d`. No ball, interior or
  properness hypothesis is needed;
* the Whitney circle is given: `F` on the segment `[u_X, u_Y]` and `G` on the segment `[v_X, v_Y]`;
* a disk spanning it lies in `{h < 0}`: the cone over the circle from some point `c`. The cone
  need not be embedded or generic; the proof re-chooses the apex near `c`.

Injectivity of `G` on `b_G` is needed: without it, `G` could fold `I^q` onto a PL sphere `Σ`
(orientation-preserving on one half, reversing on the other), and an `F` linking `Σ` twice meets
it in two points of opposite sign relative to `G`'s local parts while `F · Σ = ±2`.

The conclusion is that of [AMSW21, Lem. 2.1(b)], in the sublevel form `DisjWhitney.Whit` uses: a
PL map `F'` on `b_F`, equal to `F` where `h ∘ F = 0`, with `h ∘ F' ≤ 0` on `b_F`, missing
`G(b_G)`. The proof is a Whitney move for maps: `F` is replaced on a thin box around
`[u_X, u_Y]` by a map that runs across the cone over the Whitney circle and is pushed off
`G(b_G)` along a frame (`PLTop/Whitney/BoxMap.lean`). It needs no unknotting, no isotopy
extension and no regular neighbourhood.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-- **C2♭: the Whitney move at its use site** ([AMSW21, Lem. 2.1(b)]). Proved: `whitneyCone`.

Let `p + q = d`, `p ≤ d - 2`, `q ≤ d - 3`. Let `h` be PL on `ℝ^d`, `F` PL and injective on `I^p`,
`G` PL on `I^q` and injective on `b_G = {v ∈ I^q | h (G v) ≤ 0}`, with
`F u_X = G v_X = X ≠ Y = F u_Y = G v_Y` for interior points of the cubes.
Assume that over `{h ≤ 0}` the sheets meet only in `X` and `Y`, and that they are affine near
`u_X, u_Y, v_X, v_Y`, transverse, with opposite 2-intersection signs at `X` and `Y`. Assume the
cone from some point `c` over the Whitney circle `F([u_X, u_Y]) ∪ G([v_X, v_Y])` lies in
`{h < 0}`. Then some PL map `F'` on `b_F = {u ∈ I^p | h (F u) ≤ 0}` agrees with `F` where
`h ∘ F = 0`, maps `b_F` into `{h ≤ 0}`, and misses `G(b_G)`. -/
def WhitneyCone (d : ℕ) : Prop :=
  ∀ (p q : ℕ), p + 2 ≤ d → p + q = d → q + 3 ≤ d →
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
    TauCeti.IsPiecewiseAffineOn F' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∧
    (∀ u ∈ unitCube p, h (F u) = 0 → F' u = F u) ∧
    (∀ u ∈ unitCube p, h (F u) ≤ 0 → h (F' u) ≤ 0) ∧
    (∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F' u ≠ G v)

end AdmissiblePrescribable
