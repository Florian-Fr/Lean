module

public import AdmissiblePrescribable.PLTop.PLVocab
public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# C1♭: surgery of intersection at its use site

`SurgeryCone d` is the form of [paper, Lemma 6.2 (i)] = [AMSW21, Lem. 2.1(a)] (surgery of
intersection) that the middle steps of Thm 6.1 (`PLTop/DisjSurgery.lean`, `exists_surg`) use. It
is proved: `surgeryCone` (`PLTop/Surgery/SAsm.lean`).

The printed lemma moves one sheet so that the two intersection points `X`, `Y` lie in the interior
of one embedded `k`-disk in its intersection with the other sheet, `k = p + q - d`. This form
differs as follows:
* the sheets are PL maps on cubes (`F` injective on `I^p`, `G` injective on `b_G`), and the balls
  are the sublevel sets `b_F = {u ∈ I^p | h (F u) ≤ 0}`, `b_G = {v ∈ I^q | h (G v) ≤ 0}` of one PL
  `h`. No ball or properness hypothesis is needed;
* both sheets are affine on the `ρ`-balls around `X` and `Y`, and over `{h ≤ 0}` they meet only
  within `ρ` of `X` or `Y`;
* the Whitney circle `F[u_X, u_Y] ∪ G[v_X, v_Y]` is given, leaves `X` and `Y` off the other
  sheet, and spans a cone in `{h < 0}`;
* the conclusion has more clauses (listed at `SurgeryCone`): the disk is affine near `X` and `Y`,
  with equal intersection orientations there (clause 4); it is open in the new intersection away
  from the self-intersections of the new sheet (clause 5); the new sheet still meets a given
  polyhedron `Q` only in `{X, Y}` (clause 6);
* **clause 3♭**: the new sheet is in general position relative to a given background, but only on
  a polyhedron `P`; the rest of `b_F` lies in a compact `K_O ⊆ int I^p ∩ {h ∘ F < 0}` whose image
  misses `G(b_G)`. The use site completes this to relative general position with C5
  (`gpApproxRelInput`), in `StepPre.exists_adapt` (`PLTop/DisjSurgery.lean`).

Injectivity of `G` on `b_G` is needed: a fold of `G` puts a second sheet of `G` through the
Whitney circle, and clause 5 fails.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-- **C1♭: surgery of intersection at its use site** ([paper, Lemma 6.2 (i)] =
[AMSW21, Lem. 2.1(a)], strengthened, with the general position clause localised).

Let `p, q ≤ d - 2`, `p + q = k + d`, `2 ≤ k`, `h` PL on `ℝ^d`, `F` PL and injective on `I^p`,
`G` PL on `I^q` and injective on `b_G = {v ∈ I^q | h (G v) ≤ 0}`; `b_F = {u ∈ I^p | h (F u) ≤ 0}`.
`F u_X = G v_X = X`, `F u_Y = G v_Y = Y` at interior points of the cubes. On the `ρ`-balls
around `X` and `Y` (`2ρ < |X - Y|`) both sheets are affine (`AFX`, …), with injective linear parts
whose ranges span `ℝ^d`. Over `{h ≤ 0}` the sheets meet only within `ρ` of `X` or `Y`. The
segments `[u_X, u_Y]`, `[v_X, v_Y]` leave `X` and `Y` off the other sheet, and the cone from some
`c` over the Whitney circle `F[u_X, u_Y] ∪ G[v_X, v_Y]` lies in `{h < 0}`, and the half-open rays
`x + r (c − x)`, `0 < r ≤ 1`, from the circle to `c` miss `G(b_G)` (needed for `q = d - 2`, where a
generic cone meets `G` in points; AMSW: the disk meets the fixed sheet in a finite set, empty when
`q ≤ d - 3`). The apex lies on no affine piece of `G` (B), and along `[v_X, v_Y]` the map `G` is
two-piece with its walls crossed transversally (N2) (both needed for `q = d - 2`: without them
the cone over the pushed curve can meet `G(b_G)` even when the rays miss it). A background `Z`
on cells `C i` is in general position on `W`, and `F` is in general position relative to it on
`b_F`. A compact polyhedron `Q` of dimension `≤ d - 3` meets `G(b_G)` in dimension `≤ q - 2` and
`F(b_F)` only in `{X, Y}`, lies in `G(b_G)` (needed for clause 6; the use site gets it by
shrinking `ρ₁`, `exists_cover`), lies near `X` (near `Y`) in a linear `V_X ≤ range AGX`, meeting
`range AFX` only in `0`, missing the segment direction (weak (a⁺)), and misses `G(v_X, v_Y)`
(both needed for clause 6 when `q = d - 2`: the crossing points of the new sheet near the ends
approach `X + ℝ_{≥0} g_X`), and within `ρ` of `X` (of `Y`) it lies in the affine sheet
`X + range AGX` (`Y + range AGY`) (hypothesis (a), needed for clause 6 near `X` and `Y`, where the
new sheet leaves `F` along the `M`-directions).

Then there are a PL map `F'` on `b_F` and a PL map `δ : I^k → ℝ^d` such that
* (1) `F' = F` where `h ∘ F = 0` and near `u_X` and `u_Y`, and on `b_F` we have `h ∘ F' ≤ 0`,
  with `h ∘ F' < 0` exactly where `h ∘ F < 0`;
* (2) `δ` is injective on `I^k` and `δ(I^k) ⊆ F'(b_F) ∩ G(b_G)`; P1: `δ(I^k) ⊆ {h < 0}`;
* (3♭) `F'` is in general position relative to the background on a polyhedron `P ⊆ b_F`, and
  `b_F ⊆ P ∪ K_O` for a compact `K_O ⊆ int I^p ∩ {h ∘ F < 0}` whose image misses `G(b_G)`;
* (4) `δ w_X = X` and `δ w_Y = Y` for interior points `w_X`, `w_Y` of `I^k`; P2: near `w_X` the map
  `δ` is affine, with linear part `AFX.linear ∘ α_X = AGX.linear ∘ β_X` for linear `α_X`, `β_X`
  (likewise at `w_Y`); and the intersection orientations `intOr` at the two ends agree;
* (5) near each point of `δ(int I^k)` that is not the image of a self-intersection point of `F'`,
  every point of `F'(b_F) ∩ G(b_G)` lies in `δ(I^k)`;
* (6) `F'(b_F) ∩ Q ⊆ {X, Y}`. -/
def SurgeryCone (d : ℕ) : Prop :=
  ∀ (p q k : ℕ), p + 2 ≤ d → q + 2 ≤ d → p + q = k + d → 2 ≤ k →
  ∀ (h : (Fin d → ℝ) → ℝ), TauCeti.IsPiecewiseAffineOn h univ →
  ∀ (F : (Fin p → ℝ) → Fin d → ℝ) (G : (Fin q → ℝ) → Fin d → ℝ),
    TauCeti.IsPiecewiseAffineOn F (unitCube p) → InjOn F (unitCube p) →
    TauCeti.IsPiecewiseAffineOn G (unitCube q) →
    InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0} →
  ∀ (X Y : Fin d → ℝ) (uX uY : Fin p → ℝ) (vX vY : Fin q → ℝ),
    uX ∈ interior (unitCube p) → uY ∈ interior (unitCube p) →
    vX ∈ interior (unitCube q) → vY ∈ interior (unitCube q) →
    F uX = X → F uY = Y → G vX = X → G vY = Y →
  -- affine, transverse sheets on the `ρ`-balls around `X` and `Y`
  ∀ (ρ : ℝ) (AFX AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ) (AGX AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ),
    0 < ρ → 2 * ρ < dist X Y →
    Function.Injective AFX.linear → Function.Injective AFY.linear →
    Function.Injective AGX.linear → Function.Injective AGY.linear →
    (∀ u ∈ unitCube p, dist (F u) X < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFX u') →
    (∀ u ∈ unitCube p, dist (F u) Y < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFY u') →
    (∀ v ∈ unitCube q, dist (G v) X < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGX v') →
    (∀ v ∈ unitCube q, dist (G v) Y < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGY v') →
    LinearMap.range AFX.linear ⊔ LinearMap.range AGX.linear = ⊤ →
    LinearMap.range AFY.linear ⊔ LinearMap.range AGY.linear = ⊤ →
  -- over `{h ≤ 0}` the sheets meet only near `X` and `Y`
  (∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F u = G v →
    dist (F u) X < ρ ∨ dist (F u) Y < ρ) →
  -- the Whitney circle leaves `X`, `Y` off the other sheet and spans a cone in `{h < 0}`
  AFX.linear (uY - uX) ∉ LinearMap.range AGX.linear →
  AFY.linear (uY - uX) ∉ LinearMap.range AGY.linear →
  AGX.linear (vY - vX) ∉ LinearMap.range AFX.linear →
  AGY.linear (vY - vX) ∉ LinearMap.range AFY.linear →
  ∀ c : Fin d → ℝ,
    coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ {z | h z < 0} →
    (∀ x ∈ F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY, ∀ r ∈ Ioc (0 : ℝ) 1,
      x + r • (c - x) ∉ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}) →
  -- (B): the apex lies on no affine piece of `G`
  (∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
    U ⊆ unitCube q → EqOn G A U → c ∉ Set.range A) →
  -- (N2): along `[v_X, v_Y]`, `G` is two-piece with walls crossed transversally
  (∀ v ∈ segment ℝ vX vY, ∃ U ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
    (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ), φ.linear (vY - vX) ≠ 0 ∧ φ v = 0 ∧
      (∀ w ∈ U, 0 ≤ φ w → G w = A₁ w) ∧ (∀ w ∈ U, φ w ≤ 0 → G w = A₂ w)) →
  -- the background, in general position, with `F` in general position relative to it
  ∀ (M : ℕ) (ι : Type) [Finite ι] (C : ι → Set (Fin M → ℝ)) (n : ι → ℕ)
    (Z : (Fin M → ℝ) → Fin d → ℝ) (W : Set (Fin M → ℝ)),
    (∀ i, IsPolytopeLE (C i) (n i)) → (∀ i, TauCeti.IsPiecewiseAffineOn Z (C i)) →
    GPOn C n Z W → GPRel {u | u ∈ unitCube p ∧ h (F u) ≤ 0} F C n Z W →
  -- the polyhedron `Q` that the surgery must avoid
  ∀ (Q : Set (Fin d → ℝ)), IsPolyhedron Q → IsCompact Q → DimLE Q ((d : ℤ) - 3) →
    DimLE (Q ∩ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}) ((q : ℤ) - 2) →
    F '' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∩ Q ⊆ {X, Y} →
    Q ⊆ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0} →
    (∃ VX : Submodule ℝ (Fin d → ℝ), VX ≤ LinearMap.range AGX.linear ∧
      VX ⊓ LinearMap.range AFX.linear = ⊥ ∧
      (∀ z ∈ Q, dist z X < ρ → z - X ∈ VX) ∧ AGX.linear (vY - vX) ∉ VX) →
    (∃ VY : Submodule ℝ (Fin d → ℝ), VY ≤ LinearMap.range AGY.linear ∧
      VY ⊓ LinearMap.range AFY.linear = ⊥ ∧
      (∀ z ∈ Q, dist z Y < ρ → z - Y ∈ VY) ∧ AGY.linear (vY - vX) ∉ VY) →
    G '' openSegment ℝ vX vY ∩ Q = ∅ →
    (∀ z ∈ Q, dist z X < ρ → z - X ∈ LinearMap.range AGX.linear) →
    (∀ z ∈ Q, dist z Y < ρ → z - Y ∈ LinearMap.range AGY.linear) →
  ∃ (F' : (Fin p → ℝ) → Fin d → ℝ) (δ : (Fin k → ℝ) → Fin d → ℝ),
    -- (1), sublevel form
    (TauCeti.IsPiecewiseAffineOn F' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∧
      (∀ u ∈ unitCube p, h (F u) = 0 → F' u = F u) ∧
      (∀ᶠ u in 𝓝 uX, F' u = F u) ∧ (∀ᶠ u in 𝓝 uY, F' u = F u) ∧
      (∀ u ∈ unitCube p, h (F u) ≤ 0 → h (F' u) ≤ 0 ∧ (h (F' u) < 0 ↔ h (F u) < 0))) ∧
    -- (2), with P1
    (TauCeti.IsPiecewiseAffineOn δ (unitCube k) ∧ InjOn δ (unitCube k) ∧
      δ '' unitCube k ⊆ F' '' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∩
        G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0} ∧
      δ '' unitCube k ⊆ {z | h z < 0}) ∧
    -- (3♭) general position on `P`; off `P`, a compact region whose image misses `G(b_G)`
    (∃ P KO : Set (Fin p → ℝ), IsPolyhedron P ∧ P ⊆ {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∧
      IsCompact KO ∧ KO ⊆ {u | u ∈ interior (unitCube p) ∧ h (F u) < 0} ∧
      (∀ u ∈ unitCube p, h (F u) ≤ 0 → u ∈ P ∨ u ∈ KO) ∧
      Disjoint (F' '' KO) (G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}) ∧
      GPRel P F' C n Z W) ∧
    -- (4), with P2
    (∃ (wX wY : Fin k → ℝ) (AX AY : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ)
        (αX αY : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ) (βX βY : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ),
      wX ∈ interior (unitCube k) ∧ wY ∈ interior (unitCube k) ∧ δ wX = X ∧ δ wY = Y ∧
      (∀ᶠ w in 𝓝 wX, δ w = AX w) ∧ (∀ᶠ w in 𝓝 wY, δ w = AY w) ∧
      AX.linear = AFX.linear ∘ₗ αX ∧ AX.linear = AGX.linear ∘ₗ βX ∧
      AY.linear = AFY.linear ∘ₗ αY ∧ AY.linear = AGY.linear ∘ₗ βY ∧
      intOr AFX.linear AGX.linear αX βX = intOr AFY.linear AGY.linear αY βY) ∧
    -- (5)
    (∀ z ∈ δ '' interior (unitCube k) \
        F' '' selfIntPts F' {u | u ∈ unitCube p ∧ h (F u) ≤ 0},
      ∀ᶠ w in 𝓝 z, w ∈ F' '' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∩
        G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0} → w ∈ δ '' unitCube k) ∧
    -- (6)
    F' '' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∩ Q ⊆ {X, Y}

end AdmissiblePrescribable
