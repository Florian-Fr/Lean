module

public import AdmissiblePrescribable.PLTop.Surgery.Statement
public import AdmissiblePrescribable.PLTop.Surgery.SApex
public import AdmissiblePrescribable.PLTop.Surgery.Par.S5Setup

@[expose] public section

/-!
# The assembly interface (C1♭)

`ConeHyp d p q k`: the hypotheses of `SurgeryCone d` for fixed `p q k`, bundled as fields.
`ConeHyp.Concl`: its conclusion. `surgeryCone_of_concl`: `SurgeryCone d` from the conclusion for
every bundle. `Pre.Fits P H`: the choices `P` (from `exists_pre`) were made for `H`.

The per-clause lemmas of the assembly are stated over `H : ConeHyp d p q k` and
`P : Pre k (d - q - 1) q d p` with `P.Fits H`.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-- The hypotheses of `SurgeryCone d` for fixed `p q k`. -/
structure ConeHyp (d p q k : ℕ) where
  hpd : p + 2 ≤ d
  hqd : q + 2 ≤ d
  hpq : p + q = k + d
  hk : 0 < k
  hk2 : 2 ≤ k
  h : (Fin d → ℝ) → ℝ
  hh : TauCeti.IsPiecewiseAffineOn h univ
  F : (Fin p → ℝ) → Fin d → ℝ
  G : (Fin q → ℝ) → Fin d → ℝ
  hF : TauCeti.IsPiecewiseAffineOn F (unitCube p)
  hFinj : InjOn F (unitCube p)
  hG : TauCeti.IsPiecewiseAffineOn G (unitCube q)
  hGinj : InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  X : Fin d → ℝ
  Y : Fin d → ℝ
  uX : Fin p → ℝ
  uY : Fin p → ℝ
  vX : Fin q → ℝ
  vY : Fin q → ℝ
  huX : uX ∈ interior (unitCube p)
  huY : uY ∈ interior (unitCube p)
  hvX : vX ∈ interior (unitCube q)
  hvY : vY ∈ interior (unitCube q)
  hFX : F uX = X
  hFY : F uY = Y
  hGX : G vX = X
  hGY : G vY = Y
  ρ : ℝ
  AFX : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AFY : (Fin p → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AGX : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AGY : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ
  hρ : 0 < ρ
  hρXY : 2 * ρ < dist X Y
  hAFXi : Function.Injective AFX.linear
  hAFYi : Function.Injective AFY.linear
  hAGXi : Function.Injective AGX.linear
  hAGYi : Function.Injective AGY.linear
  hAFX : ∀ u ∈ unitCube p, dist (F u) X < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFX u'
  hAFY : ∀ u ∈ unitCube p, dist (F u) Y < ρ → ∀ᶠ u' in 𝓝 u, F u' = AFY u'
  hAGX : ∀ v ∈ unitCube q, dist (G v) X < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGX v'
  hAGY : ∀ v ∈ unitCube q, dist (G v) Y < ρ → ∀ᶠ v' in 𝓝 v, G v' = AGY v'
  hsupX : LinearMap.range AFX.linear ⊔ LinearMap.range AGX.linear = ⊤
  hsupY : LinearMap.range AFY.linear ⊔ LinearMap.range AGY.linear = ⊤
  hmeet : ∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F u = G v →
    dist (F u) X < ρ ∨ dist (F u) Y < ρ
  htX : AFX.linear (uY - uX) ∉ LinearMap.range AGX.linear
  htY : AFY.linear (uY - uX) ∉ LinearMap.range AGY.linear
  hsX : AGX.linear (vY - vX) ∉ LinearMap.range AFX.linear
  hsY : AGY.linear (vY - vX) ∉ LinearMap.range AFY.linear
  c : Fin d → ℝ
  hcone : coneOver c (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) ⊆ {z | h z < 0}
  hH : ∀ x ∈ F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY, ∀ r ∈ Ioc (0 : ℝ) 1,
    x + r • (c - x) ∉ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  hB : ∀ (A : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin q → ℝ)), IsOpen U → U.Nonempty →
    U ⊆ unitCube q → EqOn G A U → c ∉ Set.range A
  hN2 : ∀ v ∈ segment ℝ vX vY, ∃ U ∈ 𝓝 v, ∃ (A₁ A₂ : (Fin q → ℝ) →ᵃ[ℝ] Fin d → ℝ)
    (φ : (Fin q → ℝ) →ᵃ[ℝ] ℝ), φ.linear (vY - vX) ≠ 0 ∧ φ v = 0 ∧
      (∀ w ∈ U, 0 ≤ φ w → G w = A₁ w) ∧ (∀ w ∈ U, φ w ≤ 0 → G w = A₂ w)
  M : ℕ
  ι : Type
  hι : Finite ι
  C : ι → Set (Fin M → ℝ)
  n : ι → ℕ
  Z : (Fin M → ℝ) → Fin d → ℝ
  W : Set (Fin M → ℝ)
  hC : ∀ i, IsPolytopeLE (C i) (n i)
  hZ : ∀ i, TauCeti.IsPiecewiseAffineOn Z (C i)
  hGP : GPOn C n Z W
  hrel : GPRel {u | u ∈ unitCube p ∧ h (F u) ≤ 0} F C n Z W
  Q : Set (Fin d → ℝ)
  hQ : IsPolyhedron Q
  hQc : IsCompact Q
  hQd : DimLE Q ((d : ℤ) - 3)
  hQG : DimLE (Q ∩ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}) ((q : ℤ) - 2)
  hFQ : F '' {u | u ∈ unitCube p ∧ h (F u) ≤ 0} ∩ Q ⊆ {X, Y}
  hQsub : Q ⊆ G '' {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  hVX : ∃ VX : Submodule ℝ (Fin d → ℝ), VX ≤ LinearMap.range AGX.linear ∧
    VX ⊓ LinearMap.range AFX.linear = ⊥ ∧
    (∀ z ∈ Q, dist z X < ρ → z - X ∈ VX) ∧ AGX.linear (vY - vX) ∉ VX
  hVY : ∃ VY : Submodule ℝ (Fin d → ℝ), VY ≤ LinearMap.range AGY.linear ∧
    VY ⊓ LinearMap.range AFY.linear = ⊥ ∧
    (∀ z ∈ Q, dist z Y < ρ → z - Y ∈ VY) ∧ AGY.linear (vY - vX) ∉ VY
  hP2 : G '' openSegment ℝ vX vY ∩ Q = ∅
  hQX : ∀ z ∈ Q, dist z X < ρ → z - X ∈ LinearMap.range AGX.linear
  hQY : ∀ z ∈ Q, dist z Y < ρ → z - Y ∈ LinearMap.range AGY.linear

namespace ConeHyp

variable {d p q k : ℕ} (H : ConeHyp d p q k)

/-- `b_F`. -/
def bF : Set (Fin p → ℝ) := {u | u ∈ unitCube p ∧ H.h (H.F u) ≤ 0}

/-- `b_G`. -/
def bG : Set (Fin q → ℝ) := {v | v ∈ unitCube q ∧ H.h (H.G v) ≤ 0}

/-- **The conclusion of `SurgeryCone`** for the bundle `H`. -/
def Concl : Prop :=
  ∃ (F' : (Fin p → ℝ) → Fin d → ℝ) (δ : (Fin k → ℝ) → Fin d → ℝ),
    (TauCeti.IsPiecewiseAffineOn F' H.bF ∧
      (∀ u ∈ unitCube p, H.h (H.F u) = 0 → F' u = H.F u) ∧
      (∀ᶠ u in 𝓝 H.uX, F' u = H.F u) ∧ (∀ᶠ u in 𝓝 H.uY, F' u = H.F u) ∧
      (∀ u ∈ unitCube p, H.h (H.F u) ≤ 0 →
        H.h (F' u) ≤ 0 ∧ (H.h (F' u) < 0 ↔ H.h (H.F u) < 0))) ∧
    (TauCeti.IsPiecewiseAffineOn δ (unitCube k) ∧ InjOn δ (unitCube k) ∧
      δ '' unitCube k ⊆ F' '' H.bF ∩ H.G '' H.bG ∧ δ '' unitCube k ⊆ {z | H.h z < 0}) ∧
    (∃ P KO : Set (Fin p → ℝ), IsPolyhedron P ∧ P ⊆ H.bF ∧
      IsCompact KO ∧ KO ⊆ {u | u ∈ interior (unitCube p) ∧ H.h (H.F u) < 0} ∧
      (∀ u ∈ unitCube p, H.h (H.F u) ≤ 0 → u ∈ P ∨ u ∈ KO) ∧
      Disjoint (F' '' KO) (H.G '' H.bG) ∧
      GPRel P F' H.C H.n H.Z H.W) ∧
    (∃ (wX wY : Fin k → ℝ) (AX AY : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ)
        (αX αY : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ) (βX βY : (Fin k → ℝ) →ₗ[ℝ] Fin q → ℝ),
      wX ∈ interior (unitCube k) ∧ wY ∈ interior (unitCube k) ∧ δ wX = H.X ∧ δ wY = H.Y ∧
      (∀ᶠ w in 𝓝 wX, δ w = AX w) ∧ (∀ᶠ w in 𝓝 wY, δ w = AY w) ∧
      AX.linear = H.AFX.linear ∘ₗ αX ∧ AX.linear = H.AGX.linear ∘ₗ βX ∧
      AY.linear = H.AFY.linear ∘ₗ αY ∧ AY.linear = H.AGY.linear ∘ₗ βY ∧
      intOr H.AFX.linear H.AGX.linear αX βX = intOr H.AFY.linear H.AGY.linear αY βY) ∧
    (∀ z ∈ δ '' interior (unitCube k) \ F' '' selfIntPts F' H.bF,
      ∀ᶠ w in 𝓝 z, w ∈ F' '' H.bF ∩ H.G '' H.bG → w ∈ δ '' unitCube k) ∧
    F' '' H.bF ∩ H.Q ⊆ {H.X, H.Y}

end ConeHyp

/-- **`SurgeryCone` from the bundled conclusion.** -/
theorem surgeryCone_of_concl {d : ℕ} (hc : ∀ p q k (H : ConeHyp d p q k), H.Concl) :
    SurgeryCone d := by
  intro p q k hpd hqd hpq hk h hh F G hF hFinj hG hGinj X Y uX uY vX vY huX huY hvX hvY hFX hFY
    hGX hGY ρ AFX AFY AGX AGY hρ hρXY hAFXi hAFYi hAGXi hAGYi hAFX hAFY hAGX hAGY hsupX hsupY
    hmeet htX htY hsX hsY c hcone hH hB hN2 M ι _ C n Z W hC hZ hGP hrel Q hQ hQc hQd hQG hFQ
    hQsub hVX hVY hP2 hQX hQY
  exact hc p q k ⟨hpd, hqd, hpq, by omega, hk, h, hh, F, G, hF, hFinj, hG, hGinj, X, Y, uX, uY, vX, vY,
    huX, huY, hvX, hvY, hFX, hFY, hGX, hGY, ρ, AFX, AFY, AGX, AGY, hρ, hρXY, hAFXi, hAFYi, hAGXi,
    hAGYi, hAFX, hAFY, hAGX, hAGY, hsupX, hsupY, hmeet, htX, htY, hsX, hsY, c, hcone, hH, hB, hN2,
    M, ι, inferInstance, C, n, Z, W, hC, hZ, hGP, hrel, Q, hQ, hQc, hQd, hQG, hFQ, hQsub, hVX, hVY, hP2, hQX, hQY⟩

namespace SBox

namespace Pre

variable {k nN q d p : ℕ}

/-- **`P` was chosen for `H`** (the equalities `exists_pre` returns). -/
structure Fits (P : Pre k nN q d p) (H : ConeHyp d p q k) : Prop where
  h : P.h = H.h
  F : P.F = H.F
  G : P.G = H.G
  uX : P.uX = H.uX
  e : P.e = H.uY - H.uX
  X : P.X = H.X
  Y : P.Y = H.Y
  vX : P.vX = H.vX
  vY : P.vY = H.vY
  LFX : P.LFX = H.AFX.linear
  LFY : P.LFY = H.AFY.linear
  LGX : P.LGX = H.AGX.linear
  LGY : P.LGY = H.AGY.linear

/-- `(R, rτ)` admissible (the `R`, `rτ` parts of `Params.Ok`). -/
def RTOk (R : Matrix (Fin k) (Fin k) ℝ) (rτ : ℝ) : Prop :=
  rτ ∈ Ioc (0 : ℝ) (1 / 8) ∧ 0 < R.det ∧ ∀ m, ‖R.mulVec m‖ ≤ ‖m‖

/-- `good` holds at every admissible bundle `(c', ε₁, v, λ, R, rτ)` with `(v, λ)` within some
`s > 0` of `(0, 1)`. -/
def LateV (P : Pre k nN q d p) (c' : Fin d → ℝ) (ε₁ : ℝ) (R : Matrix (Fin k) (Fin k) ℝ) (rτ : ℝ)
    (good : ∀ A : Params k q d, Params.Ok P A → Prop) : Prop :=
  ∃ s > 0, ∀ (A : Params k q d) (hA : Params.Ok P A), A.c = c' → A.ε₁ = ε₁ → A.R = R →
    A.rτ = rτ → ‖A.v‖ < s → |A.lam - 1| < s → good A hA

/-- **Late form, any `(R, rτ)`**: for small `ε₁`, every admissible `(R, rτ)`, and `(v, λ)` near
`(0, 1)`. -/
def Late (P : Pre k nN q d p) (c' : Fin d → ℝ)
    (good : ∀ A : Params k q d, Params.Ok P A → Prop) : Prop :=
  ∃ ε' > 0, ∀ ε₁ ∈ Ioc 0 ε', ∀ R rτ, RTOk R rτ → P.LateV c' ε₁ R rτ good

/-- **Late form, some `(R, rτ)`** (the steering choice of clause 6): for small `ε₁`, some
admissible `(R, rτ)`, and `(v, λ)` near `(0, 1)`. -/
def LateR (P : Pre k nN q d p) (c' : Fin d → ℝ)
    (good : ∀ A : Params k q d, Params.Ok P A → Prop) : Prop :=
  ∃ ε' > 0, ∀ ε₁ ∈ Ioc 0 ε', ∃ R rτ, RTOk R rτ ∧ P.LateV c' ε₁ R rτ good

/-- **Late form, residual shift** (the generic shift of clause 3♭): for every `ε₁`, `(R, rτ)`,
and residually many `v' = (v, (λ - 1) / εc)` near `0`. -/
def LateRes (P : Pre k nN q d p) (c' : Fin d → ℝ)
    (good : ∀ A : Params k q d, Params.Ok P A → Prop) : Prop :=
  ∀ ε₁ ∈ Ioc 0 P.ε₀, ∀ R rτ, RTOk R rτ → ∃ s > 0,
    ∀ᶠ v' in residual ((Fin q → ℝ) × ℝ), ∀ (A : Params k q d) (hA : Params.Ok P A), A.c = c' →
      A.ε₁ = ε₁ → A.R = R → A.rτ = rτ → A.v = v'.1 → A.lam = 1 + P.εc * v'.2 → ‖A.v‖ < s →
      |A.lam - 1| < s → good A hA

/-- **The apex step's output**: the cone from `c'` over the polygons is at distance `≥ δ` from
`G(b_G)` and lies in `{h < 0}` with a margin (`S5.exists_cone_dist_of_push` for `q = d - 2`,
`SApex` for `q ≤ d - 3`). -/
structure ApexOK (P : Pre k nN q d p) (H : ConeHyp d p q k) (c' : Fin d → ℝ) (δ : ℝ) : Prop where
  hδ : 0 < δ
  hdist : ∀ y ∈ coneOver c' P.polys, ∀ v ∈ H.bG, δ ≤ dist y (H.G v)
  /-- a margin `κ` of `{h < 0}` around the cone, larger than `Cd · T` (`Cd` a bound of the step
  displacement): the collar moves the middle of `Q` by about `Cd · T / 2` -/
  hmargin : ∃ κ > 0, ∃ Cd : ℝ, (∀ s v, ‖P.S.disp s v‖ ≤ Cd * ‖v‖) ∧ Cd * P.T < κ ∧
    ∀ y ∈ coneOver c' P.polys, ∀ z, dist z y < κ → H.h z < 0

/-- **The clause-6 data at the apex step** (the extra premises of `late_clause6`): the subspaces
`V_X`, `V_Y` of weak (a⁺), the genericity of the path directions `cg − vX`, `cg − vY` against
them, and the path missing `Q` off its ends (the slab turn then comes from `exists_slab_C6`,
`k ≥ 2`). -/
structure C6OK (P : Pre k nN q d p) (H : ConeHyp d p q k) : Prop where
  h : ∃ VX VY : Submodule ℝ (Fin d → ℝ),
    (∀ z ∈ H.Q, dist z H.X < H.ρ → z - H.X ∈ VX) ∧
    (∀ z ∈ H.Q, dist z H.Y < H.ρ → z - H.Y ∈ VY) ∧
    VX ⊓ LinearMap.range P.LFX = ⊥ ∧ VY ⊓ LinearMap.range P.LFY = ⊥ ∧
    P.LGX (P.cg - P.vX) ∉ VX ∧ P.LGY (P.cg - P.vY) ∉ VY ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, P.G (apexPath P.vX P.cg P.vY s) ∉ H.Q)

/-- Some avoidance bundle `S5Extra` holds for `P.setup A hA`. -/
def S5Any (P : Pre k nN q d p) (A : Params k q d) (hA : Params.Ok P A) : Prop :=
  ∃ Lo Ly δ, (P.setup A hA).S5Extra Lo Ly δ

end Pre

end SBox

end AdmissiblePrescribable
