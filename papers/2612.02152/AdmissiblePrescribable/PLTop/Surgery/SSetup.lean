module

public import AdmissiblePrescribable.PLTop.Surgery.SGlue
public import AdmissiblePrescribable.PLTop.Surgery.Chart
public import AdmissiblePrescribable.PLTop.Surgery.Statement

@[expose] public section

/-!
# The interface of the instantiation (C1♭)

`Setup` is what the instantiation delivers to the proofs of the clauses (`Par/`): the abstract box
map `SBox.Data` with `Good`, tied to the actual `F`, `G`, `h` through the box chart `Ψ` (a global
PL bijection) and the `G`-domain base `W`, plus the chart data (`Chart.lean`). The sheet is
`F' = glue F Ψ Ψinv (clX tlo thi) Q`. The regions are `satM ρ'` (saturated middle) and
`body ρ'` (`K_O` in box coordinates).
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable.SBox

/-- What the instantiation delivers. -/
structure Setup (k nN q d p : ℕ) where
  hp : k + nN + 1 = p
  hd : nN + 1 + q = d
  tlo : ℝ
  thi : ℝ
  htlo : tlo < 0
  hthi : 1 < thi
  D : Data k nN d
  hD : Good D tlo thi
  h : (Fin d → ℝ) → ℝ
  F : (Fin p → ℝ) → Fin d → ℝ
  G : (Fin q → ℝ) → Fin d → ℝ
  hhpl : TauCeti.IsPiecewiseAffineOn h univ
  hFpl : TauCeti.IsPiecewiseAffineOn F (unitCube p)
  hFinj : InjOn F (unitCube p)
  hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)
  hGinj : InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  /-- the box chart, a global PL bijection -/
  Ψ : (ℝ × (Fin k → ℝ) × (Fin nN → ℝ)) → Fin p → ℝ
  Ψinv : (Fin p → ℝ) → (ℝ × (Fin k → ℝ) × (Fin nN → ℝ))
  hΨΨinv : ∀ u, Ψ (Ψinv u) = u
  hΨinvΨ : ∀ x, Ψinv (Ψ x) = x
  hΨpl : TauCeti.IsPiecewiseAffineOn Ψ univ
  hΨinvpl : TauCeti.IsPiecewiseAffineOn Ψinv (unitCube p)
  hΨbox : ∀ x ∈ Data.box tlo thi, Ψ x ∈ interior (unitCube p) ∧ h (F (Ψ x)) < 0
  hFψ : ∀ t m z, D.Fψ t m z = F (Ψ (t, m, z))
  hα : ∀ t m, D.α t m = F (Ψ (t, m, 0))
  /-- the `G`-domain base and the path parameter -/
  W : ℝ → (Fin k → ℝ) → Fin q → ℝ
  π : (Fin q → ℝ) → ℝ
  hGW : ∀ t m, D.GW t m = G (W t m)
  hsW : ∀ t m, D.sW t m = π (W t m)
  hWinj : InjOn (fun y : ℝ × (Fin k → ℝ) => W y.1 y.2)
    {y | y.1 ∈ Icc D.μ (1 - D.μ) ∧ ‖y.2‖ ≤ 1}
  hWbG : ∀ t ∈ Icc tlo thi, ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 →
    W t m ∈ unitCube q ∧ h (G (W t m)) ≤ 0
  /-- the generic shift (for clause 3♭): the chart base is `W t m + ((z₀ + dep) / λ) • v` -/
  v : Fin q → ℝ
  hGWs : ∀ t m ρ, D.GWs t m ρ = G (W t m + ((D.z0 t m ρ + D.dep t) / D.lam) • v)
  hsWs : ∀ t m ρ, D.sWs t m ρ = π (W t m + ((D.z0 t m ρ + D.dep t) / D.lam) • v)
  hWsbG : ∀ t ∈ Icc tlo thi, ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ ρ, 0 ≤ ρ →
    W t m + ((D.z0 t m ρ + D.dep t) / D.lam) • v ∈ unitCube q ∧
      h (G (W t m + ((D.z0 t m ρ + D.dep t) / D.lam) • v)) ≤ 0
  /-- the chart (at the shifted base) is injective and has the collar, at scale `εc` -/
  hchart_inj : ∀ t t' m m' ρ ρ' (z z' : Fin (nN + 1) → ℝ), t ∈ Icc tlo thi → t' ∈ Icc tlo thi →
    ‖m‖ ≤ 1 → ‖m'‖ ≤ 1 → 0 ≤ ρ → 0 ≤ ρ' → (∀ i, |z i| ≤ 1) → (∀ i, |z' i| ≤ 1) →
    D.GWs t m ρ + D.dispS t m ρ z = D.GWs t' m' ρ' + D.dispS t' m' ρ' z' →
    W t m + ((D.z0 t m ρ + D.dep t) / D.lam) • v = W t' m' + ((D.z0 t' m' ρ' + D.dep t') / D.lam) • v ∧ z = z'
  hcollar : ∀ t ∈ Icc tlo thi, ∀ m : Fin k → ℝ, ‖m‖ ≤ 1 → ∀ ρ, 0 ≤ ρ →
    ∀ z : Fin (nN + 1) → ℝ, z ≠ 0 → (∀ i, |z i| ≤ 1) → ∀ w ∈ unitCube q, h (G w) ≤ 0 →
    G w ≠ D.GWs t m ρ + D.dispS t m ρ z

variable {k nN q d p : ℕ}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

namespace Setup

variable (S : Setup k nN q d p)

/-- The new sheet. -/
def F' : (Fin p → ℝ) → Fin d → ℝ :=
  glue S.F S.Ψ S.Ψinv (clX S.tlo S.thi) (fun x => S.D.Q x.1 x.2.1 x.2.2)

def bF : Set (Fin p → ℝ) := {u | u ∈ unitCube p ∧ S.h (S.F u) ≤ 0}

def bG : Set (Fin q → ℝ) := {v | v ∈ unitCube q ∧ S.h (S.G v) ≤ 0}

/-- The saturated part of the middle of the box: near the core, where the push is large. -/
def satM (ρ' : ℝ) : Set X3 :=
  {x | x ∈ Data.box S.tlo S.thi ∧ x.1 ∈ Icc S.D.μ (1 - S.D.μ) ∧ ‖x.2.2‖ ≤ ρ' ∧
    S.D.μ / 2 ≤ S.D.τ x.2.1}

/-- The legs in `P`: near the core (`‖z‖ ≤ ρ'`) or where the push is off (there `F' = F`). -/
def legsP (ρ' : ℝ) : Set X3 :=
  {x | x ∈ Data.box S.tlo S.thi ∧ (x.1 ≤ S.D.μ ∨ 1 - S.D.μ ≤ x.1) ∧
    (‖x.2.2‖ ≤ ρ' ∨ S.D.z0 x.1 x.2.1 ‖x.2.2‖ = -S.D.dep x.1)}

/-- The body region (`K_O` in box coordinates): the middle off the saturated part, and the legs
away from the core (there the chart has `z ≠ 0`, so the collar keeps them off `G(b_G)`). -/
def body (ρ' : ℝ) : Set X3 :=
  {x | x ∈ Data.box S.tlo S.thi ∧ x.1 ∈ Icc S.D.μ (1 - S.D.μ) ∧
    (ρ' ≤ ‖x.2.2‖ ∨ S.D.τ x.2.1 ≤ S.D.μ / 2)} ∪
  {x | x ∈ Data.box S.tlo S.thi ∧ (x.1 ≤ S.D.μ ∨ 1 - S.D.μ ≤ x.1) ∧ ρ' ≤ ‖x.2.2‖}

/-- The open box. -/
def boxO : Set X3 :=
  {x | x.1 ∈ Ioo S.tlo S.thi ∧ ‖x.2.1‖ < 1 ∧ ‖x.2.2‖ < 1}

/-- The polyhedron `P` of clause 3♭: the legs near the core or without push, the saturated middle,
and the complement of the **open** box (so that `P` is closed; on `∂box`, `F' = F`), within
`b_F`. -/
def Pset (ρ' : ℝ) : Set (Fin p → ℝ) :=
  S.bF ∩ (S.Ψ '' (S.satM ρ' ∪ S.legsP ρ') ∪ (S.Ψ '' S.boxO)ᶜ)

end Setup

end AdmissiblePrescribable.SBox
