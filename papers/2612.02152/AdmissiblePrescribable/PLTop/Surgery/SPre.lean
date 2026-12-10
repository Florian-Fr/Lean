module

public import AdmissiblePrescribable.PLTop.Surgery.SFBox
public import AdmissiblePrescribable.PLTop.Surgery.SGSide
public import AdmissiblePrescribable.PLTop.Surgery.SGlue
public import AdmissiblePrescribable.PLTop.Surgery.STau

@[expose] public section

/-!
# The instantiation, phase 2: from the choices to the box map (C1♭)

`Pre` collects the choices made before the apex `c′` and the scale `ε₁` (phase 1, `SChoices`):
the end frames, the affine sheets near `X`, `Y`, the path `γ = apexPath v_X c_G v_Y` with its
fibre `Steps` and chart facts, the twist `Φ ε` and the `G`-domain base `Ψ_G ε` for `ε ≤ ε₀`, the
scale `T` (`μ = T/4`), the polygons, and the box facts.

For the late choices `A : Params` (the apex `c′`, the scale `ε₁ ∈ (0, ε₀]` and the further
parameters listed at `Params`):
* `Pre.Ψ ε₁` is the `F`-box chart, `Pre.W ε₁ t m = Ψ_G ε₁ (ι (sP t) (ε₁ • (m, 0)))`;
* `Pre.data A : SBox.Data` is the box map, with `tlo = −T`, `thi = 1 + T`;
* `Pre.good`: it satisfies `SBox.Good` when `A` is admissible (`Params.Ok`).
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace SBox

/-- The choices before the apex and `ε₁` (phase 1 of the instantiation). -/
structure Pre (k nN q d p : ℕ) where
  hp : k + nN + 1 = p
  hd : nN + 1 + q = d
  nG : ℕ
  rG : ℕ
  hnG : nG + 1 = q
  hkrG : k + rG = nG
  h : (Fin d → ℝ) → ℝ
  F : (Fin p → ℝ) → Fin d → ℝ
  G : (Fin q → ℝ) → Fin d → ℝ
  hhpl : TauCeti.IsPiecewiseAffineOn h univ
  hFpl : TauCeti.IsPiecewiseAffineOn F (unitCube p)
  hFinj : InjOn F (unitCube p)
  hGpl : TauCeti.IsPiecewiseAffineOn G (unitCube q)
  hGinj : InjOn G {v | v ∈ unitCube q ∧ h (G v) ≤ 0}
  uX : Fin p → ℝ
  e : Fin p → ℝ
  X : Fin d → ℝ
  Y : Fin d → ℝ
  vX : Fin q → ℝ
  vY : Fin q → ℝ
  cg : Fin q → ℝ
  LFX : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ
  LFY : (Fin p → ℝ) →ₗ[ℝ] Fin d → ℝ
  LGX : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ
  LGY : (Fin q → ℝ) →ₗ[ℝ] Fin d → ℝ
  αX : Matrix (Fin p) (Fin k) ℝ
  αY : Matrix (Fin p) (Fin k) ℝ
  βX : Matrix (Fin q) (Fin k) ℝ
  βY : Matrix (Fin q) (Fin k) ℝ
  HX : Matrix (Fin p) (Fin nN) ℝ
  HY : Matrix (Fin p) (Fin nN) ℝ
  hαβX : ∀ m, LFX (αX *ᵥ m) = LGX (βX *ᵥ m)
  hαβY : ∀ m, LFY (αY *ᵥ m) = LGY (βY *ᵥ m)
  hdetB : (blk hp (catC rfl αX HX) (colOf e)).det ≠ 0
  /-- the orientation facts of the flips (for clause 4, `Par/IntOrPre.lean`) -/
  hdetBX : 0 < (blk hp (catC rfl αX HX) (colOf e)).det
  hdetBY : 0 < (blk hp (catC rfl αY HY) (colOf e)).det
  hfibX : 0 < (blk hd (LinearMap.toMatrix' LFX * ncol (-1) e HX) (LinearMap.toMatrix' LGX)).det
  hfibY : 0 < (blk hd (LinearMap.toMatrix' LFY * ncol 1 e HY) (LinearMap.toMatrix' LGY)).det
  hLGXi : Function.Injective LGX
  hLGYi : Function.Injective LGY
  hLFXi : Function.Injective LFX
  hLFYi : Function.Injective LFY
  /-- the affine sheets near the ends -/
  ρF : ℝ
  σG : ℝ
  hFX : ∀ v : Fin p → ℝ, ‖v‖ < ρF → F (uX + v) = X + LFX v
  hFY : ∀ v : Fin p → ℝ, ‖v‖ < ρF → F (uX + e + v) = Y + LFY v
  hGX : ∀ w : Fin q → ℝ, ‖w‖ < σG → G (vX + w) = X + LGX w
  hGY : ∀ w : Fin q → ℝ, ‖w‖ < σG → G (vY + w) = Y + LGY w
  /-- the fibre steps along the path -/
  S : Steps d (nN + 1)
  hS0 : S.N₀ = LinearMap.toMatrix' LFX * ncol (-1) e HX
  hS1 : S.Nend = LinearMap.toMatrix' LFY * ncol 1 e HY
  hab : ∀ i, S.a i < S.b i
  hπX : ∀ w : Fin q → ℝ, ‖w‖ < σG → ∀ i, pathParam vX cg vY (vX + w) ≤ S.a i
  hπY : ∀ w : Fin q → ℝ, ‖w‖ < σG → ∀ i, S.b i ≤ pathParam vX cg vY (vY + w)
  hπγ : ∀ s ∈ Icc (0 : ℝ) 1, pathParam vX cg vY (apexPath vX cg vY s) = s
  /-- the tube around the path, and the chart on it -/
  rT : ℝ
  htube : ∀ b, (∃ s ∈ Icc (0 : ℝ) 1, dist b (apexPath vX cg vY s) ≤ rT) →
    b ∈ unitCube q ∧ h (G b) < 0
  εc : ℝ
  hεc : 0 < εc
  hchart : ∀ b b', (∃ s ∈ Icc (0 : ℝ) 1, dist b (apexPath vX cg vY s) ≤ rT) →
    (∃ s ∈ Icc (0 : ℝ) 1, dist b' (apexPath vX cg vY s) ≤ rT) →
    ∀ z z' : Fin (nN + 1) → ℝ, (∀ i, |z i| ≤ 1) → (∀ i, |z' i| ≤ 1) →
    G b + εc • S.disp (pathParam vX cg vY b) z = G b' + εc • S.disp (pathParam vX cg vY b') z' →
    b = b' ∧ z = z'
  hcollar : ∀ b, (∃ s ∈ Icc (0 : ℝ) 1, dist b (apexPath vX cg vY s) ≤ rT) →
    ∀ z : Fin (nN + 1) → ℝ, z ≠ 0 → (∀ i, |z i| ≤ 1) → ∀ v ∈ unitCube q, h (G v) ≤ 0 →
    G v ≠ G b + εc • S.disp (pathParam vX cg vY b) z
  /-- the chart image over the tube lies in `{h < 0}` -/
  hcneg : ∀ b, (∃ s ∈ Icc (0 : ℝ) 1, dist b (apexPath vX cg vY s) ≤ rT) →
    ∀ z : Fin (nN + 1) → ℝ, (∀ i, |z i| ≤ 1) →
      h (G b + εc • S.disp (pathParam vX cg vY b) z) < 0
  /-- the twist and the `G`-domain base, for `ε ≤ ε₀` -/
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  Φ : ℝ → (Fin p → ℝ) → Fin p → ℝ
  hΦpl : ∀ ε ∈ Ioc 0 ε₀, TauCeti.IsPiecewiseAffineOn (Φ ε) univ
  hΦbij : ∀ ε ∈ Ioc 0 ε₀, Function.Bijective (Φ ε)
  Ktw : ℝ
  hΦdisp : ∀ ε ∈ Ioc 0 ε₀, ∀ x, ‖Φ ε x - x‖ ≤ Ktw * ε
  hΦlo : ∀ ε ∈ Ioc 0 ε₀, ∀ t z, t ≤ 1 / 4 → Φ ε (Shear.ι hp t z) = Shear.ι hp t z
  hΦcore : ∀ ε ∈ Ioc 0 ε₀, ∀ t, Φ ε (Shear.ι hp t 0) = Shear.ι hp t 0
  hΦhi : ∀ ε ∈ Ioc 0 ε₀, ∀ t z, 3 / 4 ≤ t → ‖z‖ ≤ ε →
    blk hp (catC rfl αX HX) (colOf e) *ᵥ Φ ε (Shear.ι hp t z) = catC rfl αY HY *ᵥ z + t • e
  ΨG : ℝ → (Fin q → ℝ) → Fin q → ℝ
  R₁ : Matrix (Fin q) (Fin rG) ℝ
  R₂ : Matrix (Fin q) (Fin rG) ℝ
  KG : ℝ
  hΨGinj : ∀ ε ∈ Ioc 0 ε₀, Function.Injective (ΨG ε)
  hΨGpl : ∀ ε ∈ Ioc 0 ε₀, TauCeti.IsPiecewiseAffineOn (ΨG ε) univ
  hΨGcore : ∀ ε ∈ Ioc 0 ε₀, ∀ s, ΨG ε (Shear.ι hnG s 0) = apexPath vX cg vY s
  hΨGdist : ∀ ε ∈ Ioc 0 ε₀, ∀ s z, ‖z‖ ≤ ε →
    dist (ΨG ε (Shear.ι hnG s z)) (apexPath vX cg vY s) ≤ KG * ε
  hΨGlo : ∀ ε ∈ Ioc 0 ε₀, ∀ s z, s ≤ 1 / 4 → ‖z‖ ≤ ε →
    ΨG ε (Shear.ι hnG s z) = apexPath vX cg vY s + catC hkrG βX R₁ *ᵥ z
  hΨGhi : ∀ ε ∈ Ioc 0 ε₀, ∀ s z, 3 / 4 ≤ s → ‖z‖ ≤ ε →
    ΨG ε (Shear.ι hnG s z) = apexPath vX cg vY s + catC hkrG βY R₂ *ᵥ z
  /-- the scales -/
  T : ℝ
  hT : 0 < T
  hT1 : T < 1 / 2
  hTεc : 2 * T ≤ εc
  Cα : ℝ
  hCα : ∀ m z, ‖m‖ ≤ 1 → ‖z‖ ≤ 1 → ‖αX *ᵥ m + HX *ᵥ z‖ ≤ Cα ∧ ‖αY *ᵥ m + HY *ᵥ z‖ ≤ Cα
  hρF : T * ‖e‖ + ε₀ * Cα < ρF
  Cβ : ℝ
  hCβ : ∀ m, ‖m‖ ≤ 1 → ‖βX *ᵥ m‖ ≤ Cβ ∧ ‖βY *ᵥ m‖ ≤ Cβ
  hσG : ε₀ * (Cβ + 1) < σG
  hKG0 : 0 ≤ KG
  hKG : (KG + 1) * ε₀ ≤ rT
  hε₀c : ε₀ ≤ εc
  /-- the box lies in `int I^p ∩ {h ∘ F < 0}` -/
  hbox : ∀ ε ∈ Ioc 0 ε₀, ∀ x ∈ Data.box (-T) (1 + T),
    SChart.fbox hp rfl uX (blk hp (catC rfl αX HX) (colOf e)) (Φ ε) ε x ∈ interior (unitCube p) ∧
      h (F (SChart.fbox hp rfl uX (blk hp (catC rfl αX HX) (colOf e)) (Φ ε) ε x)) < 0
  /-- the push centre is `Pi.single i₀ (1/4)` -/
  i₀ : Fin k
  /-- the polygons -/
  Na : ℕ
  ba : ℕ → ℝ
  Pa : ℕ → Fin d → ℝ
  Nb : ℕ
  bb : ℕ → ℝ
  Pb : ℕ → Fin d → ℝ
  hba : ∀ i < Na, ba i < ba (i + 1)
  hba0 : ba 0 = 0
  hbaN : ba Na = 1
  hbb : ∀ i < Nb, bb i < bb (i + 1)
  hbb0 : bb 0 = 0
  hbbN : bb Nb = 1
  hNa : 0 < Na
  hNb : 0 < Nb
  hpolyA : ∀ r ∈ Icc (0 : ℝ) 1,
    polygon Na ba Pa r = F (uX + (T / 4 + r * (1 - 2 * (T / 4))) • e)
  hpolyB : ∀ r ∈ Icc (0 : ℝ) 1,
    polygon Nb bb Pb r = G (apexPath vX cg vY r) + εc • S.disp r (Fin.cons (-(T / 4) / εc) 0)
  hPaB : Pa 0 = Pb 0
  hPaN : Pa Na = Pb Nb

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- `μ = T / 4`. -/
def μ : ℝ := P.T / 4

/-- The `F`-box frame `[Q₀ | e]`. -/
def B : Matrix (Fin p) (Fin p) ℝ := blk P.hp (catC rfl P.αX P.HX) (colOf P.e)

/-- The `F`-box chart. -/
def Ψ (ε₁ : ℝ) : X3 → Fin p → ℝ := SChart.fbox P.hp rfl P.uX P.B (P.Φ ε₁) ε₁

/-- Its inverse. -/
def Ψinv (ε₁ : ℝ) : (Fin p → ℝ) → X3 :=
  SChart.fboxInv P.hp rfl P.uX P.B (Function.invFun (P.Φ ε₁)) ε₁

/-- The path parameter of the box: `uP` clamped to `[0, 1]`. -/
def sP (t : ℝ) : ℝ := max 0 (min 1 ((t - P.μ) / (1 - 2 * P.μ)))

/-- The `G`-domain base. -/
def W (ε₁ : ℝ) (t : ℝ) (m : Fin k → ℝ) : Fin q → ℝ :=
  P.ΨG ε₁ (Shear.ι P.hnG (P.sP t) (ε₁ • catV P.hkrG m 0))

/-- The path parameter. -/
def π : (Fin q → ℝ) → ℝ := pathParam P.vX P.cg P.vY

/-- The late choices: the apex `c`, the scale `ε₁`, the shift `v`, the collar factor `λ`, the push
frame turn `R` (the box's `m`-coordinate enters as `R m`) and the push radius `r_τ`. The apex is
chosen for avoidance, the generic shift `(v, λ)` for clause 3♭, and `(R, r_τ)` for the steering
of clause 6. -/
structure Params (k q d : ℕ) where
  c : Fin d → ℝ
  ε₁ : ℝ
  v : Fin q → ℝ
  lam : ℝ
  R : Matrix (Fin k) (Fin k) ℝ
  rτ : ℝ

/-- The admissible late choices. -/
structure Params.Ok (A : Params k q d) : Prop where
  hε : A.ε₁ ∈ Ioc 0 P.ε₀
  hv : ‖A.v‖ ≤ P.ε₀
  hlam : A.lam ∈ Icc (3 / 4 : ℝ) (3 / 2)
  hr : A.rτ ∈ Ioc (0 : ℝ) (1 / 8)
  hRdet : 0 < A.R.det
  hR : ∀ m, ‖A.R *ᵥ m‖ ≤ ‖m‖

/-- The push profile `τ`. -/
def τP (A : Params k q d) : (Fin k → ℝ) → ℝ :=
  τfun (P.T / 2) (P.T / A.rτ) (Pi.single P.i₀ (1 / 4)) A.rτ

/-- The push `(z₀ + dep) / λ` (in `[0, T/2]`). -/
def push (A : Params k q d) (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : ℝ :=
  max 0 (min (P.τP A m - 8 * P.T * max 0 (ρ - 1 / 8))
    (min (1 / 2 * max 0 (t + 2 * (P.T / 2))) (1 / 2 * max 0 (1 + 2 * (P.T / 2) - t))))

/-- The taper `β(t, m)`: the push at `ρ ≤ ρ₁ = 1/8`. -/
def taper (A : Params k q d) (y : ℝ × (Fin k → ℝ)) : ℝ :=
  max 0 (min (P.τP A y.2)
    (min (1 / 2 * max 0 (y.1 + 2 * (P.T / 2))) (1 / 2 * max 0 (1 + 2 * (P.T / 2) - y.1))))

theorem push_of_le (A : Params k q d) {t : ℝ} {m : Fin k → ℝ} {ρ : ℝ} (hρ : ρ ≤ 1 / 8) :
    P.push A t m ρ = P.taper A (t, m) := by
  simp only [push, taper, max_eq_left (by linarith : ρ - 1 / 8 ≤ 0), mul_zero, sub_zero]

/-- The shifted base `W₀ + push • v`. -/
def Ws (A : Params k q d) (t : ℝ) (m : Fin k → ℝ) (ρ : ℝ) : Fin q → ℝ :=
  P.W A.ε₁ t (A.R *ᵥ m) + P.push A t m ρ • A.v

/-- **The box map data**, for the late choices `A`. -/
def data (A : Params k q d) : Data k nN d where
  α t m := P.F (P.Ψ A.ε₁ (t, A.R *ᵥ m, 0))
  Fψ t m z := P.F (P.Ψ A.ε₁ (t, A.R *ᵥ m, z))
  GW t m := P.G (P.W A.ε₁ t (A.R *ᵥ m))
  sW t m := P.π (P.W A.ε₁ t (A.R *ᵥ m))
  GWs t m ρ := P.G (P.Ws A t m ρ)
  sWs t m ρ := P.π (P.Ws A t m ρ)
  S := P.S
  εc := P.εc
  ε₁ := A.ε₁
  μ := P.μ
  κ := (1 - 2 * P.μ) / 3
  κ' := 1 / 2
  a := P.T / 2
  cc := 8 * P.T
  ρ₁ := 1 / 8
  lam := A.lam
  τ := P.τP A
  D := Dfun
  Na := P.Na
  ba := P.ba
  Pa := P.Pa
  Nb := P.Nb
  bb := P.bb
  Pb := P.Pb
  c := A.c

end Pre

end SBox

end AdmissiblePrescribable
