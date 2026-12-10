module

public import AdmissiblePrescribable.PLTop.Surgery.SSetup
public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause6

@[expose] public section

/-!
# Clause 6 against `Setup` (C1♭)

`S8Data S Q X Y` collects the `Q`-dependent facts that the instantiation provides next to
`S : Setup`. `Setup.clause6` then gives clause 6 of `SurgeryCone`
for `S.F'`. The box boundary condition `hbd` (`Q = F ∘ Ψ` on clamped points off the box) is the
one that `isPL_glue` and clause 1 also use.
-/

noncomputable section

open Set

namespace AdmissiblePrescribable.SBox

variable {k nN q d p : ℕ}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- The `Q`-dependent data of clause 6. -/
structure S8Data (S : Setup k nN q d p) (Q : Set (Fin d → ℝ)) (X Y : Fin d → ℝ) where
  /-- the radii of the conical regions around `X` and `Y` -/
  rX : ℝ
  rY : ℝ
  /-- the linear parts of the `G`-sheet at `X` and `Y` (`range AGX.linear`, `range AGY.linear`) -/
  LX : Submodule ℝ (Fin d → ℝ)
  LY : Submodule ℝ (Fin d → ℝ)
  hFQ : S.F '' S.bF ∩ Q ⊆ {X, Y}
  /-- hypothesis (a) of `SurgeryCone`, with `rX ≤ ρ` -/
  hQX : ∀ z ∈ Q, dist z X < rX → z - X ∈ LX
  hQY : ∀ z ∈ Q, dist z Y < rY → z - Y ∈ LY
  /-- near `X`, the affine `G`-sheet lies in `G(b_G)` -/
  hGX : ∀ z, dist z X < rX → z - X ∈ LX → z ∈ S.G '' S.bG
  hGY : ∀ z, dist z Y < rY → z - Y ∈ LY → z ∈ S.G '' S.bG
  /-- the crossing set, and the description of the box map on `G(b_G)` (`meet_iff`) -/
  cross : Set X3
  hmeet : ∀ x ∈ Data.box S.tlo S.thi, S.D.Q x.1 x.2.1 x.2.2 ∈ S.G '' S.bG →
    S.D.Q x.1 x.2.1 x.2.2 ∈ S.F '' S.bF ∨ x ∈ cross
  /-- the steering data at `X` (from `DimLE.eventually_steer`) -/
  gX : Fin d → ℝ
  BX : (Fin k → ℝ) →ₗ[ℝ] Fin d → ℝ
  m₀X : Fin k → ℝ
  ηX : ℝ
  hsteerX : ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀X < ηX →
    ‖s • gX + c • BX m‖ < rX → X + (s • gX + c • BX m) ∉ Q ∩ S.G '' S.bG
  /-- near `X`, a crossing point is a U-turn point -/
  hturnX : ∀ x ∈ cross, dist (S.D.Q x.1 x.2.1 x.2.2) X < rX →
    ∃ s : ℝ, 0 < s ∧ ∃ c : ℝ, 0 < c ∧ ∃ m : Fin k → ℝ, dist m m₀X < ηX ∧
      S.D.Q x.1 x.2.1 x.2.2 = X + (s • gX + c • BX m)
  gY : Fin d → ℝ
  BY : (Fin k → ℝ) →ₗ[ℝ] Fin d → ℝ
  m₀Y : Fin k → ℝ
  ηY : ℝ
  hsteerY : ∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀Y < ηY →
    ‖s • gY + c • BY m‖ < rY → Y + (s • gY + c • BY m) ∉ Q ∩ S.G '' S.bG
  hturnY : ∀ x ∈ cross, dist (S.D.Q x.1 x.2.1 x.2.2) Y < rY →
    ∃ s : ℝ, 0 < s ∧ ∃ c : ℝ, 0 < c ∧ ∃ m : Fin k → ℝ, dist m m₀Y < ηY ∧
      S.D.Q x.1 x.2.1 x.2.2 = Y + (s • gY + c • BY m)
  /-- thinness away from `X` and `Y` (from `C6.exists_thin`) -/
  hthin : ∀ x ∈ Data.box S.tlo S.thi, rX ≤ dist (S.D.Q x.1 x.2.1 x.2.2) X →
    rY ≤ dist (S.D.Q x.1 x.2.1 x.2.2) Y → S.D.Q x.1 x.2.1 x.2.2 ∉ Q

namespace Setup

variable (S : Setup k nN q d p)

/-- **Clause 6 of `SurgeryCone`** for the glued sheet `S.F'`. -/
theorem clause6 {Q : Set (Fin d → ℝ)} {X Y : Fin d → ℝ} (T : S8Data S Q X Y)
    (hbd : ∀ x, x ∉ Data.box S.tlo S.thi →
      S.D.Q (clX S.tlo S.thi x).1 (clX S.tlo S.thi x).2.1 (clX S.tlo S.thi x).2.2 =
        S.F (S.Ψ (clX S.tlo S.thi x))) :
    S.F' '' S.bF ∩ Q ⊆ {X, Y} := by
  have hturn : ∀ (Z g : Fin d → ℝ) (B : (Fin k → ℝ) →ₗ[ℝ] Fin d → ℝ) (m₀ : Fin k → ℝ)
      (η rZ : ℝ),
      (∀ s : ℝ, 0 < s → ∀ c : ℝ, 0 < c → ∀ m : Fin k → ℝ, dist m m₀ < η →
        ‖s • g + c • B m‖ < rZ → Z + (s • g + c • B m) ∉ Q ∩ S.G '' S.bG) →
      (∀ x ∈ T.cross, dist (S.D.Q x.1 x.2.1 x.2.2) Z < rZ →
        ∃ s : ℝ, 0 < s ∧ ∃ c : ℝ, 0 < c ∧ ∃ m : Fin k → ℝ, dist m m₀ < η ∧
          S.D.Q x.1 x.2.1 x.2.2 = Z + (s • g + c • B m)) →
      ∀ x ∈ T.cross, dist (S.D.Q x.1 x.2.1 x.2.2) Z < rZ →
        S.D.Q x.1 x.2.1 x.2.2 ∈ S.G '' S.bG → S.D.Q x.1 x.2.1 x.2.2 ∉ Q := by
    intro Z g B m₀ η rZ hsteer hform x hx hd hG
    obtain ⟨s, hs, c, hc, m, hm, hQx⟩ := hform x hx hd
    exact C6.not_mem_of_turn hsteer hs hc hm hQx
      hd hG
  refine C6.clause6_of (box := Data.box S.tlo S.thi) (Ψ := S.Ψ)
    (Qb := fun x => S.D.Q x.1 x.2.1 x.2.2) (F := S.F) (cross := T.cross)
    (fun u _ hu => ?_) (fun x hx => ?_) T.hFQ T.hQX T.hQY T.hGX T.hGY T.hmeet
    (hturn X T.gX T.BX T.m₀X T.ηX T.rX T.hsteerX T.hturnX)
    (hturn Y T.gY T.BY T.m₀Y T.ηY T.rY T.hsteerY T.hturnY) T.hthin
  · refine glue_of_not_mem (B := Data.box S.tlo S.thi) hbd fun h => hu ⟨_, h, S.hΨΨinv u⟩
  · change glue S.F S.Ψ S.Ψinv (clX S.tlo S.thi) _ (S.Ψ x) = _
    rw [glue_of_mem (B := Data.box S.tlo S.thi) S.hΨΨinv (fun _ hy => clX_of_mem hy)
      (by rw [S.hΨinvΨ]; exact hx), S.hΨinvΨ]

end Setup

end AdmissiblePrescribable.SBox
