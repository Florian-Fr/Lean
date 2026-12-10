module

public import AdmissiblePrescribable.PLTop.Surgery.SSetup

@[expose] public section

/-!
# Clause 1 of C1♭ against `Setup`

For `S : Setup` with the gluing condition `hbd` (`Q = F ∘ Ψ` on the clamped faces):
* `F'_of_not_mem`: off `Ψ(box)`, `F' = F`; `F'_Ψ`: on the box, `F' ∘ Ψ = Q`;
* `isPL_F'`: `F'` is PL on `b_F` when `Q` is PL on the box;
* `clause1`: clause 1 of `SurgeryCone` (sublevel form), given `h ∘ Q < 0` on the box and `F' = F`
  near `u_X`, `u_Y`.
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable.SBox

namespace Setup

variable {k nN q d p : ℕ} (S : Setup k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- The gluing condition. -/
def Hbd : Prop :=
  ∀ x : X3, x ∉ Data.box S.tlo S.thi →
    S.D.Q (clX S.tlo S.thi x).1 (clX S.tlo S.thi x).2.1 (clX S.tlo S.thi x).2.2 =
      S.F (S.Ψ (clX S.tlo S.thi x))

variable {S}

theorem tlo_le_thi : S.tlo ≤ S.thi := by linarith [S.htlo, S.hthi]

theorem F'_of_not_mem (hbd : S.Hbd) {u : Fin p → ℝ} (hu : ∀ x ∈ Data.box S.tlo S.thi, S.Ψ x ≠ u) :
    S.F' u = S.F u := by
  refine glue_of_not_mem (fun x hx => hbd x hx) fun h => hu _ h (S.hΨΨinv u)

theorem F'_Ψ {x : X3} (hx : x ∈ Data.box S.tlo S.thi) : S.F' (S.Ψ x) = S.D.Q x.1 x.2.1 x.2.2 := by
  have := glue_of_mem (F := S.F) (Q := fun x : X3 => S.D.Q x.1 x.2.1 x.2.2)
    (cl := clX S.tlo S.thi) S.hΨΨinv (fun x hx => clX_of_mem hx) (u := S.Ψ x)
    (by rw [S.hΨinvΨ]; exact hx)
  rw [S.hΨinvΨ] at this
  exact this

theorem isPL_F' (hQ : TauCeti.IsPiecewiseAffineOn (fun x : X3 => S.D.Q x.1 x.2.1 x.2.2)
    (Data.box S.tlo S.thi)) : TauCeti.IsPiecewiseAffineOn S.F' S.bF :=
  (isPL_glue S.hΨpl S.hΨinvpl (isPL_clX _ _) (clX_mem tlo_le_thi) hQ S.hFpl
    fun x hx => interior_subset (S.hΨbox x hx).1).mono fun _ hu => hu.1

/-- **Clause 1** (sublevel form). -/
theorem clause1 (hbd : S.Hbd)
    (hQ : TauCeti.IsPiecewiseAffineOn (fun x : X3 => S.D.Q x.1 x.2.1 x.2.2)
      (Data.box S.tlo S.thi))
    (hneg : ∀ x ∈ Data.box S.tlo S.thi, S.h (S.D.Q x.1 x.2.1 x.2.2) < 0)
    {uX uY : Fin p → ℝ} (hX : ∀ᶠ u in 𝓝 uX, S.F' u = S.F u) (hY : ∀ᶠ u in 𝓝 uY, S.F' u = S.F u) :
    TauCeti.IsPiecewiseAffineOn S.F' S.bF ∧
      (∀ u ∈ unitCube p, S.h (S.F u) = 0 → S.F' u = S.F u) ∧
      (∀ᶠ u in 𝓝 uX, S.F' u = S.F u) ∧ (∀ᶠ u in 𝓝 uY, S.F' u = S.F u) ∧
      (∀ u ∈ unitCube p, S.h (S.F u) ≤ 0 →
        S.h (S.F' u) ≤ 0 ∧ (S.h (S.F' u) < 0 ↔ S.h (S.F u) < 0)) := by
  refine ⟨isPL_F' hQ, fun u _ hu0 => ?_, hX, hY, fun u _ hu => ?_⟩
  · refine F'_of_not_mem hbd fun x hx hxu => ?_
    have := (S.hΨbox x hx).2
    rw [hxu, hu0] at this
    exact lt_irrefl _ this
  · by_cases hin : ∃ x ∈ Data.box S.tlo S.thi, S.Ψ x = u
    · obtain ⟨x, hx, rfl⟩ := hin
      rw [F'_Ψ hx]
      have h1 := hneg x hx
      have h2 := (S.hΨbox x hx).2
      exact ⟨h1.le, iff_of_true h1 h2⟩
    · push Not at hin
      rw [F'_of_not_mem hbd hin]
      exact ⟨hu, Iff.rfl⟩

end Setup

end AdmissiblePrescribable.SBox
