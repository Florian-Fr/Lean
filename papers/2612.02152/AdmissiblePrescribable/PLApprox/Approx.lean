module

public import AdmissiblePrescribable.PLApprox.GP

@[expose] public section

/-!
# General-position approximation (PLApproxInput without `IsStrongGP`)

`plApprox_isGP`: every continuous `f : |K| → ℝ^d` is uniformly approximated by PL maps in
general position for `Π_r^{d₁,…,d_r}(K)` (`IsGP K dd`), for `r ≥ 2` and `dᵢ ≤ d`. This is the
input `PLApproxInput r d` (`PL/Inputs.lean`) without its strong general-position clause
`IsStrongGP`. The full input is proved in `PLApprox/StrongM.lean` (`plApprox_of_transverse`).

Construction: the PL interpolation `interp m Y` on the edgewise subdivision of mesh `1/m`
(`PLApprox/Map.lean`) with values `Y b` close to `f (pt b)` (`exists_approx`) and generic
(`Y ∈ Gen N d r m`, a dense set by `dense_gen`); generic interpolations are in general position
(`isGP_interp`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

namespace PLApprox

variable {N d r : ℕ}

/-- **Generic interpolations approximate.** For `f` continuous on `|K|` and `ε > 0` there are a mesh
`m > 0` and generic values `Y ∈ Gen N d r m` with `‖interp m Y - f‖ < ε` on `|K|`. -/
theorem exists_generic_interp (hr : 1 ≤ r) (K : Cx N) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ Y ∈ Gen N d r m, ∀ x ∈ K.space, ‖interp m Y x - f x‖ < ε := by
  obtain ⟨m, hm, δ, hδ, happrox⟩ := exists_approx K hf hε
  let U : Set ((Fin N → ℤ) → Fin d → ℝ) :=
    ⋂ b ∈ Lat N m, {Y | ‖Y b - f (pt m b)‖ < δ}
  have hU : IsOpen U := isOpen_biInter_finset fun b _ =>
    isOpen_lt (continuous_norm.comp ((continuous_apply b).sub continuous_const)) continuous_const
  have hU0 : (fun b => f (pt m b)) ∈ U :=
    Set.mem_iInter₂.2 fun b _ => by simpa using hδ
  obtain ⟨Y, hYU, hYG⟩ := (dense_gen (N := N) (d := d) hr m).inter_open_nonempty U hU ⟨_, hU0⟩
  exact ⟨m, hm, Y, hYG, happrox Y fun b hb _ => Set.mem_iInter₂.1 hYU b hb⟩

end PLApprox

/-- **General-position approximation** (`PLApproxInput` without `IsStrongGP`). Let `r ≥ 2` and
`dᵢ ≤ d`. Every continuous `f : |K| → ℝ^d` is uniformly approximated by PL maps in general
position for `Π_r^{d₁,…,d_r}(K)`. -/
theorem plApprox_isGP (r d : ℕ) :
    ∀ dd : Fin r → ℕ, 2 ≤ r → (∀ i, dd i ≤ d) →
      ∀ (N : ℕ) (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ), ContinuousOn f K.space →
        ∀ ε : ℝ, 0 < ε → ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ,
          IsGP K dd g ∧ ∀ x ∈ K.space, ‖g x - f x‖ < ε := by
  intro dd hr hdd N K f hf ε hε
  obtain ⟨m, hm, Y, hY, happrox⟩ := PLApprox.exists_generic_interp (r := r) (by omega) K hf hε
  exact ⟨PLApprox.interp m Y, PLApprox.isGP_interp hm hr hdd K hY, happrox⟩

end AdmissiblePrescribable

end
