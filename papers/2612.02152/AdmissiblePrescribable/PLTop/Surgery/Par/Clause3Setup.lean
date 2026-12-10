module

public import AdmissiblePrescribable.PLTop.Surgery.Par.Clause3
public import AdmissiblePrescribable.PLTop.Surgery.SSetup

@[expose] public section

/-!
# C1♭, clause 3♭ against `SBox.Setup`

`gpRel_P` cannot hold for one fixed `Setup`: it needs the base to be shifted generically
(`Clause3.eventually_gpRel`). So the statement is for a residual set of shifts `v`, for every
`Setup` that carries the fields `S9Fields` at `v` (accompanying `Setup`). The chart `Ξ`, the
U-turn `Γ`, `h`, `F` and the background are fixed. `S9Input.lean` derives `S9Fields`;
`Clause3.UTurn.exists_of_taper` builds `Γ` from a base `W₀ + β • v`.
-/

noncomputable section

open Set Filter Module

namespace AdmissiblePrescribable.SBox

variable {k nN q d p : ℕ}

/-- **The fields for clause 3♭** (to accompany a `Setup`, for the shift `v` of the base space `E`):
a part `Sreg` of `P` off which `F' = F`, on which `F'` is injective and of chart form `Ξ ∘ Θ` over
the shifted U-turn, with `Θ` affine and injective on convex pieces. In the instantiation the base
space is `E = ℝ^q × ℝ` (the `G`-domain base and the collar coordinate `z₀ / εc`), see `S9Input`. -/
structure S9Fields {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup N] [Module ℝ N] (S : Setup k nN q d p) (Ξ : Clause3.Chart E N d) {K : ℤ}
    (Γ : Clause3.UTurn E K) (v : E) (ρ' : ℝ) where
  Sreg : Set (Fin p → ℝ)
  Θ : (Fin p → ℝ) → E × N
  off : ∀ u ∈ S.Pset ρ', u ∉ Sreg → S.F' u = S.F u
  inj : InjOn S.F' (S.Pset ρ' ∩ Sreg)
  piece : Clause3.PieceInjOn Θ (S.Pset ρ' ∩ Sreg)
  chart : ∀ u ∈ S.Pset ρ' ∩ Sreg, Θ u ∈ Ξ.dom ∧ S.F' u = Ξ.Ξ (Θ u) ∧ Γ.Over v (Θ u).1

/-- **Clause 3♭ on `P` (`gpRel_P`), generic form.** For a residual set of shifts `v ∈ E`: every
`Setup` with the given `h` and `F` that carries the fields `S9Fields` at `v` is in general position
relative to the background on `P`. Here `dim E - K = d - p` (the codimension of the U-turn). -/
theorem gpRel_P_generic {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (Ξ : Clause3.Chart E N d) {K : ℤ} (Γ : Clause3.UTurn E K)
    (hK : (finrank ℝ E : ℤ) - K = d - p) (h₀ : (Fin d → ℝ) → ℝ)
    (F₀ : (Fin p → ℝ) → Fin d → ℝ) (hF₀ : TauCeti.IsPiecewiseAffineOn F₀ (unitCube p))
    {M : ℕ} {ι : Type} [Finite ι] (C : ι → Set (Fin M → ℝ)) (n : ι → ℕ)
    (Z : (Fin M → ℝ) → Fin d → ℝ) (Wb : Set (Fin M → ℝ)) (hC : ∀ i, IsPolytopeLE (C i) (n i))
    (hZ : ∀ i, TauCeti.IsPiecewiseAffineOn Z (C i)) (hGP : GPOn C n Z Wb)
    (hrel : GPRel {u | u ∈ unitCube p ∧ h₀ (F₀ u) ≤ 0} F₀ C n Z Wb) :
    ∀ᶠ v in residual E, ∀ (S : Setup k nN q d p) (ρ' : ℝ), S.h = h₀ → S.F = F₀ →
      S9Fields S Ξ Γ v ρ' → GPRel (S.Pset ρ') S.F' C n Z Wb := by
  filter_upwards [Clause3.eventually_gpRel (N := N) Ξ Γ hK
    (hF₀.mono fun u (hu : u ∈ {u | u ∈ unitCube p ∧ h₀ (F₀ u) ≤ 0}) => hu.1) hC hZ hGP hrel]
    with v hv S ρ' hh hF fld
  subst hh hF
  exact hv _ fld.Sreg S.F' fld.Θ (fun u hu hn => ⟨hu.1, fld.off u hu hn⟩) fld.inj fld.piece
    fld.chart

end AdmissiblePrescribable.SBox
