module

public import TopComb.MW.PLB.CutDown.Core

@[expose] public section

/-!
# `CutDownStmt` from the slice-ball statement

`cutDownStmt_of`: `CutDownStmt w` for at least one sheet (`0 < q`; for `q = 0` the statement is
false, `Z = univ` cannot lie in `V ⊆ ball 0 1`), given `SliceBallStmt`:

* `SliceBallStmt` (relative RS 3.27 in a slice): if `X ⊆ Mᵢ ∩ ball 0 1` is collapsible and
  `ρ ≥ 0` is PL with `ρ⁻¹(0) ∩ Mᵢ = X`, then for all small `ε > 0` the set `{x ∈ Mᵢ | ρ x ≤ ε}`
  is a PL `mᵢ`-ball with boundary sphere `{ρ = ε} ∩ Mᵢ`, through an injective PL chart of
  `[-1,1]^{mᵢ}`. It combines Lemma X (`Mᵢ` is a PL `mᵢ`-manifold near `X`) and RS 3.27
  (a collapsible polyhedron in the interior of a manifold has a ball as regular neighbourhood).

Everything else is proved here: the cut-down ball `V = {ρ ≤ ε}` with its PL charts
(`exists_cutDown_core`), properness of `φ ∘ aᵢ` (`‖φ y‖ = 1 ↔ ρ y = ε` on `V`), and the
off-diagonal clause (`tup_mapsTo_offDiag`).
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb.MW.L4

/-- **Slice balls** (relative RS 3.27 in a slice; Lemma X with RS 3.27): small sublevel sets,
in a slice `Mᵢ`, of a neighbourhood function of a collapsible `X ⊆ Mᵢ ∩ ball 0 1` are PL
`mᵢ`-balls whose boundary spheres are the level sets. -/
def SliceBallStmt : Prop :=
  ∀ (q s c : ℕ) (n : Fin q → ℕ) (S : SlicedConfig q s c n) (i : Fin q) (m : ℕ), m + c = n i →
    ∀ X : Set (Fin s → ℝ), (∃ x₀ ∈ X, Collapses X {x₀}) → X ⊆ S.M i → X ⊆ ball 0 1 →
    ∀ ρ : (Fin s → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ρ univ → (∀ x, 0 ≤ ρ x) →
      (∀ x ∈ S.M i, ρ x = 0 ↔ x ∈ X) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ a : (Fin m → ℝ) → Fin s → ℝ,
        TauCeti.IsPiecewiseAffineOn a (Cube m) ∧ InjOn a (Cube m) ∧
        a '' Cube m = {x ∈ S.M i | ρ x ≤ ε} ∧ ∀ u ∈ Cube m, (ρ (a u) = ε ↔ u ∈ sphere 0 1)

/-- **`CutDownStmt`, with at least one sheet, from the slice balls.** -/
theorem cutDownStmt_of (hSB : SliceBallStmt) (w : ℕ) :
    ∀ (q s c : ℕ) (n m : Fin q → ℕ), 0 < q → (∀ i, m i + c = n i) →
    ∀ (S : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ)),
      (∀ i, (∃ x₀ ∈ C i, Collapses (C i) {x₀}) ∧ S.Z ⊆ C i ∧ C i ⊆ S.M i ∧ C i ⊆ ball 0 1 ∧
        DimLE (C i) (w + 1) ∧ ∀ j, j ≠ i → C i ∩ S.M j ⊆ S.Z) →
      (∀ i, n i + w + 3 ≤ s + c) →
      ∃ (V : Set (Fin s → ℝ)) (φ φ' : (Fin s → ℝ) → Fin s → ℝ)
        (a : ∀ i, (Fin (m i) → ℝ) → Fin s → ℝ),
        V ⊆ ball 0 1 ∧ S.Z ⊆ interior V ∧ MapsTo φ S.Z (ball 0 1) ∧
        TauCeti.IsPiecewiseAffineOn φ V ∧ TauCeti.IsPiecewiseAffineOn φ' (Cube s) ∧
        MapsTo φ V (Cube s) ∧ MapsTo φ' (Cube s) V ∧ LeftInvOn φ' φ V ∧ LeftInvOn φ φ' (Cube s) ∧
        (∀ i, TauCeti.IsPiecewiseAffineOn (a i) (Cube (m i)) ∧ InjOn (a i) (Cube (m i)) ∧
          a i '' Cube (m i) = V ∩ S.M i) ∧
        IsProperFamily (fun i => φ ∘ a i) ∧
        MapsTo (tup fun i => φ ∘ a i) (CubeProdBd m) (OffDiag q s (Cube s)) := by
  intro q s c n m hq hnm S C hC hdim
  obtain ⟨ρ, hρ, hρ0, hρM, hev⟩ := CutDown.exists_cutDown_core hq hnm S C hC hdim
  have hτ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∃ a : (Fin (m i) → ℝ) → Fin s → ℝ,
      TauCeti.IsPiecewiseAffineOn a (Cube (m i)) ∧ InjOn a (Cube (m i)) ∧
      a '' Cube (m i) = {x ∈ S.M i | ρ x ≤ ε} ∧
      ∀ u ∈ Cube (m i), (ρ (a u) = ε ↔ u ∈ sphere 0 1) :=
    Filter.eventually_all.2 fun i => hSB q s c n S i (m i) (hnm i) (C i) (hC i).1 (hC i).2.2.1
      (hC i).2.2.2.1 ρ hρ hρ0 (hρM i)
  obtain ⟨ε, ⟨φ, φ', hVb, hZint, hZφ, hφ, hφ', hmaps, hmaps', hinv, hinv', hint⟩, hτε⟩ :=
    (hev.and hτ).exists
  choose a ha using hτε
  set V : Set (Fin s → ℝ) := {x | ρ x ≤ ε}
  have himg : ∀ i, a i '' Cube (m i) = V ∩ S.M i := fun i => by
    rw [(ha i).2.2.1]
    ext x
    simp only [V, mem_ofPred_eq, mem_inter_iff]
    exact and_comm
  have haV : ∀ i, MapsTo (a i) (Cube (m i)) (V ∩ S.M i) := fun i u hu =>
    himg i ▸ mem_image_of_mem (a i) hu
  have hprop : IsProperFamily (fun i => φ ∘ a i) := fun i => by
    refine ⟨hφ.continuousOn.comp (ha i).1.continuousOn fun u hu => (haV i hu).1,
      fun u hu => hmaps (haV i hu).1, fun u hu => ?_⟩
    have hy : ρ (a i u) ≤ ε := (haV i hu).1
    have h1 : ‖φ (a i u)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hmaps hy)
    show φ (a i u) ∈ sphere 0 1 ↔ u ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm, ← (ha i).2.2.2 u hu]
    have e1 : ‖φ (a i u)‖ = 1 ↔ ¬ ‖φ (a i u)‖ < 1 :=
      ⟨fun h => h.symm ▸ lt_irrefl 1, fun h => le_antisymm h1 (not_lt.1 h)⟩
    have e2 : ρ (a i u) = ε ↔ ¬ ρ (a i u) < ε :=
      ⟨fun h => h.symm ▸ lt_irrefl ε, fun h => le_antisymm hy (not_lt.1 h)⟩
    rw [e1, e2, hint (a i u) hy]
  refine ⟨V, φ, φ', a, hVb, hZint, hZφ, hφ, hφ', hmaps, hmaps', hinv, hinv',
    fun i => ⟨(ha i).1, (ha i).2.1, himg i⟩, hprop, ?_⟩
  exact CutDown.tup_mapsTo_offDiag hinv.injOn hZφ haV hprop

end TopComb.MW.L4
