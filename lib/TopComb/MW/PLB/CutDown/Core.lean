module

public import TopComb.MW.PLB.CutDown.Apex
public import TopComb.MW.PLB.CutDown.Ball
public import TopComb.MW.PLB.CutDown.Dim
public import TopComb.MW.PLB.CutDown.OffDiag
public import TopComb.Unknot.CollapsePoly

@[expose] public section

/-!
# The cut-down without the slice balls (for `CutDownStmt`)

`exists_cutDown_core`: in a sliced configuration with collapsible `Cᵢ` as in `CutDownStmt` (and
at least one sheet), there is a PL function `ρ ≥ 0` on `ℝˢ` whose zero set meets each slice `Mᵢ`
exactly in `Cᵢ`, such that for all small `ε > 0` the sublevel set `V = {ρ ≤ ε}` is a ball inside
the open unit ball, with PL charts `φ ⇄ φ'` onto `[-1,1]^s`, `Z ⊆ int V`, and `φ` sends
`{ρ < ε}` exactly to the open ball (in particular `φ (Z) ⊆ ball 0 1`).

`ρ` is the cone function (`exists_cone_fn`) of `C = cone(p, ⋃ Cⱼ)` for a generic apex `p`
(`exists_apex`): the half-open segments `[p, y)` miss every slice (`dim Cⱼ + dim Mᵢ + 2 ≤ s`), so
`C ∩ Mᵢ = (⋃ Cⱼ) ∩ Mᵢ = Cᵢ`, using `Cⱼ ∩ Mᵢ ⊆ Z ⊆ Cᵢ`.

What is left for `CutDownStmt` is the slice part: the sets `τᵢ = V ∩ Mᵢ = {x ∈ Mᵢ | ρ x ≤ ε}`
(sublevel sets of a neighbourhood function of the collapsible `Cᵢ` in `Mᵢ`) are PL `mᵢ`-balls
with boundary `{ρ = ε} ∩ Mᵢ`.
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb.MW.L4.CutDown

/-- The data of a cut-down ball for `ρ` at level `ε`: `V = {ρ ≤ ε}` inside the open ball,
`Z ⊆ int V`, PL charts `φ ⇄ φ'` with `{ρ < ε}` going exactly to the open ball. -/
def CutBall {s : ℕ} (Z : Set (Fin s → ℝ)) (ρ : (Fin s → ℝ) → ℝ) (ε : ℝ)
    (φ φ' : (Fin s → ℝ) → Fin s → ℝ) : Prop :=
  {x | ρ x ≤ ε} ⊆ ball 0 1 ∧ Z ⊆ interior {x | ρ x ≤ ε} ∧ MapsTo φ Z (ball 0 1) ∧
    TauCeti.IsPiecewiseAffineOn φ {x | ρ x ≤ ε} ∧ TauCeti.IsPiecewiseAffineOn φ' (Cube s) ∧
    MapsTo φ {x | ρ x ≤ ε} (Cube s) ∧ MapsTo φ' (Cube s) {x | ρ x ≤ ε} ∧
    LeftInvOn φ' φ {x | ρ x ≤ ε} ∧ LeftInvOn φ φ' (Cube s) ∧
    ∀ x, ρ x ≤ ε → (‖φ x‖ < 1 ↔ ρ x < ε)

/-- **The cut-down ball** for a sliced configuration (all of `CutDownStmt` except the slice
balls). -/
theorem exists_cutDown_core {w q s c : ℕ} {n m : Fin q → ℕ} (hq : 0 < q)
    (hnm : ∀ i, m i + c = n i) (S : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ))
    (hC : ∀ i, (∃ x₀ ∈ C i, Collapses (C i) {x₀}) ∧ S.Z ⊆ C i ∧ C i ⊆ S.M i ∧ C i ⊆ ball 0 1 ∧
      DimLE (C i) (w + 1) ∧ ∀ j, j ≠ i → C i ∩ S.M j ⊆ S.Z)
    (hdim : ∀ i, n i + w + 3 ≤ s + c) :
    ∃ ρ : (Fin s → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ρ univ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ i, ∀ x ∈ S.M i, ρ x = 0 ↔ x ∈ C i) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ φ φ' : (Fin s → ℝ) → Fin s → ℝ, CutBall S.Z ρ ε φ φ' := by
  classical
  let i₀ : Fin q := ⟨0, hq⟩
  -- the simplices of triangulations of the `Cᵢ`
  choose K hK using fun i =>
    isCompactPolyhedron_of_collapses_point (hC i).1.choose_spec.2
  let T : Finset (Finset (Fin s → ℝ)) := Finset.univ.biUnion fun i => (hK i).1.toFinset
  have hmemT : ∀ σ, σ ∈ T ↔ ∃ i, σ ∈ (K i).faces := fun σ => by simp [T]
  set Y : Set (Fin s → ℝ) := ⋃ i, C i
  have hTY : (⋃ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ))) = Y := by
    ext x
    simp only [mem_iUnion, hmemT, exists_prop, Y]
    constructor
    · rintro ⟨σ, ⟨i, hσ⟩, hx⟩
      exact ⟨i, (hK i).2 ▸ Geometry.SimplicialComplex.mem_space_iff.2 ⟨σ, hσ, hx⟩⟩
    · rintro ⟨i, hx⟩
      rw [← (hK i).2] at hx
      obtain ⟨σ, hσ, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      exact ⟨σ, ⟨i, hσ⟩, hx⟩
  have hYdim : DimLE Y ((w + 1 : ℕ) : ℤ) := by
    have := DimLE.biUnion (s := univ) finite_univ fun i _ => (hC i).2.2.2.2.1
    simpa [Y] using this
  have hsimp : ∀ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ)) ⊆ Y := fun σ hσ x hx => by
    rw [← hTY]
    exact mem_iUnion₂.2 ⟨σ, hσ, hx⟩
  have hws : w + 1 < s := by have := hdim i₀; have := hnm i₀; omega
  obtain ⟨p, hpO, hpT, hpM, hseg⟩ := exists_apex hYdim T hsimp (fun i => S.dimLE_M i (hnm i))
    hws (fun i => by have := hdim i; have := hnm i; omega) isOpen_ball
    ⟨0, mem_ball_self one_pos⟩
  have hindep : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → Fin s → ℝ) := fun σ hσ => by
    obtain ⟨i, hσ⟩ := (hmemT σ).1 hσ
    exact (K i).indep hσ
  have hYb : Y ⊆ ball 0 1 := iUnion_subset fun i => (hC i).2.2.2.1
  obtain ⟨ρ, hρ, hρ0, hρC, hev⟩ := exists_cutBall hpO T hindep hpT (hTY ▸ hYb)
  rw [hTY] at hρC
  have hρc : Continuous ρ := continuousOn_univ.1 hρ.continuousOn
  have hZ0 : ∀ x ∈ S.Z, ρ x = 0 := fun x hx =>
    (hρC x).2 (Or.inr (subset_coneOver p Y (mem_iUnion.2 ⟨i₀, (hC i₀).2.1 hx⟩)))
  refine ⟨ρ, hρ, hρ0, fun i x hx => ?_, ?_⟩
  · rw [hρC]
    constructor
    · rintro (rfl | ⟨y, hy, t, ht, rfl⟩)
      · exact (hpM i hx).elim
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [AffineMap.lineMap_apply_one] at hx ⊢
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact (hC i).2.1 ((hC j).2.2.2.2.2 i (Ne.symm hji) ⟨hj, hx⟩)
      · exact (hseg i y hy t ⟨ht.1, hlt⟩ hx).elim
    · intro hxC
      exact Or.inr (subset_coneOver p Y (mem_iUnion.2 ⟨i, hxC⟩))
  · filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
    obtain ⟨hVb, φ, φ', hφ, hφ', hmaps, hmaps', hinv, hinv', hint⟩ := hε
    have hZlt : ∀ x ∈ S.Z, ρ x < ε := fun x hx => by rw [hZ0 x hx]; exact hε0
    have hopen : IsOpen {x | ρ x < ε} := isOpen_lt hρc continuous_const
    refine ⟨φ, φ', hVb, fun x hx => interior_maximal
      (show {x | ρ x < ε} ⊆ {x | ρ x ≤ ε} from fun y (hy : ρ y < ε) => show ρ y ≤ ε from hy.le) hopen
      (hZlt x hx), fun x hx => mem_ball_zero_iff.2 ((hint x (hZlt x hx).le).2 (hZlt x hx)),
      hφ, hφ', hmaps, hmaps', hinv, hinv', hint⟩

end TopComb.MW.L4.CutDown
