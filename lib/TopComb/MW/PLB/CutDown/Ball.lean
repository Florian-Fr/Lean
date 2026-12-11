module

public import TopComb.MW.PLB.CutDown.Chart
public import TopComb.MW.Global.Ball.ConeFn

@[expose] public section

/-!
# The cut-down ball (for `CutDownStmt`, the absolute part)

For a cone `C = cone(p, X)` from an apex `p` over a finite union `X` of simplices whose affine
spans miss `p`, with `p ∈ ball 0 1` and `X ⊆ ball 0 1`, the cone function `ρ` of
`exists_cone_fn` (zero set `C`) has, for all small `ε > 0`, sublevel sets `V = {ρ ≤ ε}` inside
the open unit ball, with PL charts `φ : V ≅ [-1,1]^s` (both ways PL, `exists_plHomeo_gauge'`)
that send the level set `{ρ = ε}` to the boundary sphere (`exists_cutBall`).

`V ⊆ ball 0 1`: `C` lies in the convex hull of finitely many points of the open ball, hence in a
smaller ball `ball 0 r`; `ρ` has a positive minimum `μ` on the sphere of radius `r`, and for
`ε < μ` the star body `V` (star-shaped from `p`) cannot cross that sphere.
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb.MW.L4.CutDown

variable {s : ℕ}

/-- The cone over a finite union of simplices from a point of the open ball, all in the open
ball, lies in a smaller ball. -/
theorem exists_cone_subset_ball {p : Fin s → ℝ} (hp : p ∈ ball (0 : Fin s → ℝ) 1)
    (T : Finset (Finset (Fin s → ℝ)))
    (hX : (⋃ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ))) ⊆ ball 0 1) :
    ∃ r < 1, insert p (coneOver p (⋃ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ)))) ⊆ ball 0 r := by
  classical
  set F : Finset (Fin s → ℝ) := insert p (T.biUnion id)
  have hσF : ∀ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ)) ⊆ convexHull ℝ (F : Set (Fin s → ℝ)) :=
    fun σ hσ => convexHull_mono fun x hx => by
      simp only [F, Finset.coe_insert, Finset.coe_biUnion, id]
      exact Or.inr (mem_iUnion₂.2 ⟨σ, hσ, hx⟩)
  have hpF : p ∈ convexHull ℝ (F : Set (Fin s → ℝ)) :=
    subset_convexHull ℝ _ (by simp [F])
  have hFb : convexHull ℝ (F : Set (Fin s → ℝ)) ⊆ ball 0 1 := by
    refine convexHull_min (fun x hx => ?_) (convex_ball 0 1)
    simp only [F, Finset.coe_insert, Finset.coe_biUnion, id, mem_insert_iff, mem_iUnion₂] at hx
    rcases hx with rfl | ⟨σ, hσ, hx⟩
    · exact hp
    · exact hX (mem_iUnion₂.2 ⟨σ, hσ, subset_convexHull ℝ _ hx⟩)
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball
    (F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hFb
  refine ⟨r, hr, fun x hx => hsub ?_⟩
  rcases hx with rfl | ⟨z, hz, t, ht, rfl⟩
  · exact hpF
  · obtain ⟨σ, hσ, hz⟩ := mem_iUnion₂.1 hz
    exact (convex_convexHull ℝ _).lineMap_mem hpF (hσF σ hσ hz) ht

/-- **The cut-down ball.** For the cone `C = cone(p, X)` (`X` a finite union of simplices whose
affine spans miss `p`, `p` and `X` in the open unit ball) there is a PL function `ρ ≥ 0` on
`ℝˢ` with zero set `C` such that for all small `ε > 0` the sublevel set `V = {ρ ≤ ε}` lies in
the open unit ball and has PL charts `φ : V ⇄ [-1,1]^s : φ'` sending `{ρ < ε}` exactly to the
open ball. -/
theorem exists_cutBall {p : Fin s → ℝ} (hp : p ∈ ball (0 : Fin s → ℝ) 1)
    (T : Finset (Finset (Fin s → ℝ)))
    (hT : ∀ σ ∈ T, AffineIndependent ℝ ((↑) : σ → Fin s → ℝ))
    (ha : ∀ σ ∈ T, p ∉ affineSpan ℝ (σ : Set (Fin s → ℝ)))
    (hX : (⋃ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ))) ⊆ ball 0 1) :
    ∃ ρ : (Fin s → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ρ univ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x, ρ x = 0 ↔ x ∈ insert p (coneOver p (⋃ σ ∈ T, convexHull ℝ (σ : Set (Fin s → ℝ))))) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | ρ x ≤ ε} ⊆ ball 0 1 ∧
        ∃ φ φ' : (Fin s → ℝ) → Fin s → ℝ,
          TauCeti.IsPiecewiseAffineOn φ {x | ρ x ≤ ε} ∧ TauCeti.IsPiecewiseAffineOn φ' (Cube s) ∧
          MapsTo φ {x | ρ x ≤ ε} (Cube s) ∧ MapsTo φ' (Cube s) {x | ρ x ≤ ε} ∧
          LeftInvOn φ' φ {x | ρ x ≤ ε} ∧ LeftInvOn φ φ' (Cube s) ∧
          ∀ x, ρ x ≤ ε → (‖φ x‖ < 1 ↔ ρ x < ε) := by
  obtain ⟨ρ, hρ, hρ0, hρC, hγ⟩ := exists_cone_fn p T hT ha
  refine ⟨ρ, hρ, hρ0, hρC, ?_⟩
  have hρc : Continuous ρ := continuousOn_univ.1 hρ.continuousOn
  obtain ⟨r, hr1, hCr⟩ := exists_cone_subset_ball hp T hX
  have hpr : ‖p‖ < r := mem_ball_zero_iff.1 (hCr (mem_insert p _))
  -- a positive lower bound of `ρ` on the sphere of radius `r`
  obtain ⟨μ, hμ, hμS⟩ : ∃ μ > 0, ∀ y ∈ sphere (0 : Fin s → ℝ) r, μ ≤ ρ y := by
    rcases (sphere (0 : Fin s → ℝ) r).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin s → ℝ) r).exists_isMinOn hne
      hρc.continuousOn
    refine ⟨ρ x₀, lt_of_le_of_ne (hρ0 x₀) fun h => ?_, fun y hy => hmin hy⟩
    have := mem_ball_zero_iff.1 (hCr ((hρC x₀).1 h.symm))
    rw [mem_sphere_zero_iff_norm.1 hx₀] at this
    exact lt_irrefl _ this
  filter_upwards [Ioo_mem_nhdsGT hμ] with ε hε
  obtain ⟨γ, hγPL, hhom, hpos, hle, hlt⟩ := hγ ε hε.1
  have hle' : ∀ x, ρ x ≤ ε ↔ γ (x - p) ≤ 1 := fun x => Set.ext_iff.1 hle x
  have hlt' : ∀ x, ρ x < ε ↔ γ (x - p) < 1 := fun x => Set.ext_iff.1 hlt x
  refine ⟨fun x hx => ?_, ?_⟩
  · -- `V` stays inside `ball 0 r`
    refine mem_ball_zero_iff.2 (lt_trans ?_ hr1)
    by_contra hge
    push Not at hge
    have hcont : ContinuousOn (fun t : ℝ => ‖AffineMap.lineMap p x t‖) (Icc 0 1) :=
      (continuous_norm.comp (AffineMap.lineMap_continuous (p := p) (q := x))).continuousOn
    obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc zero_le_one hcont
      ⟨by simpa using hpr.le, by simpa using hge⟩
    set y := AffineMap.lineMap p x t
    have hy : ρ y ≤ ε := by
      rw [hle']
      have hyp : y - p = t • (x - p) := by
        simp only [y, AffineMap.lineMap_apply_module', add_sub_cancel_right]
      rw [hyp, hhom t _ ht.1]
      have hx' := (hle' x).1 hx
      nlinarith [ht.1, ht.2]
    have := hμS y (mem_sphere_zero_iff_norm.2 hyt)
    linarith [hε.2]
  · obtain ⟨h, h', hh, hh', hmaps, hmaps', hinv, hinv', hint⟩ :=
      exists_plHomeo_gauge' hγPL hhom hpos p
    have hV : {x | ρ x ≤ ε} = {y | γ (y - p) ≤ 1} := hle
    rw [hV]
    exact ⟨h, h', hh, hh', hmaps, hmaps', fun y hy => hinv y hy, hinv',
      fun x hx => by rw [hint x ((hle' x).1 hx), hlt']⟩

end TopComb.MW.L4.CutDown
