module

public import TopComb.Unknot.CubeChart

@[expose] public section

/-!
# PL charts between gauge bodies

The argument of `TopComb.exists_plCubeChart` for any two PL gauges: if `γ₁`, `γ₂` are PL, positively
homogeneous and positive off `0`, there is a PL homeomorphism of `{γ₁ ≤ 1}` onto `{γ₂ ≤ 1}` that
carries `{γ₁ = 1}` onto `{γ₂ = 1}` and preserves every coordinate subspace (the relative
comparison of small sublevel sets, then rescaling). It is used for the half cross-polytope in
`TopComb.Unknot.ConeBall`.

## Main results

* `TopComb.exists_plGaugeChart`.
-/

noncomputable section

open Set Metric Filter Topology TauCeti

namespace TopComb

variable {q : ℕ}

theorem isCell_closedBall_zero (R : ℝ) : IsConvexCell (closedBall (0 : Fin q → ℝ) R) := by
  refine ⟨?_, isCompact_closedBall 0 R⟩
  have : closedBall (0 : Fin q → ℝ) R =
      {x | ∀ j : Option (Fin q × Bool), supFunctional j x - R ≤ 0} := by
    ext x
    simp only [mem_closedBall_zero_iff, mem_ofPred_eq, sub_nonpos]
    rw [norm_eq_sup', Finset.sup'_le_iff]
    simp
  rw [this]
  exact isConvexPolyhedron_setOf_forall fun j =>
    supFunctional j - ContinuousAffineMap.const ℝ (Fin q → ℝ) R

/-- **PL charts between gauge bodies.** -/
theorem exists_plGaugeChart {γ₁ γ₂ : (Fin q → ℝ) → ℝ} (h₁ : TauCeti.IsPLOn γ₁ univ)
    (h₂ : TauCeti.IsPLOn γ₂ univ) (hom₁ : ∀ (t : ℝ) x, 0 ≤ t → γ₁ (t • x) = t * γ₁ x)
    (hom₂ : ∀ (t : ℝ) x, 0 ≤ t → γ₂ (t • x) = t * γ₂ x)
    (pos₁ : ∀ x, x ≠ 0 → 0 < γ₁ x) (pos₂ : ∀ x, x ≠ 0 → 0 < γ₂ x) :
    ∃ T T' : (Fin q → ℝ) → Fin q → ℝ,
      TauCeti.IsPLOn T {x | γ₁ x ≤ 1} ∧ TauCeti.IsPLOn T' {x | γ₂ x ≤ 1} ∧
      MapsTo T {x | γ₁ x ≤ 1} {x | γ₂ x ≤ 1} ∧ MapsTo T' {x | γ₂ x ≤ 1} {x | γ₁ x ≤ 1} ∧
      LeftInvOn T' T {x | γ₁ x ≤ 1} ∧ LeftInvOn T T' {x | γ₂ x ≤ 1} ∧
      (∀ x, γ₁ x ≤ 1 → (γ₂ (T x) = 1 ↔ γ₁ x = 1)) ∧
      ∀ n, ∀ x, γ₁ x ≤ 1 → (T x ∈ coordSub q n ↔ x ∈ coordSub q n) := by
  have hz : ∀ {γ : (Fin q → ℝ) → ℝ}, (∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) → γ 0 = 0 :=
    fun hom => by simpa using hom 0 0 le_rfl
  have hnn : ∀ {γ : (Fin q → ℝ) → ℝ}, (∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) →
      (∀ x, x ≠ 0 → 0 < γ x) → ∀ x, 0 ≤ γ x := fun hom pos x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hz hom]
    · exact (pos x hx).le
  have hzero : ∀ {γ : (Fin q → ℝ) → ℝ}, (∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) →
      (∀ x, x ≠ 0 → 0 < γ x) → ∀ x, γ x = 0 ↔ x = 0 := fun hom pos x => by
    constructor
    · intro h
      by_contra hx
      exact (pos x hx).ne' h
    · rintro rfl
      exact hz hom
  obtain ⟨μ₁, hμ₁, hμγ₁⟩ := TopComb.RegNbhd.exists_mul_norm_le
    (continuousOn_univ.1 h₁.continuousOn) hom₁ pos₁
  obtain ⟨μ₂, hμ₂, hμγ₂⟩ := TopComb.RegNbhd.exists_mul_norm_le
    (continuousOn_univ.1 h₂.continuousOn) hom₂ pos₂
  set R : ℝ := μ₁⁻¹ + μ₂⁻¹ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set P : Set (Fin q → ℝ) := closedBall 0 R with hPdef
  have hPcell : IsConvexCell P := isCell_closedBall_zero R
  have hP := hPcell.isCompactPolyhedron
  have hV : ∀ n : Fin (q + 1), IsCompactPolyhedron (P ∩ coordSub q n) := fun n =>
    (hPcell.inter (isConvexPolyhedron_coordSub q n)).isCompactPolyhedron
  have hev := eventually_exists_sublevel_equiv_rel hP (h₁.mono (subset_univ P))
    (h₂.mono (subset_univ P)) (fun x _ => hnn hom₁ pos₁ x) (fun x _ => hnn hom₂ pos₂ x)
    (fun x _ => by rw [hzero hom₁ pos₁, hzero hom₂ pos₂]) hV (fun _ => inter_subset_left)
  obtain ⟨ε, ⟨Φ, Ψ, hΦ, hΨ, hΦm, hΨm, hΨΦ, hΦΨ, hlev, hsub⟩, hε0, hε1⟩ :=
    (hev.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))).exists
  have hε0 : 0 < ε := hε0
  have hε1 : ε < 1 := hε1
  have hεne : ε ≠ 0 := hε0.ne'
  have hscale : ∀ (γ : (Fin q → ℝ) → ℝ) (μ : ℝ), 0 < μ → μ⁻¹ ≤ R →
      (∀ x, μ * ‖x‖ ≤ γ x) → ∀ x, γ x ≤ 1 → ε • x ∈ P := by
    intro γ μ hμ hμR hμγ x hx
    rw [hPdef, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have h1 : ‖x‖ ≤ μ⁻¹ := by
      have h := (hμγ x).trans hx
      calc ‖x‖ = μ⁻¹ * (μ * ‖x‖) := by field_simp
        _ ≤ μ⁻¹ * 1 := by gcongr
        _ = μ⁻¹ := mul_one _
    nlinarith [norm_nonneg x]
  have hscaleB : ∀ x, γ₁ x ≤ 1 → ε • x ∈ P :=
    hscale γ₁ μ₁ hμ₁ (by rw [hR]; linarith [inv_pos.2 hμ₂]) hμγ₁
  have hscaleC : ∀ x, γ₂ x ≤ 1 → ε • x ∈ P :=
    hscale γ₂ μ₂ hμ₂ (by rw [hR]; linarith [inv_pos.2 hμ₁]) hμγ₂
  have hinv : ∀ {γ : (Fin q → ℝ) → ℝ}, (∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) →
      ∀ x, γ (ε⁻¹ • x) = ε⁻¹ * γ x := fun hom x => hom _ _ (inv_nonneg.2 hε0.le)
  set T : (Fin q → ℝ) → Fin q → ℝ := fun x => ε⁻¹ • Φ (ε • x) with hT
  set T' : (Fin q → ℝ) → Fin q → ℝ := fun z => ε⁻¹ • Ψ (ε • z) with hT'
  have hsmulPL : ∀ (c : ℝ) (s : Set (Fin q → ℝ)), TauCeti.IsPLOn (fun x : Fin q → ℝ => c • x) s :=
    fun c s => isPLOn_continuousAffineMap
      (c • ContinuousLinearMap.id ℝ (Fin q → ℝ)).toContinuousAffineMap s
  refine ⟨T, T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsmulPL ε⁻¹ univ).comp (hΦ.comp (hsmulPL ε _) fun x hx => hscaleB x hx)
      (fun _ _ => mem_univ _)
  · exact (hsmulPL ε⁻¹ univ).comp (hΨ.comp (hsmulPL ε _) fun x hx => hscaleC x hx)
      (fun _ _ => mem_univ _)
  · intro x hx
    have hx : γ₁ x ≤ 1 := hx
    have h1 : γ₁ (ε • x) ≤ ε := by rw [hom₁ _ _ hε0.le]; nlinarith
    have h2 := ((hlev _ (hscaleB x hx)).1).1 h1
    show γ₂ (ε⁻¹ • Φ (ε • x)) ≤ 1
    rw [hinv hom₂, inv_mul_le_iff₀ hε0, mul_one]
    exact h2
  · intro z hz
    have hz : γ₂ z ≤ 1 := hz
    have hw := hΨm (hscaleC z hz)
    have hΦw : Φ (Ψ (ε • z)) = ε • z := hΦΨ (hscaleC z hz)
    have h2 : γ₂ (Φ (Ψ (ε • z))) ≤ ε := by
      rw [hΦw, hom₂ _ _ hε0.le]
      nlinarith
    have h1 := ((hlev _ hw).1).2 h2
    show γ₁ (ε⁻¹ • Ψ (ε • z)) ≤ 1
    rw [hinv hom₁, inv_mul_le_iff₀ hε0, mul_one]
    exact h1
  · intro x hx
    simp only [hT, hT']
    rw [smul_smul, mul_inv_cancel₀ hεne, one_smul, hΨΦ (hscaleB x hx), smul_smul,
      inv_mul_cancel₀ hεne, one_smul]
  · intro z hz
    simp only [hT, hT']
    rw [smul_smul, mul_inv_cancel₀ hεne, one_smul, hΦΨ (hscaleC z hz), smul_smul,
      inv_mul_cancel₀ hεne, one_smul]
  · intro x hx
    have hle := (hlev _ (hscaleB x hx)).1
    have hlt := (hlev _ (hscaleB x hx)).2
    show γ₂ (ε⁻¹ • Φ (ε • x)) = 1 ↔ γ₁ x = 1
    rw [hinv hom₂]
    rw [hom₁ _ _ hε0.le] at hle hlt
    constructor
    · intro h
      have hn : γ₂ (Φ (ε • x)) = ε := by
        field_simp at h
        linarith
      have h1 : ε * γ₁ x ≤ ε := hle.2 hn.le
      have h2 : ¬ ε * γ₁ x < ε := fun h' => absurd (hlt.1 h') (by rw [hn]; exact lt_irrefl _)
      have : ε * γ₁ x = ε := le_antisymm h1 (not_lt.1 h2)
      exact mul_left_cancel₀ hεne (this.trans (mul_one ε).symm)
    · intro h
      have h1 : ε * γ₁ x = ε := by rw [h, mul_one]
      have h2 : γ₂ (Φ (ε • x)) ≤ ε := hle.1 h1.le
      have h3 : ¬ γ₂ (Φ (ε • x)) < ε := fun h' => absurd (hlt.2 h') (by rw [h1]; exact lt_irrefl _)
      have : γ₂ (Φ (ε • x)) = ε := le_antisymm h2 (not_lt.1 h3)
      rw [this, inv_mul_cancel₀ hεne]
  · intro n x hx
    by_cases hnq : n ≤ q
    · have h := hsub ⟨n, Nat.lt_succ_of_le hnq⟩ _ (hscaleB x hx)
      simp only at h
      have hΦP : Φ (ε • x) ∈ P := hΦm (hscaleB x hx)
      show ε⁻¹ • Φ (ε • x) ∈ coordSub q n ↔ x ∈ coordSub q n
      constructor
      · intro hT1
        have h3 : Φ (ε • x) ∈ coordSub q n := by
          have := smul_mem_coordSub ε hT1
          rwa [smul_smul, mul_inv_cancel₀ hεne, one_smul] at this
        have h4 := (h.1 ⟨hΦP, h3⟩).2
        have := smul_mem_coordSub ε⁻¹ h4
        rwa [smul_smul, inv_mul_cancel₀ hεne, one_smul] at this
      · intro hx'
        exact smul_mem_coordSub _ (h.2 ⟨hscaleB x hx, smul_mem_coordSub ε hx'⟩).2
    · rw [coordSub_of_le (by omega)]
      simp

end TopComb
