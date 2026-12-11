module

public import TopComb.MW.R2.Chart
public import TopComb.MW.R2.AgreeAlong

@[expose] public section

/-!
# Local disjunction for `r = 2`

`TopComb.MW.R2.localDisjunction2`: `ZeemanU1Stmt → FrInjProdStmt → LocalDisjunction2Stmt d`.

## Proof

Straighten the fixed ball by the chart of U1: `F₀ x ↦ (x, 0)`, `F₁ s ↦ (g s, h s)`.
1. On the boundary sphere of the product cube, the 2-point difference is `(g s − x, h s)`.
2. **Shear**: `(σ g s − x, h s) ≠ 0` on the boundary sphere for `σ ∈ [0,1]`, because `h ≠ 0` on
   `∂[-1,1]^q` and `‖g s‖ < 1` inside. Homotopy extension turns the given extension of the 2-point
   map into an extension of `prodMap h = (−x, h s)`.
3. **Desuspend** (`FrInjProdStmt`): `h|∂` extends to `h' : [-1,1]^q → ℝ^c − 0`.
4. **Proper extension**: `k̄(s) = ‖s‖ (g, h)(s/‖s‖)` for `‖s‖ ≥ ½` and `½ (g(2s), clamp h'(2s))` for
   `‖s‖ ≤ ½`. It equals `(g, h)` on the boundary, is proper, and has nonzero second coordinate, so
   it misses `[-1,1]^p × 0`. Go back to the cube with `H⁻¹`.
-/

namespace TopComb.MW

namespace R2

open Set Metric

/-! ### The shear (shared with realization and with the product desuspension for `r ≥ 3`) -/

/-- **Shear.** On the boundary sphere of `[-1,1]^p × [-1,1]^q`, the vector `(σ • g s − x, v)` is
nonzero for `σ ∈ [0, 1]`, provided `v ≠ 0` whenever `s ∈ ∂[-1,1]^q`, and `‖g s‖ < 1` whenever `s`
is interior. -/
theorem shear_ne_zero {p q c : ℕ} {g : (Fin q → ℝ) → Fin p → ℝ} {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hg : ∀ s ∈ Cube q, s ∉ CubeBd q → ‖g s‖ < 1) {x : Fin p → ℝ} {s : Fin q → ℝ}
    (hxs : (x, s) ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1) {v : Fin c → ℝ}
    (hv : s ∈ CubeBd q → v ≠ 0) : ((σ • g s - x, v) : (Fin p → ℝ) × (Fin c → ℝ)) ≠ 0 := by
  intro h0
  have h1 : σ • g s - x = 0 := congrArg Prod.fst h0
  have h2 : v = 0 := congrArg Prod.snd h0
  have hn : max ‖x‖ ‖s‖ = 1 := by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hxs
    exact hxs
  have hs : s ∈ Cube q := mem_closedBall_zero_iff.2 (hn ▸ le_max_right _ _)
  by_cases hsb : s ∈ CubeBd q
  · exact hv hsb h2
  · have hsn : ‖s‖ ≠ 1 := fun h => hsb (mem_sphere_zero_iff_norm.2 h)
    have hx1 : ‖x‖ = 1 := by
      rcases le_total ‖x‖ ‖s‖ with h | h
      · exact absurd (by rw [max_eq_right h] at hn; exact hn) hsn
      · rwa [max_eq_left h] at hn
    have hgx : σ • g s = x := sub_eq_zero.1 h1
    have : ‖σ • g s‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
      calc σ * ‖g s‖ ≤ 1 * ‖g s‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hg s hs hsb
    rw [hgx, hx1] at this
    exact lt_irrefl _ this

/-! ### Clamping into the unit ball -/

/-- Radial clamping into the closed unit ball: `v ↦ v / max(1, ‖v‖)`. -/
noncomputable def clamp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) : V :=
  (max 1 ‖v‖)⁻¹ • v

section Clamp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem continuous_clamp : Continuous (clamp : V → V) := by
  unfold clamp
  refine Continuous.smul ?_ continuous_id
  exact (continuous_const.max continuous_norm).inv₀ fun v =>
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

theorem clamp_ne_zero {v : V} (hv : v ≠ 0) : clamp v ≠ 0 := by
  unfold clamp
  exact smul_ne_zero (inv_ne_zero (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne') hv

theorem norm_clamp_le (v : V) : ‖clamp v‖ ≤ 1 := by
  unfold clamp
  have hpos : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right _ _

theorem clamp_of_norm_le {v : V} (hv : ‖v‖ ≤ 1) : clamp v = v := by
  unfold clamp
  rw [max_eq_left hv, inv_one, one_smul]

end Clamp

/-! ### The proper extension -/

/-- **Proper extension** (step 4 above). Let `k = (g, h) : [-1,1]^q → [-1,1]^p × [-1,1]^c` be
proper (`‖k s‖ = 1 ↔ s ∈ ∂`) with `h ≠ 0` on `∂[-1,1]^q`, and let `h'` extend `h|∂` into
`ℝ^c − 0`. Then there is a proper `k̄` equal to `k` on `∂[-1,1]^q`, with nonzero second coordinate
everywhere. -/
theorem exists_proper_extension {p q c : ℕ}
    {k : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ)} (hk : ContinuousOn k (Cube q))
    (hkm : ∀ s ∈ Cube q, ‖k s‖ ≤ 1) (hkb : ∀ s ∈ Cube q, ‖k s‖ = 1 ↔ s ∈ CubeBd q)
    (hk2 : ∀ s ∈ CubeBd q, (k s).2 ≠ 0) {h' : (Fin q → ℝ) → Fin c → ℝ}
    (hh' : ContinuousOn h' (Cube q)) (hh'0 : MapsTo h' (Cube q) {0}ᶜ)
    (hh'b : EqOn h' (fun s => (k s).2) (CubeBd q)) :
    ∃ kb : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      ContinuousOn kb (Cube q) ∧ (∀ s ∈ Cube q, ‖kb s‖ ≤ 1) ∧
      (∀ s ∈ Cube q, ‖kb s‖ = 1 ↔ s ∈ CubeBd q) ∧ EqOn kb k (CubeBd q) ∧
      ∀ s ∈ Cube q, (kb s).2 ≠ 0 := by
  classical
  set h'' : (Fin q → ℝ) → Fin c → ℝ := fun s => clamp (h' s)
  have hh''b : EqOn h'' (fun s => (k s).2) (CubeBd q) := fun s hs => by
    simp only [h'']
    rw [hh'b hs]
    exact clamp_of_norm_le ((norm_snd_le _).trans
      (hkm s (sphere_subset_closedBall hs)))
  let f₁ : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) := fun s => ‖s‖ • k (‖s‖⁻¹ • s)
  let f₂ : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun s => (1 / 2 : ℝ) • ((k ((2 : ℝ) • s)).1, h'' ((2 : ℝ) • s))
  let kb : (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) := fun s => if 1 / 2 ≤ ‖s‖ then f₁ s else f₂ s
  -- the radial projection of `s ≠ 0` lies on the boundary
  have hrad : ∀ s : Fin q → ℝ, s ≠ 0 → ‖s‖⁻¹ • s ∈ CubeBd q := fun s hs => by
    rw [CubeBd, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hs)]
  have hpos : ∀ s : Fin q → ℝ, 1 / 2 ≤ ‖s‖ → s ≠ 0 := fun s hs h0 => by
    rw [h0, norm_zero] at hs
    norm_num at hs
  have h2s : ∀ s : Fin q → ℝ, ‖s‖ ≤ 1 / 2 → (2 : ℝ) • s ∈ Cube q := fun s hs => by
    rw [Cube, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]
    linarith
  have hkb1 : ∀ s, 1 / 2 ≤ ‖s‖ → kb s = f₁ s := fun s hs => by
    simp only [kb, hs, ite_true]
  have hkb2 : ∀ s, ‖s‖ < 1 / 2 → kb s = f₂ s := fun s hs => by
    simp only [kb, not_le.2 hs, ite_false]
  -- agreement on the sphere `‖s‖ = 1/2`
  have hagree : ∀ s : Fin q → ℝ, ‖s‖ = 1 / 2 → f₁ s = f₂ s := by
    intro s hs
    have h2 : ‖s‖⁻¹ • s = (2 : ℝ) • s := by rw [hs]; norm_num
    have hbd : (2 : ℝ) • s ∈ CubeBd q := by
      rw [CubeBd, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_two, hs]
      norm_num
    simp only [f₁, f₂]
    rw [h2, hs, hh''b hbd]
  refine ⟨kb, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity, by pasting the closed pieces `‖s‖ ≥ 1/2` and `‖s‖ ≤ 1/2`
    have hP : Cube q = (Cube q ∩ {s | 1 / 2 ≤ ‖s‖}) ∪ {s : Fin q → ℝ | ‖s‖ ≤ 1 / 2} := by
      ext s
      simp only [Cube, mem_closedBall_zero_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hs
        rcases le_total (1 / 2 : ℝ) ‖s‖ with h | h
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr h
      · rintro (⟨hs, -⟩ | h)
        · exact hs
        · linarith
    rw [hP]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
      (isClosed_le continuous_norm continuous_const)
    · set P₁ : Set (Fin q → ℝ) := Cube q ∩ {s | 1 / 2 ≤ ‖s‖}
      have hP₁ : ∀ s ∈ P₁, 1 / 2 ≤ ‖s‖ := fun s hs => hs.2
      have hinv : ContinuousOn (fun s : Fin q → ℝ => ‖s‖⁻¹ • s) P₁ :=
        (continuous_norm.continuousOn.inv₀ fun s hs => norm_ne_zero_iff.2
          (hpos s (hP₁ s hs))).smul continuous_id.continuousOn
      have hc : ContinuousOn f₁ P₁ :=
        continuous_norm.continuousOn.smul (hk.comp hinv fun s hs =>
          sphere_subset_closedBall (hrad s (hpos s (hP₁ s hs))))
      exact hc.congr fun s hs => hkb1 s (hP₁ s hs)
    · have hd : ContinuousOn (fun s : Fin q → ℝ => (2 : ℝ) • s) {s : Fin q → ℝ | ‖s‖ ≤ 1 / 2} :=
        (by fun_prop : Continuous fun s : Fin q → ℝ => (2 : ℝ) • s).continuousOn
      have h1 : ContinuousOn (fun s : Fin q → ℝ => (k ((2 : ℝ) • s)).1)
          {s : Fin q → ℝ | ‖s‖ ≤ 1 / 2} :=
        continuous_fst.comp_continuousOn (hk.comp hd fun s hs => h2s s hs)
      have h2 : ContinuousOn (fun s : Fin q → ℝ => h'' ((2 : ℝ) • s))
          {s : Fin q → ℝ | ‖s‖ ≤ 1 / 2} :=
        (continuous_clamp.comp_continuousOn hh').comp hd fun s hs => h2s s hs
      have hc : ContinuousOn f₂ {s : Fin q → ℝ | ‖s‖ ≤ 1 / 2} :=
        ContinuousOn.smul (f := fun _ => (1 / 2 : ℝ)) continuousOn_const (h1.prodMk h2)
      refine hc.congr fun s hs => ?_
      rcases (show ‖s‖ ≤ 1 / 2 from hs).lt_or_eq with h | h
      · exact hkb2 s h
      · rw [hkb1 s h.ge, hagree s h]
  · -- norm bound
    intro s hs
    have hs1 : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.1 hs
    by_cases h : 1 / 2 ≤ ‖s‖
    · rw [hkb1 s h]
      simp only [f₁, norm_smul, norm_norm]
      calc ‖s‖ * ‖k (‖s‖⁻¹ • s)‖ ≤ ‖s‖ * 1 :=
            mul_le_mul_of_nonneg_left (hkm _ (sphere_subset_closedBall (hrad s (hpos s h))))
              (norm_nonneg _)
        _ ≤ 1 := by rw [mul_one]; exact hs1
    · rw [hkb2 s (not_le.1 h)]
      simp only [f₂, norm_smul, Real.norm_eq_abs, Prod.norm_def]
      have h1 : ‖(k ((2 : ℝ) • s)).1‖ ≤ 1 :=
        (norm_fst_le _).trans (hkm _ (h2s s (not_le.1 h).le))
      have h2 : ‖h'' ((2 : ℝ) • s)‖ ≤ 1 := norm_clamp_le _
      calc |(1 / 2 : ℝ)| * max ‖(k ((2 : ℝ) • s)).1‖ ‖h'' ((2 : ℝ) • s)‖ ≤ 1 / 2 * 1 := by
            rw [abs_of_pos (by norm_num)]
            exact mul_le_mul_of_nonneg_left (max_le h1 h2) (by norm_num)
        _ ≤ 1 := by norm_num
  · -- properness
    intro s hs
    have hs1 : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.1 hs
    constructor
    · intro hn
      by_contra hsb
      have hlt : ‖s‖ < 1 := lt_of_le_of_ne hs1 fun h => hsb (mem_sphere_zero_iff_norm.2 h)
      by_cases h : 1 / 2 ≤ ‖s‖
      · rw [hkb1 s h] at hn
        simp only [f₁, norm_smul, norm_norm] at hn
        have := hkm _ (sphere_subset_closedBall (hrad s (hpos s h)))
        nlinarith [norm_nonneg (k (‖s‖⁻¹ • s))]
      · rw [hkb2 s (not_le.1 h)] at hn
        simp only [f₂, norm_smul, Real.norm_eq_abs, Prod.norm_def] at hn
        have h1 : ‖(k ((2 : ℝ) • s)).1‖ ≤ 1 :=
          (norm_fst_le _).trans (hkm _ (h2s s (not_le.1 h).le))
        have h2 : ‖h'' ((2 : ℝ) • s)‖ ≤ 1 := norm_clamp_le _
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
        have := max_le h1 h2
        linarith
    · intro hsb
      have hs1' : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hsb
      rw [hkb1 s (by rw [hs1']; norm_num)]
      simp only [f₁, hs1', inv_one, one_smul]
      exact (hkb s hs).2 hsb
  · -- equals `k` on the boundary
    intro s hsb
    have hs1' : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hsb
    rw [hkb1 s (by rw [hs1']; norm_num)]
    simp only [f₁, hs1', inv_one, one_smul]
  · -- nonzero second coordinate
    intro s hs
    by_cases h : 1 / 2 ≤ ‖s‖
    · rw [hkb1 s h]
      simp only [f₁, Prod.smul_snd]
      exact smul_ne_zero (norm_ne_zero_iff.2 (hpos s h)) (hk2 _ (hrad s (hpos s h)))
    · rw [hkb2 s (not_le.1 h)]
      simp only [f₂, Prod.smul_mk]
      exact smul_ne_zero (by norm_num) (clamp_ne_zero (hh'0 (h2s s (not_le.1 h).le)))

/-! ### The theorem -/

/-- **Local disjunction for `r = 2`**, from unknotting (U1) and Freudenthal injectivity in product
form. -/
theorem localDisjunction2 (hU : ZeemanU1Stmt) (hFr : FrInjProdStmt) (d : ℕ) :
    LocalDisjunction2Stmt d := by
  intro p q hW hdn hpd F₀ F₁ hF₀ hF₁ hPL hinj hG
  obtain ⟨G, hGc, hGY, hGb⟩ := hG
  obtain ⟨c, rfl⟩ : ∃ c, d = p + c := ⟨d - p, by omega⟩
  have hc : 3 ≤ c := by omega
  have hqc : q + 3 ≤ 2 * c := by unfold WhitneyRange2 at hW; omega
  obtain ⟨ch⟩ := exists_chart hU hc hF₀ hPL hinj
  -- the boundary of `[-1,1]^q` misses `F₀`: `(x, s)` is on the boundary sphere
  have hbdisj : ∀ s ∈ CubeBd q, ∀ x ∈ Cube p, F₀ x ≠ F₁ s := by
    intro s hs x hx
    have hxs : (x, s) ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, mem_sphere_zero_iff_norm.1 hs]
      exact max_eq_right (mem_closedBall_zero_iff.1 hx)
    have := hGY (sphere_subset_closedBall hxs)
    rw [hGb hxs] at this
    exact this.2.2
  set k := ch.model F₁
  have hk : ContinuousOn k (Cube q) := Chart.continuousOn_model hF₁
  have hk2 : ∀ s ∈ CubeBd q, (k s).2 ≠ 0 := fun s hs =>
    Chart.snd_model_ne_zero hF₁ (sphere_subset_closedBall hs) fun x hx => hbdisj s hs x hx
  have hg : ∀ s ∈ Cube q, s ∉ CubeBd q → ‖(k s).1‖ < 1 := fun s hs hsb =>
    Chart.norm_fst_model_lt_one hF₁ hs hsb
  -- step 1: the 2-point difference in the chart
  set E0 : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) := fun z => ch.diff (G z)
  have hE0c : ContinuousOn E0 (closedBall 0 1) := ch.continuousOn_diff.comp hGc hGY
  have hE0Z : MapsTo E0 (closedBall 0 1) {0}ᶜ := fun z hz => ch.diff_ne_zero (hGY hz)
  have hE0b : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1,
      E0 z = ((k z.2).1 - z.1, (k z.2).2) := by
    intro z hz
    have hx : z.1 ∈ Cube p := by
      have := mem_sphere_zero_iff_norm.1 hz
      rw [Prod.norm_def] at this
      exact mem_closedBall_zero_iff.2 (this ▸ le_max_left _ _)
    simp only [E0]
    rw [hGb hz]
    exact ch.diff_pair hx z.2
  -- step 2: the shear on the boundary, from `(g s − x, h s)` to `(−x, h s)`
  set B : ℝ → (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun σ z => ((1 - σ) • (k z.2).1 - z.1, (k z.2).2)
  have hsph : ∀ z ∈ sphere (0 : (Fin p → ℝ) × (Fin q → ℝ)) 1, z.2 ∈ Cube q := by
    intro z hz
    have := mem_sphere_zero_iff_norm.1 hz
    rw [Prod.norm_def] at this
    exact mem_closedBall_zero_iff.2 (this ▸ le_max_right _ _)
  have hBc : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => B w.1 w.2)
      (Icc 0 1 ×ˢ sphere 0 1) := by
    have hk' : ContinuousOn (fun w : ℝ × ((Fin p → ℝ) × (Fin q → ℝ)) => k w.2.2)
        (Icc 0 1 ×ˢ sphere 0 1) :=
      hk.comp (continuous_snd.comp continuous_snd).continuousOn fun w hw => hsph _ hw.2
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn hk')
    exact ((continuous_const.sub continuous_fst).continuousOn.smul
      (continuous_fst.comp_continuousOn hk')).sub
      (continuous_fst.comp continuous_snd).continuousOn
  have hBZ : ∀ σ ∈ Icc (0 : ℝ) 1, MapsTo (B σ) (sphere 0 1) {0}ᶜ := by
    intro σ hσ z hz
    have hσ' : 1 - σ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    exact shear_ne_zero (c := c) hσ' hg (x := z.1) (s := z.2) hz (hk2 z.2)
  have hB0 : EqOn (B 0) E0 (sphere 0 1) := fun z hz => by
    rw [hE0b z hz]
    simp [B]
  obtain ⟨E', hE'c, hE'Z, -, hE'b⟩ := exists_hep_ball hE0c hE0Z hBc hBZ hB0
  -- step 3: desuspend
  have hE1 : EqOn (E' 1) (prodMap fun s => (k s).2) (sphere 0 1) := fun z hz => by
    rw [hE'b 1 ⟨zero_le_one, le_rfl⟩ hz]
    simp [B, prodMap]
  obtain ⟨h', hh'c, hh'Z, hh'b⟩ := hFr p q c hc hqc (fun s => (k s).2)
    (continuous_snd.comp_continuousOn hk) hk2
    ⟨E' 1, hE'c.comp (f := fun z : (Fin p → ℝ) × (Fin q → ℝ) => ((1 : ℝ), z))
      (s := closedBall 0 1) (Continuous.continuousOn (by fun_prop))
      (fun z hz => ⟨⟨zero_le_one, le_rfl⟩, hz⟩), hE'Z 1 ⟨zero_le_one, le_rfl⟩, hE1⟩
  -- step 4: the proper extension and back to the cube
  obtain ⟨kb, hkbc, hkbm, hkbb, hkbk, hkb2⟩ := exists_proper_extension hk
    (fun s hs => Chart.norm_model_le hF₁ hs) (fun s hs => Chart.norm_model_eq_one_iff hF₁ hs)
    hk2 hh'c hh'Z hh'b
  have hkbm' : ∀ s ∈ Cube q, kb s ∈ closedBall (0 : (Fin p → ℝ) × (Fin c → ℝ)) 1 :=
    fun s hs => mem_closedBall_zero_iff.2 (hkbm s hs)
  refine ⟨fun s => ch.back (kb s), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ch.continuousOn_back.comp hkbc hkbm'
  · exact fun s hs => Chart.back_mem_cube (hkbm' s hs)
  · intro s hs
    rw [Chart.back_mem_cubeBd_iff (hkbm' s hs)]
    exact hkbb s hs
  · intro s hs
    simp only
    rw [hkbk hs]
    exact Chart.back_model hF₁ (sphere_subset_closedBall hs)
  · intro x hx s hs
    exact Chart.F₀_ne_back hx (hkbm' s hs) (hkb2 s hs)

end R2

end TopComb.MW
