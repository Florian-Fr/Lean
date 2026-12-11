module

public import TopComb.MW.L4.LinModel
public import TopComb.MW.R2.RealizationDiff

@[expose] public section

/-!
# Linear-model realization (`TopComb.MW.L4.FrOntoLinStmt`)

`TopComb.MW.L4.frOntoLinStmt : FrOntoLinStmt`, unconditionally (Freudenthal surjectivity in product
form is proved, `TopComb.MW.R2.frOntoProdStmt`).

## Proof

Put `k₀ = ρ⁻¹ (K₀ − z₀)`. In the coordinates of `TopComb.MW.L4.LinModel.diff`, the model
configuration is `(gY k₀ − x, perpB k₀)` (`diff_rpt`): the blockwise sheared form, in which
`gY k₀` only sees the `Y`-coordinates and `perpB k₀ ≠ 0` (the moving sheet misses `Y`).
1. After flattening (`flatIso`, `reindexIso`), the difference stage of `r = 2`
   (`TopComb.MW.R2.exists_agreeAlong_diff`, from `frOntoProdStmt`) gives a new block part `h₂ ≠ 0`,
   equal to `perpB k₀` on `∂`, and the agreement of `diff ∘ Θ` with `(gY k₀ − x, h₂)`.
2. `K₁ = z₀ + ρ k₁`, where `k₁` has the `Y`-coordinates of `k₀` and the block part `h₂`.
3. Back from differences to configurations: `TopComb.MW.L4.agreeAlong_of_diff` with the section
   `TopComb.MW.L4.LinModel.sec`.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

/-- Reindexing coordinates, as a linear isometry equivalence (sup norms). -/
def reindexIso {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) : (β → ℝ) ≃ₗᵢ[ℝ] (α → ℝ) :=
  { LinearEquiv.funCongrLeft ℝ ℝ e with
    norm_map' := fun f => by
      change ‖f ∘ e‖ = ‖f‖
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm f (e a)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_
        have := norm_le_pi_norm (f ∘ e) (e.symm b)
        simpa using this }

namespace LinModel

variable {q d : ℕ} {n : Fin q → ℕ} (L : LinModel q d n)

theorem continuous_ι (i : Fin q) : Continuous (L.ι i) := by
  refine continuous_pi fun j => ?_
  simp only [ι]
  split_ifs
  all_goals fun_prop

theorem perp_smul (a : ℝ) (y : Fin d → ℝ) : L.perp (a • y) = a • L.perp y := by
  funext j
  simp only [perp, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem fixed_mem {z₀ : Fin d → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (i : Fin q) {x : Fin (n i) → ℝ}
    (hx : ‖x‖ ≤ 1) : z₀ + ρ • L.ι i x ∈ closedBall z₀ ρ := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hρ, norm_ι]
  nlinarith

/-- Continuity of configurations of the model form. -/
theorem continuousOn_cons {A : Type*} [TopologicalSpace A] {S : Set A} (z₀ : Fin d → ℝ) (ρ : ℝ)
    {kk : A → Fin d → ℝ} {xx : A → CubeSp n} (hk : ContinuousOn kk S) (hx : Continuous xx) :
    ContinuousOn (fun a => (Fin.cons (kk a) (fun i => z₀ + ρ • L.ι i (xx a i)) :
      Fin (q + 1) → Fin d → ℝ)) S := by
  refine continuousOn_pi.2 fun k => ?_
  induction k using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hk
  | succ i =>
    simp only [Fin.cons_succ]
    have h1 : Continuous fun a => L.ι i (xx a i) := (L.continuous_ι i).comp ((continuous_apply i).comp hx)
    exact (continuous_const.add ((continuous_const : Continuous fun _ : A => ρ).smul h1)).continuousOn

end LinModel

open LinModel in
/-- **Linear-model realization** (C9a). -/
theorem frOntoLinStmt : FrOntoLinStmt := by
  intro q d nm n L z₀ ρ hρ hDc hcL hW K₀ hK₀c hK₀m hK₀i hK₀Y Θ hΘc hΘm hΘb
  set cL := (Finset.univ.filter fun j => L.blk j ≠ none).card with hcLdef
  -- coordinates
  let eB : Fin cL ≃ L.Bk := (Fintype.equivFinOfCardEq (Fintype.card_subtype _)).symm
  let eW : (L.Bk → ℝ) ≃ₗᵢ[ℝ] (Fin cL → ℝ) := reindexIso eB
  let eX : CubeSp n ≃ₗᵢ[ℝ] (Fin (∑ i, n i) → ℝ) := flatIso n
  let eV := prodIso eX eW
  let τ : (Fin nm → ℝ) × CubeSp n → (Fin (∑ i, n i) → ℝ) × (Fin nm → ℝ) :=
    fun z => (eX z.2, z.1)
  let τ' : (Fin (∑ i, n i) → ℝ) × (Fin nm → ℝ) → (Fin nm → ℝ) × CubeSp n :=
    fun z => (z.2, eX.symm z.1)
  have hτn : ∀ z, ‖τ z‖ = ‖z‖ := fun z => by
    simp only [τ, Prod.norm_def, LinearIsometryEquiv.norm_map]; exact max_comm _ _
  have hτ'n : ∀ z, ‖τ' z‖ = ‖z‖ := fun z => by
    simp only [τ', Prod.norm_def, LinearIsometryEquiv.norm_map]; exact max_comm _ _
  have hτc : Continuous τ := (eX.continuous.comp continuous_snd).prodMk continuous_fst
  have hτ'c : Continuous τ' := continuous_snd.prodMk (eX.symm.continuous.comp continuous_fst)
  have hτb : MapsTo τ (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hτn]; exact mem_closedBall_zero_iff.1 hz
  have hτs : MapsTo τ (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, hτn]; exact mem_sphere_zero_iff_norm.1 hz
  have hτ'b : MapsTo τ' (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hτ'n]; exact mem_closedBall_zero_iff.1 hz
  have hτ's : MapsTo τ' (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, hτ'n]; exact mem_sphere_zero_iff_norm.1 hz
  have hττ : ∀ z, τ' (τ z) = z := fun z => by simp [τ, τ']
  have hρ0 : ρ ≠ 0 := hρ.ne'
  -- the normalized moving map
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : (Fin nm → ℝ) → Fin d → ℝ, ∀ s, k₀ s = ρ⁻¹ • (K₀ s - z₀) :=
    ⟨_, fun _ => rfl⟩
  have hk₀c : ContinuousOn k₀ (R2.Cube nm) :=
    ((by fun_prop : Continuous fun y : Fin d → ℝ => ρ⁻¹ • (y - z₀)).comp_continuousOn hK₀c).congr
      fun s _ => hk₀ s
  have hk₀le : ∀ s ∈ R2.Cube nm, ‖k₀ s‖ ≤ 1 := fun s hs => by
    have := hK₀m hs
    rw [mem_closedBall, dist_eq_norm] at this
    rw [hk₀, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_le_iff₀ hρ, mul_one]
    exact this
  have hk₀lt : ∀ s ∈ R2.Cube nm, s ∉ R2.CubeBd nm → ‖k₀ s‖ < 1 := fun s hs hsb => by
    have h1 := hK₀m hs
    have h2 : K₀ s ∉ sphere z₀ ρ := fun h => hsb (hK₀i s hs h)
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_sphere, dist_eq_norm] at h2
    rw [hk₀, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_lt_iff₀ hρ, mul_one]
    exact lt_of_le_of_ne h1 h2
  have hK₀k : ∀ s, K₀ s = z₀ + ρ • k₀ s := fun s => by
    rw [hk₀, smul_smul, mul_inv_cancel₀ hρ0, one_smul, add_sub_cancel]
  -- step 1: the difference stage
  obtain ⟨g', hg'⟩ : ∃ g' : (Fin nm → ℝ) → Fin (∑ i, n i) → ℝ, ∀ s, g' s = eX (L.gY (k₀ s)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : (Fin nm → ℝ) → Fin cL → ℝ, ∀ s, h' s = eW (L.perpB (k₀ s)) :=
    ⟨_, fun _ => rfl⟩
  have hgY : Continuous (L.gY : (Fin d → ℝ) → CubeSp n) := by
    refine continuous_pi fun i => continuous_pi fun e => ?_
    simp only [gY, Pi.sub_apply, perp]
    split_ifs
    all_goals fun_prop
  have hpB : Continuous (L.perpB : (Fin d → ℝ) → L.Bk → ℝ) :=
    continuous_pi fun jb => continuous_apply _
  have hg'c : ContinuousOn g' (R2.Cube nm) :=
    ((eX.continuous.comp hgY).comp_continuousOn hk₀c).congr fun s _ => hg' s
  have hh'c : ContinuousOn h' (R2.Cube nm) :=
    ((eW.continuous.comp hpB).comp_continuousOn hk₀c).congr fun s _ => hh' s
  have hh'0 : MapsTo h' (R2.Cube nm) {0}ᶜ := fun s hs h0 => by
    have h0' : eW (L.perpB (k₀ s)) = 0 := (hh' s).symm.trans h0
    rw [LinearIsometryEquiv.map_eq_zero_iff] at h0'
    refine (L.perpB_ne_zero_iff (k₀ s)).2 ?_ h0'
    rw [hk₀, L.perp_smul]
    exact smul_ne_zero (inv_ne_zero hρ0) (hK₀Y s hs)
  have hg'1 : ∀ s ∈ R2.Cube nm, s ∉ R2.CubeBd nm → ‖g' s‖ < 1 := fun s hs hsb => by
    rw [hg', LinearIsometryEquiv.norm_map]
    exact (L.norm_gY_le _).trans_lt (hk₀lt s hs hsb)
  have hh'1 : ∀ s ∈ R2.CubeBd nm, ‖h' s‖ ≤ 1 := fun s hs => by
    rw [hh', LinearIsometryEquiv.norm_map]
    exact (L.norm_perpB_le _).trans (hk₀le s (sphere_subset_closedBall hs))
  obtain ⟨Θ₀, hΘ₀⟩ : ∃ Θ₀ : (Fin (∑ i, n i) → ℝ) × (Fin nm → ℝ) →
      (Fin (∑ i, n i) → ℝ) × (Fin cL → ℝ), ∀ z, Θ₀ z = eV (L.diff ρ (Θ (τ' z))) :=
    ⟨_, fun _ => rfl⟩
  have hΘ₀c : ContinuousOn Θ₀ (closedBall 0 1) :=
    ((eV.continuous.comp (L.diffL ρ).continuous).comp_continuousOn
      (hΘc.comp hτ'c.continuousOn hτ'b)).congr fun z _ => hΘ₀ z
  have hΘ₀Z : MapsTo Θ₀ (closedBall 0 1) {0}ᶜ := fun z hz h0 => by
    rw [hΘ₀] at h0
    have h0' : eV (L.diff ρ (Θ (τ' z))) = 0 := h0
    rw [LinearIsometryEquiv.map_eq_zero_iff] at h0'
    exact ((L.mem_offDiag_iff hρ0).1 (hΘm (hτ'b hz))).2 h0'
  have hΘ₀b : ∀ z ∈ sphere (0 : (Fin (∑ i, n i) → ℝ) × (Fin nm → ℝ)) 1,
      Θ₀ z = (g' z.2 - z.1, h' z.2) := fun z hz => by
    rw [hΘ₀, hΘb (hτ's hz)]
    simp only [τ', L.diff_rpt hρ0, hg', hh', hk₀]
    simp [eV, prodIso]
  obtain ⟨h₂, hh₂c, hh₂0, hh₂b, hh₂le, hh₂lt, hagD⟩ := R2.exists_agreeAlong_diff
    R2.frOntoProdStmt hcL hW hg'c hh'c hh'0 hg'1 hh'1
    hΘ₀c hΘ₀Z hΘ₀b
  -- step 2: the new moving map
  obtain ⟨hb₂, hhb₂⟩ : ∃ hb₂ : (Fin nm → ℝ) → L.Bk → ℝ, ∀ s, hb₂ s = eW.symm (h₂ s) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : (Fin nm → ℝ) → Fin d → ℝ, ∀ s j,
      k₁ s j = if h : L.blk j = none then k₀ s j else hb₂ s ⟨j, h⟩ := ⟨_, fun _ _ => rfl⟩
  have hk₁Y : ∀ s j, L.blk j = none → k₁ s j = k₀ s j := fun s j hj => by simp [hk₁, hj]
  have hk₁B : ∀ s, L.perpB (k₁ s) = hb₂ s := fun s => by
    funext jb
    simp [perpB, hk₁, jb.2]
  have hk₁c : ContinuousOn k₁ (R2.Cube nm) := by
    refine continuousOn_pi.2 fun j => ?_
    have hb₂c : ContinuousOn hb₂ (R2.Cube nm) :=
      (eW.symm.continuous.comp_continuousOn hh₂c).congr fun s _ => hhb₂ s
    by_cases hj : L.blk j = none
    · exact ((continuous_apply j).comp_continuousOn hk₀c).congr fun s _ => by simp [hk₁, hj]
    · exact ((continuous_apply (⟨j, hj⟩ : L.Bk)).comp_continuousOn hb₂c).congr
        fun s _ => by simp [hk₁, hj]
  have hk₁le : ∀ s ∈ R2.Cube nm, ‖k₁ s‖ ≤ max ‖k₀ s‖ ‖h₂ s‖ := fun s _ => by
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun j => ?_
    rw [hk₁]
    split_ifs with hj
    · exact (norm_le_pi_norm _ j).trans (le_max_left _ _)
    · refine ((norm_le_pi_norm (hb₂ s) _).trans (le_of_eq ?_)).trans (le_max_right _ _)
      rw [hhb₂, LinearIsometryEquiv.norm_map]
  have hk₁bd : ∀ s ∈ R2.CubeBd nm, k₁ s = k₀ s := fun s hs => by
    have e1 : hb₂ s = L.perpB (k₀ s) := by
      rw [hhb₂, hh₂b hs, hh', LinearIsometryEquiv.symm_apply_apply]
    funext j
    rw [hk₁]
    split_ifs with hj
    · rfl
    · rw [e1]; rfl
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : (Fin nm → ℝ) → Fin d → ℝ, ∀ s, K₁ s = z₀ + ρ • k₁ s :=
    ⟨_, fun _ => rfl⟩
  have hK₁k : ∀ s, ρ⁻¹ • (K₁ s - z₀) = k₁ s := fun s => by
    rw [hK₁, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ0, one_smul]
  have hK₁c : ContinuousOn K₁ (R2.Cube nm) :=
    ((by fun_prop : Continuous fun y : Fin d → ℝ => z₀ + ρ • y).comp_continuousOn hk₁c).congr
      fun s _ => hK₁ s
  have hk₁le1 : ∀ s ∈ R2.Cube nm, ‖k₁ s‖ ≤ 1 := fun s hs =>
    (hk₁le s hs).trans (max_le (hk₀le s hs) (hh₂le s hs))
  have hk₁lt : ∀ s ∈ R2.Cube nm, s ∉ R2.CubeBd nm → ‖k₁ s‖ < 1 := fun s hs hsb =>
    (hk₁le s hs).trans_lt (max_lt (hk₀lt s hs hsb) (hh₂lt s hs hsb))
  have hK₁m : MapsTo K₁ (R2.Cube nm) (closedBall z₀ ρ) := fun s hs => by
    rw [hK₁, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ]
    nlinarith [hk₁le1 s hs]
  have hK₁i : ∀ s ∈ R2.Cube nm, K₁ s ∈ sphere z₀ ρ → s ∈ R2.CubeBd nm := fun s hs h => by
    by_contra hsb
    rw [hK₁, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ] at h
    nlinarith [hk₁lt s hs hsb]
  have hK₁b : EqOn K₁ K₀ (R2.CubeBd nm) := fun s hs => by
    rw [hK₁, hK₀k, hk₁bd s hs]
  have hK₁Y : ∀ s ∈ R2.Cube nm, L.perp (K₁ s - z₀) ≠ 0 := fun s hs h0 => by
    rw [hK₁, add_sub_cancel_left, L.perp_smul] at h0
    have h1 : L.perp (k₁ s) = 0 := (smul_eq_zero.1 h0).resolve_left hρ0
    have h2 : L.perpB (k₁ s) = 0 := by
      by_contra hne
      exact (L.perpB_ne_zero_iff _).1 hne h1
    rw [hk₁B, hhb₂, LinearIsometryEquiv.map_eq_zero_iff] at h2
    exact hh₂0 hs h2
  refine ⟨K₁, hK₁c, hK₁m, hK₁i, hK₁b, hK₁Y, ?_⟩
  -- step 3: back to configurations
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ → (Fin nm → ℝ) → Fin d → ℝ,
      ∀ t s, Kt t s = (1 - t) • K₀ s + t • K₁ s := ⟨_, fun _ _ => rfl⟩
  have hKtk : ∀ t s, ρ⁻¹ • (Kt t s - z₀) = (1 - t) • k₀ s + t • k₁ s := fun t s => by
    rw [hKt, hK₀k, hK₁, show (1 - t) • (z₀ + ρ • k₀ s) + t • (z₀ + ρ • k₁ s) - z₀ =
      ρ • ((1 - t) • k₀ s + t • k₁ s) by module, smul_smul, inv_mul_cancel₀ hρ0, one_smul]
  have hgYt : ∀ t s, L.gY (ρ⁻¹ • (Kt t s - z₀)) = L.gY (k₀ s) := fun t s => by
    rw [hKtk]
    refine L.gY_eq_of_perp fun j hj => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk₁Y s j hj]
    ring
  have hpBt : ∀ t s, L.perpB (ρ⁻¹ • (Kt t s - z₀)) =
      (1 - t) • L.perpB (k₀ s) + t • hb₂ s := fun t s => by
    rw [hKtk, ← hk₁B]
    rfl
  have hCube : closedBall z₀ ρ ⊆ Cube d := hDc
  have hKtm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ R2.Cube nm, Kt t s ∈ closedBall z₀ ρ := fun t ht s hs => by
    rw [hKt]
    exact (convex_closedBall z₀ ρ) (hK₀m hs) (hK₁m hs) (by linarith [ht.2]) ht.1 (by ring)
  have hball : ∀ z ∈ closedBall (0 : (Fin nm → ℝ) × CubeSp n) 1,
      z.1 ∈ R2.Cube nm ∧ ‖z.2‖ ≤ 1 := fun z hz => by
    have := mem_closedBall_zero_iff.1 hz
    rw [Prod.norm_def] at this
    exact ⟨mem_closedBall_zero_iff.2 ((le_max_left _ _).trans this),
      (le_max_right _ _).trans this⟩
  have hfix : ∀ z ∈ closedBall (0 : (Fin nm → ℝ) × CubeSp n) 1, ∀ i : Fin q,
      z₀ + ρ • L.ι i (z.2 i) ∈ Cube d := fun z hz i =>
    hCube (L.fixed_mem hρ i ((norm_le_pi_norm z.2 i).trans (hball z hz).2))
  have hcube_rpt : ∀ {K : (Fin nm → ℝ) → Fin d → ℝ}, ∀ z ∈ closedBall (0 : (Fin nm → ℝ) × CubeSp n) 1,
      K z.1 ∈ closedBall z₀ ρ → ∀ k, L.rpt z₀ ρ K z k ∈ Cube d := fun z hz hK k => by
    induction k using Fin.cases with
    | zero => exact hCube hK
    | succ i => exact hfix z hz i
  have hKconv : Convex ℝ {y : Fin (q + 1) → Fin d → ℝ | ∀ k, y k ∈ Cube d} :=
    fun y hy y' hy' a b ha hb hab k =>
      (convex_closedBall (0 : Fin d → ℝ) 1) (hy k) (hy' k) ha hb hab
  refine agreeAlong_of_diff hKconv (L.diffL ρ) (fun y => L.mem_offDiag_iff hρ0)
    (L.continuous_sec z₀ ρ).continuousOn
    (fun w hw => (L.mem_offDiag_iff hρ0).2 ⟨fun k => hCube (L.sec_mem hρ z₀ w k), by
      rw [L.diff_sec hρ0]; exact smul_ne_zero (L.μ'_pos w).ne' hw⟩)
    (fun w _ => ⟨L.μ' w, L.μ'_pos w, L.diff_sec hρ0 z₀ w⟩)
    (γ := fun t => L.rpt z₀ ρ (fun s => (1 - t) • K₀ s + t • K₁ s))
    hΘm ?_ hΘc ?_ ?_ ?_ ?_ ?_ ?_
  · -- `rpt K₁` maps the ball off the diagonal
    intro z hz
    refine (L.mem_offDiag_iff hρ0).2 ⟨hcube_rpt z hz (hK₁m (hball z hz).1), ?_⟩
    rw [L.diff_rpt hρ0, hK₁k]
    intro h0
    have := congrArg Prod.snd h0
    simp only [Prod.snd_zero, hk₁B, hhb₂, LinearIsometryEquiv.map_eq_zero_iff] at this
    exact hh₂0 (hball z hz).1 this
  · exact L.continuousOn_cons z₀ ρ (hK₁c.comp continuous_fst.continuousOn fun z hz =>
      (hball z hz).1) continuous_snd
  · have hKtc : ContinuousOn (fun p : ℝ × ((Fin nm → ℝ) × CubeSp n) =>
        (1 - p.1) • K₀ p.2.1 + p.1 • K₁ p.2.1) (Icc 0 1 ×ˢ sphere 0 1) := by
      have h1 : ContinuousOn (fun p : ℝ × ((Fin nm → ℝ) × CubeSp n) => K₀ p.2.1)
          (Icc 0 1 ×ˢ sphere 0 1) :=
        hK₀c.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp =>
          (hball _ (sphere_subset_closedBall hp.2)).1
      have h2 : ContinuousOn (fun p : ℝ × ((Fin nm → ℝ) × CubeSp n) => K₁ p.2.1)
          (Icc 0 1 ×ˢ sphere 0 1) :=
        hK₁c.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp =>
          (hball _ (sphere_subset_closedBall hp.2)).1
      exact ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
        (continuous_fst.continuousOn.smul h2)
    exact L.continuousOn_cons z₀ ρ hKtc (continuous_snd.comp continuous_snd)
  · -- the boundary homotopy stays off the diagonal
    intro t ht z hz
    have hz' := hball z (sphere_subset_closedBall hz)
    by_cases hsb : z.1 ∈ R2.CubeBd nm
    · have : (fun s => (1 - t) • K₀ s + t • K₁ s) z.1 = K₀ z.1 := by
        simp only [hK₁b hsb, ← add_smul, sub_add_cancel, one_smul]
      have e : L.rpt z₀ ρ (fun s => (1 - t) • K₀ s + t • K₁ s) z = L.rpt z₀ ρ K₀ z := by
        simp only [rpt, this]
      rw [e, ← hΘb hz]
      exact hΘm (sphere_subset_closedBall hz)
    · have hx1 : ‖z.2‖ = 1 := by
        have := mem_sphere_zero_iff_norm.1 hz
        rw [Prod.norm_def] at this
        have h1 : ‖z.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz'.1)
          fun h => hsb (mem_sphere_zero_iff_norm.2 h)
        rcases le_total ‖z.1‖ ‖z.2‖ with h | h
        · rwa [max_eq_right h] at this
        · rw [max_eq_left h] at this; linarith
      refine (L.mem_offDiag_iff hρ0).2 ⟨hcube_rpt z (sphere_subset_closedBall hz)
        (by simpa [hKt] using hKtm t ht z.1 hz'.1), ?_⟩
      rw [L.diff_rpt hρ0]
      intro h0
      have h1 := congrArg Prod.fst h0
      simp only [Prod.fst_zero, sub_eq_zero] at h1
      have h2 := hgYt t z.1
      simp only [hKt] at h2
      rw [h2] at h1
      have := (L.norm_gY_le (k₀ z.1)).trans_lt (hk₀lt z.1 hz'.1 hsb)
      rw [h1, hx1] at this
      exact lt_irrefl _ this
  · intro z hz
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact (hΘb hz).symm
  · intro z hz
    simp only [sub_self, zero_smul, one_smul, zero_add]
  · -- the agreement of differences, from step 1
    have hmap : MapsTo eV.symm ({0}ᶜ : Set ((Fin (∑ i, n i) → ℝ) × (Fin cL → ℝ)))
        ({0}ᶜ : Set (CubeSp n × (L.Bk → ℝ))) := fun w hw h0 => by
      have h0' : eV.symm w = 0 := h0
      rw [LinearIsometryEquiv.map_eq_zero_iff] at h0'
      exact hw h0'
    have h1 := (R2.AgreeAlong.map eV.symm.continuous.continuousOn hmap hagD).comp_right
      hτc hτb hτs
    refine h1.congr (fun z _ => ?_) (fun z hz => ?_) fun t ht z hz => ?_
    · simp only [Function.comp_apply, hΘ₀, hττ, LinearIsometryEquiv.symm_apply_apply]
      rfl
    · obtain ⟨s, x⟩ := z
      simp only [Function.comp_apply, τ]
      rw [L.diffL_apply, L.diff_rpt hρ0, hK₁k, hk₁B, L.gY_eq_of_perp (hk₁Y s)]
      apply eV.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      change _ = (eX (L.gY (k₀ s) - x), eW (hb₂ s))
      rw [map_sub, hhb₂, LinearIsometryEquiv.apply_symm_apply, ← hg']
    · obtain ⟨s, x⟩ := z
      simp only [Function.comp_apply, τ]
      rw [L.diffL_apply, L.diff_rpt hρ0, show (1 - t) • K₀ s + t • K₁ s = Kt t s from
        (hKt t s).symm, hgYt, hpBt]
      apply eV.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      change _ = (eX (L.gY (k₀ s) - x), eW ((1 - t) • L.perpB (k₀ s) + t • hb₂ s))
      rw [map_sub, map_add, map_smul, map_smul, hhb₂, LinearIsometryEquiv.apply_symm_apply, ← hg',
        ← hh']

end TopComb.MW.L4
