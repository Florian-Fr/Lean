module

public import TopComb.MW.R2.Freudenthal
public import TopComb.MW.PLB.Statements
public import TopComb.MW.R2.Split

@[expose] public section

/-!
# Flattening the cube model, and Freudenthal injectivity transported

The product form of Freudenthal injectivity (`TopComb.MW.R2.frInjProdStmt`) is stated for the cubes
`[-1,1]^p × [-1,1]^q` of `(Fin p → ℝ) × (Fin q → ℝ)`. The configurations of L4 live in products of
products of cubes, e.g. `∏ᵢ [-1,1]^{mᵢ}`. All these are sup-normed, so they are isometric to a
single `Fin N → ℝ` by flattening the coordinates:

* `TopComb.MW.L4.flatIso β : (∏ᵢ ℝ^{βᵢ}) ≃ₗᵢ ℝ^{Σ βᵢ}`;
* `TopComb.MW.L4.appendIso p c : ℝ^p × ℝ^c ≃ₗᵢ ℝ^{p+c}`.

`TopComb.MW.L4.frInj_transport` is Freudenthal injectivity in the product form for any normed spaces
`X`, `Y` isometric to cube models and any `W` linearly isomorphic to `ℝ^c`.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

open TopComb.MW.R2 (append split)

/-! ### Flattening -/

/-- Flattening `∏ᵢ ℝ^{βᵢ} ≅ ℝ^{Σ βᵢ}`, as a linear equivalence. -/
def flatL {q : ℕ} (β : Fin q → ℕ) : ((i : Fin q) → Fin (β i) → ℝ) ≃ₗ[ℝ] (Fin (∑ i, β i) → ℝ) where
  toFun y k := y (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  invFun z i j := z (finSigmaFinEquiv ⟨i, j⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    funext i j
    change y (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = y i j
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    funext k
    simp

theorem flatL_apply {q : ℕ} (β : Fin q → ℕ) (y : (i : Fin q) → Fin (β i) → ℝ)
    (k : Fin (∑ i, β i)) :
    flatL β y k = y (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := rfl

theorem norm_flatL {q : ℕ} (β : Fin q → ℕ) (y : (i : Fin q) → Fin (β i) → ℝ) :
    ‖flatL β y‖ = ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    rw [flatL_apply]
    exact (norm_le_pi_norm (y (finSigmaFinEquiv.symm k).1) _).trans (norm_le_pi_norm y _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have := norm_le_pi_norm (flatL β y) (finSigmaFinEquiv ⟨i, j⟩)
    rw [flatL_apply, Equiv.symm_apply_apply] at this
    exact this

/-- Flattening, as a linear isometry equivalence (sup norms). -/
def flatIso {q : ℕ} (β : Fin q → ℕ) : ((i : Fin q) → Fin (β i) → ℝ) ≃ₗᵢ[ℝ] (Fin (∑ i, β i) → ℝ) :=
  { flatL β with norm_map' := norm_flatL β }

/-- `ℝ^p × ℝ^c ≅ ℝ^{p+c}`, as a linear equivalence. -/
def appendL (p c : ℕ) : ((Fin p → ℝ) × (Fin c → ℝ)) ≃ₗ[ℝ] (Fin (p + c) → ℝ) where
  toFun z := append z.1 z.2
  invFun := split
  map_add' z z' := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [append]
  map_smul' a z := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [append]
  left_inv z := R2.split_append z.1 z.2
  right_inv y := R2.append_split y

/-- `ℝ^p × ℝ^c ≅ ℝ^{p+c}`, as a linear isometry equivalence (sup norms). -/
def appendIso (p c : ℕ) : ((Fin p → ℝ) × (Fin c → ℝ)) ≃ₗᵢ[ℝ] (Fin (p + c) → ℝ) :=
  { appendL p c with
    norm_map' := fun z => by
      change ‖append z.1 z.2‖ = ‖z‖
      rw [R2.norm_append, Prod.norm_def] }

/-- Product of two linear isometry equivalences (max norms). -/
def prodIso {A B A' B' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [NormedAddCommGroup B']
    [NormedSpace ℝ B'] (e : A ≃ₗᵢ[ℝ] A') (f : B ≃ₗᵢ[ℝ] B') : (A × B) ≃ₗᵢ[ℝ] (A' × B') :=
  { e.toLinearEquiv.prodCongr f.toLinearEquiv with
    norm_map' := fun z => by
      change ‖(e z.1, f z.2)‖ = ‖z‖
      rw [Prod.norm_def, Prod.norm_def, e.norm_map, f.norm_map] }

/-! ### Freudenthal injectivity, transported -/

section Transport

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Freudenthal injectivity in product form, transported** to normed spaces `X ≅ ℝ^p`,
`Y ≅ ℝ^q` (isometrically, sup norms) and `W ≅ ℝ^c` (linearly). -/
theorem frInj_transport {p q c : ℕ} (eX : X ≃ₗᵢ[ℝ] (Fin p → ℝ)) (eY : Y ≃ₗᵢ[ℝ] (Fin q → ℝ))
    (eW : W ≃L[ℝ] (Fin c → ℝ)) (hc : 3 ≤ c) (hqc : q + 3 ≤ 2 * c) {h : Y → W}
    (hh : ContinuousOn h (closedBall 0 1)) (hh0 : ∀ y ∈ sphere (0 : Y) 1, h y ≠ 0)
    {E : X × Y → X × W} (hE : ContinuousOn E (closedBall 0 1))
    (hE0 : MapsTo E (closedBall 0 1) {0}ᶜ)
    (hEb : ∀ z ∈ sphere (0 : X × Y) 1, E z = (-z.1, h z.2)) :
    ∃ h' : Y → W, ContinuousOn h' (closedBall 0 1) ∧ MapsTo h' (closedBall 0 1) {0}ᶜ ∧
      EqOn h' h (sphere 0 1) := by
  -- the model maps
  let φ : (Fin p → ℝ) × (Fin q → ℝ) → X × Y := fun z => (eX.symm z.1, eY.symm z.2)
  have hφn : ∀ z, ‖φ z‖ = ‖z‖ := fun z => by
    simp only [φ, Prod.norm_def, LinearIsometryEquiv.norm_map]
  have hφc : Continuous φ :=
    (eX.symm.continuous.comp continuous_fst).prodMk (eY.symm.continuous.comp continuous_snd)
  have hφb : MapsTo φ (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff, hφn]
    exact mem_closedBall_zero_iff.1 hz
  have hφs : MapsTo φ (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm, hφn]
    exact mem_sphere_zero_iff_norm.1 hz
  have hYb : ∀ y : Fin q → ℝ, y ∈ R2.Cube q → eY.symm y ∈ closedBall (0 : Y) 1 := fun y hy => by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hy
  have hYs : ∀ y : Fin q → ℝ, y ∈ R2.CubeBd q → eY.symm y ∈ sphere (0 : Y) 1 := fun y hy => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 hy
  let h₀ : (Fin q → ℝ) → Fin c → ℝ := fun y => eW (h (eY.symm y))
  let E₀ : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ) :=
    fun z => (eX (E (φ z)).1, eW (E (φ z)).2)
  have hh₀c : ContinuousOn h₀ (R2.Cube q) :=
    eW.continuous.comp_continuousOn (hh.comp eY.symm.continuous.continuousOn hYb)
  have hh₀0 : ∀ y ∈ R2.CubeBd q, h₀ y ≠ 0 := fun y hy h0 =>
    hh0 _ (hYs y hy) ((eW.map_eq_zero_iff).1 h0)
  have hEφ : ContinuousOn (fun z => E (φ z)) (closedBall 0 1) := hE.comp hφc.continuousOn hφb
  have hE₀c : ContinuousOn E₀ (closedBall 0 1) :=
    (eX.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hEφ)).prodMk
      (eW.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hEφ))
  have hE₀0 : MapsTo E₀ (closedBall 0 1) {0}ᶜ := fun z hz h0 => by
    have h1 : eX (E (φ z)).1 = 0 := congrArg Prod.fst h0
    have h2 : eW (E (φ z)).2 = 0 := congrArg Prod.snd h0
    rw [LinearIsometryEquiv.map_eq_zero_iff] at h1
    rw [ContinuousLinearEquiv.map_eq_zero_iff] at h2
    exact hE0 (hφb hz) (Prod.ext h1 h2)
  have hE₀b : EqOn E₀ (R2.prodMap h₀) (sphere 0 1) := fun z hz => by
    simp only [E₀, hEb _ (hφs hz), R2.prodMap, h₀, φ, map_neg, LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨h₀', hc1, hc2, hc3⟩ := R2.frInjProdStmt p q c hc hqc h₀ hh₀c hh₀0 ⟨E₀, hE₀c, hE₀0, hE₀b⟩
  have hYb' : MapsTo eY (closedBall (0 : Y) 1) (R2.Cube q) := fun y hy => by
    rw [R2.Cube, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hy
  refine ⟨fun y => eW.symm (h₀' (eY y)), ?_, fun y hy h0 => ?_, fun y hy => ?_⟩
  · exact eW.symm.continuous.comp_continuousOn (hc1.comp eY.continuous.continuousOn hYb')
  · have h0' : eW.symm (h₀' (eY y)) = 0 := h0
    rw [ContinuousLinearEquiv.map_eq_zero_iff] at h0'
    exact hc2 (hYb' hy) h0'
  · have hs : eY y ∈ R2.CubeBd q := by
      rw [R2.CubeBd, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.1 hy
    simp only
    rw [hc3 hs]
    simp [h₀]

end Transport

end TopComb.MW.L4
