module

public import TopComb.Homotopy.Freudenthal.Radial
public import TopComb.Homotopy.Cube
public import TauCeti.Topology.Homotopy.Extension.Ball

@[expose] public section

/-!
# Freudenthal for the product suspension `prodMap`: desuspension (`FrInjProdStmt`)

For `h : V → W`, `TopComb.FrProd.prodMap p h : (Fin p → ℝ) × V → (Fin p → ℝ) × W` is
`(x, v) ↦ (−x, h v)` (sup norms; `TopComb.MW.R2.prodMap` for `V = ℝ^q`, `W = ℝ^c`). It is the
`p`-fold suspension of `h` (`TopComb.FrProd.susp`), up to the isometry
`(Fin (p+1) → ℝ) × V ≃ ℝ × ((Fin p → ℝ) × V)` (`TopComb.FrProd.peel`). By induction on `p`, the
one-step results of `TopComb.Homotopy.Freudenthal.Radial` give, for `dim V = a + 2`, `dim W = b + 1`
and `b ≥ 2`:

* `TopComb.FrProd.homotopic_prodMap`: `prodMap p` respects homotopy of the boundary maps;
* `TopComb.FrProd.homotopic_of_homotopic_prodMap` (`a + 1 ≤ 2b − 2`): injectivity;
* `TopComb.FrProd.exists_homotopic_prodMap` (`a + 1 ≤ 2b − 1`): surjectivity;
* `TopComb.FrProd.nullhomotopic_of_prodMap`: null after `prodMap p` implies null.

**Main result.** `TopComb.FrProd.frInjProd` is `TopComb.MW.R2.FrInjProdStmt` in the vocabulary of
the homotopy library (the desuspension step of local disjunction): for `c ≥ 3` and `q + 3 ≤ 2c`, if
`prodMap p h` on the boundary of the product cube extends over the cube into `ℝ^{p+c} − 0`, then `h`
on `∂[-1,1]^q` extends over `[-1,1]^q` into `ℝ^c − 0`. The cases `q = 0` (empty boundary) and
`q = 1` (a path) are direct.
-/

noncomputable section

namespace TopComb.FrProd

open Metric Set ContinuousMap Module TauCeti
open scoped unitInterval

/-! ### Transport along linear isometries -/

section Conj

variable {V₁ V₂ W₁ W₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- A linear isometry maps the unit sphere onto the unit sphere. -/
def sphereIso (e : V₁ ≃ₗᵢ[ℝ] V₂) : sphere (0 : V₁) 1 ≃ₜ sphere (0 : V₂) 1 :=
  e.toHomeomorph.subtype fun v => by simp

/-- A linear isometry maps `V − 0` onto `W − 0`. -/
def punctIso (e : W₁ ≃ₗᵢ[ℝ] W₂) : Punct W₁ ≃ₜ Punct W₂ :=
  e.toHomeomorph.subtype fun w => by simp

theorem Adm.conj (eV : V₁ ≃ₗᵢ[ℝ] V₂) (eW : W₁ ≃ₗᵢ[ℝ] W₂) {h₁ : V₁ → W₁} {h₂ : V₂ → W₂}
    (H : ∀ v, h₁ v = eW.symm (h₂ (eV v))) (hh : Adm h₂) : Adm h₁ where
  cont := by
    have : h₁ = eW.symm ∘ h₂ ∘ eV := funext H
    rw [this]
    exact eW.symm.continuous.comp_continuousOn
      (hh.cont.comp eV.continuous.continuousOn fun v hv => by simpa using hv)
  ne_zero v hv := by
    rw [H]
    simpa using hh.ne_zero (eV v) (by simpa using hv)

theorem bd_conj (eV : V₁ ≃ₗᵢ[ℝ] V₂) (eW : W₁ ≃ₗᵢ[ℝ] W₂) {h₁ : V₁ → W₁} {h₂ : V₂ → W₂}
    (H : ∀ v, h₁ v = eW.symm (h₂ (eV v))) (hh₁ : Adm h₁) (hh₂ : Adm h₂) :
    bd h₁ hh₁ = ((punctIso eW).symm : C(Punct W₂, Punct W₁)).comp
      ((bd h₂ hh₂).comp (sphereIso eV : C(sphere (0 : V₁) 1, sphere (0 : V₂) 1))) := by
  ext v
  exact H v

/-- Postcomposition with a homeomorphism reflects homotopy. -/
theorem homotopic_homeomorph_comp_iff {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] (e : Y ≃ₜ Y') {f g : C(X, Y)} :
    ((e : C(Y, Y')).comp f).Homotopic ((e : C(Y, Y')).comp g) ↔ f.Homotopic g := by
  refine ⟨fun h => ?_, fun h => (Homotopic.refl _).comp h⟩
  have h' := (Homotopic.refl (e.symm : C(Y', Y))).comp h
  rwa [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc, ← Homeomorph.coe_trans,
    Homeomorph.self_trans_symm, Homeomorph.coe_refl, ContinuousMap.id_comp,
    ContinuousMap.id_comp] at h'

theorem homotopic_conj_iff (eV : V₁ ≃ₗᵢ[ℝ] V₂) (eW : W₁ ≃ₗᵢ[ℝ] W₂)
    {f g : C(sphere (0 : V₂) 1, Punct W₂)} :
    (((punctIso eW).symm : C(Punct W₂, Punct W₁)).comp
        (f.comp (sphereIso eV : C(sphere (0 : V₁) 1, sphere (0 : V₂) 1)))).Homotopic
      (((punctIso eW).symm : C(Punct W₂, Punct W₁)).comp
        (g.comp (sphereIso eV : C(sphere (0 : V₁) 1, sphere (0 : V₂) 1)))) ↔
      f.Homotopic g := by
  rw [homotopic_homeomorph_comp_iff, homotopic_comp_homeomorph_iff]

end Conj

/-! ### The isometries `(Fin (p+1) → ℝ) × V ≃ ℝ × ((Fin p → ℝ) × V)` and `(Fin 0 → ℝ) × V ≃ V` -/

section Iso

theorem norm_fin_succ {p : ℕ} (x : Fin (p + 1) → ℝ) : ‖x‖ = max ‖x 0‖ ‖Fin.tail x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_max_left _ _
    · exact (norm_le_pi_norm (Fin.tail x) j).trans (le_max_right _ _)
  · exact max_le (norm_le_pi_norm x 0)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm x _)

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Peeling off the first coordinate: `(x, v) ↦ (x 0, (tail x, v))`. -/
def peel (p : ℕ) : ((Fin (p + 1) → ℝ) × V) ≃ₗᵢ[ℝ] ℝ × ((Fin p → ℝ) × V) where
  toFun z := (z.1 0, (Fin.tail z.1, z.2))
  invFun w := (Fin.cons w.1 w.2.1, w.2.2)
  map_add' z z' := rfl
  map_smul' c z := rfl
  left_inv z := by simp
  right_inv w := by simp
  norm_map' z := by
    change max ‖z.1 0‖ (max ‖Fin.tail z.1‖ ‖z.2‖) = max ‖z.1‖ ‖z.2‖
    rw [norm_fin_succ z.1, max_assoc]

/-- `(Fin 0 → ℝ) × V ≃ V`. -/
def zeroIso : ((Fin 0 → ℝ) × V) ≃ₗᵢ[ℝ] V where
  toFun z := z.2
  invFun v := (0, v)
  map_add' z z' := rfl
  map_smul' c z := rfl
  left_inv z := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv v := rfl
  norm_map' z := by
    change ‖z.2‖ = max ‖z.1‖ ‖z.2‖
    rw [Subsingleton.elim z.1 0, norm_zero, max_eq_right (norm_nonneg _)]

end Iso

/-! ### `prodMap` -/

section ProdMap

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The **product suspension** `prodMap p h : (x, v) ↦ (−x, h v)` (`TopComb.MW.R2.prodMap`). -/
def prodMap (p : ℕ) (h : V → W) : (Fin p → ℝ) × V → (Fin p → ℝ) × W := fun z => (-z.1, h z.2)

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem Adm.prodMap {h : V → W} (hh : Adm h) (p : ℕ) : Adm (prodMap p h) where
  cont := by
    refine ContinuousOn.prodMk continuous_fst.neg.continuousOn ?_
    exact hh.cont.comp continuous_snd.continuousOn fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      exact (norm_snd_le z).trans hz
  ne_zero z hz h0 := by
    have h1 : z.1 = 0 := by
      have := congrArg Prod.fst h0
      simpa only [FrProd.prodMap, Prod.fst_zero, neg_eq_zero] using this
    exact hh.ne_zero z.2 (norm_eq_one_of_fst_eq_zero hz h1) (congrArg Prod.snd h0)

theorem prodMap_zero (h : V → W) (z : (Fin 0 → ℝ) × V) :
    prodMap 0 h z = (zeroIso W).symm (h (zeroIso V z)) :=
  Prod.ext (Subsingleton.elim _ _) rfl

theorem prodMap_succ (p : ℕ) (h : V → W) (z : (Fin (p + 1) → ℝ) × V) :
    prodMap (p + 1) h z = (peel W p).symm (susp (prodMap p h) (peel V p z)) := by
  refine Prod.ext (funext fun i => ?_) rfl
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {a b : ℕ}

theorem finrank_prod_fin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℕ) : finrank ℝ ((Fin p → ℝ) × E) = p + finrank ℝ E := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]

/-- `prodMap p` respects homotopy of the boundary maps. -/
theorem homotopic_prodMap (hV : finrank ℝ V = a + 1) (hW : finrank ℝ W = b + 1) (p : ℕ)
    {h h' : V → W} (hh : Adm h) (hh' : Adm h') (H : (bd h hh).Homotopic (bd h' hh')) :
    (bd (prodMap p h) (hh.prodMap p)).Homotopic (bd (prodMap p h') (hh'.prodMap p)) := by
  induction p with
  | zero =>
    rw [bd_conj (zeroIso V) (zeroIso W) (prodMap_zero h) _ hh,
      bd_conj (zeroIso V) (zeroIso W) (prodMap_zero h') _ hh']
    exact (homotopic_conj_iff _ _).2 H
  | succ p ih =>
    rw [bd_conj (peel V p) (peel W p) (prodMap_succ p h) _ (hh.prodMap p).susp,
      bd_conj (peel V p) (peel W p) (prodMap_succ p h') _ (hh'.prodMap p).susp]
    refine (homotopic_conj_iff _ _).2 (homotopic_susp (a := p + a) (b := p + b) ?_ ?_ _ _ ih)
    · rw [finrank_prod_fin, hV]; omega
    · rw [finrank_prod_fin, hW]; omega

/-- **Freudenthal injectivity for `prodMap`**: for `dim V = a + 2`, `dim W = b + 1`, `b ≥ 2` and
`a + 1 ≤ 2b − 2`, homotopic `prodMap`s come from homotopic boundary maps. -/
theorem homotopic_of_homotopic_prodMap (hV : finrank ℝ V = a + 1 + 1) (hW : finrank ℝ W = b + 1)
    (hb : 2 ≤ b) (hab : a + 1 ≤ 2 * b - 2) (p : ℕ) {h h' : V → W} (hh : Adm h) (hh' : Adm h')
    (H : (bd (prodMap p h) (hh.prodMap p)).Homotopic (bd (prodMap p h') (hh'.prodMap p))) :
    (bd h hh).Homotopic (bd h' hh') := by
  induction p with
  | zero =>
    rw [bd_conj (zeroIso V) (zeroIso W) (prodMap_zero h) _ hh,
      bd_conj (zeroIso V) (zeroIso W) (prodMap_zero h') _ hh'] at H
    exact (homotopic_conj_iff _ _).1 H
  | succ p ih =>
    rw [bd_conj (peel V p) (peel W p) (prodMap_succ p h) _ (hh.prodMap p).susp,
      bd_conj (peel V p) (peel W p) (prodMap_succ p h') _ (hh'.prodMap p).susp] at H
    refine ih (homotopic_of_homotopic_susp (a := p + a) (b := p + b) ?_ ?_ (by omega) (by omega)
      _ _ ((homotopic_conj_iff _ _).1 H))
    · rw [finrank_prod_fin, hV]; omega
    · rw [finrank_prod_fin, hW]; omega

/-- **Freudenthal surjectivity for `prodMap`**: for `dim V = a + 2`, `dim W = b + 1`, `b ≥ 2` and
`a + 1 ≤ 2b − 1`, every map `S((Fin p → ℝ) × V) → (Fin p → ℝ) × W − 0` is homotopic to
`prodMap p h` on the sphere for an admissible `h`. -/
theorem exists_homotopic_prodMap (hV : finrank ℝ V = a + 1 + 1) (hW : finrank ℝ W = b + 1)
    (hb : 2 ≤ b) (hab : a + 1 ≤ 2 * b - 1) (p : ℕ)
    (f : C(sphere (0 : (Fin p → ℝ) × V) 1, Punct ((Fin p → ℝ) × W))) :
    ∃ (h : V → W) (hh : Adm h), (bd (prodMap p h) (hh.prodMap p)).Homotopic f := by
  induction p with
  | zero =>
    obtain ⟨h, hh, hbd⟩ := exists_adm_bd_eq ((punctIso (zeroIso W) : C(_, Punct W)).comp
      (f.comp ((sphereIso (zeroIso V)).symm : C(sphere (0 : V) 1, _))))
    refine ⟨h, hh, ?_⟩
    rw [bd_conj (zeroIso V) (zeroIso W) (prodMap_zero h) _ hh, hbd]
    convert Homotopic.refl f
    refine ContinuousMap.ext fun z => ?_
    change (punctIso (zeroIso W)).symm ((punctIso (zeroIso W))
      (f ((sphereIso (zeroIso V)).symm ((sphereIso (zeroIso V)) z)))) = f z
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  | succ p ih =>
    let f' : C(sphere (0 : ℝ × ((Fin p → ℝ) × V)) 1, Punct (ℝ × ((Fin p → ℝ) × W))) :=
      (punctIso (peel W p) : C(_, _)).comp
        (f.comp ((sphereIso (peel V p)).symm : C(sphere (0 : ℝ × ((Fin p → ℝ) × V)) 1, _)))
    obtain ⟨h₁, hh₁, H₁⟩ := exists_homotopic_susp (a := p + a) (b := p + b)
      (by rw [finrank_prod_fin, hV]; omega) (by rw [finrank_prod_fin, hW]; omega)
      (by omega) (by omega) f'
    obtain ⟨h, hh, H⟩ := ih (bd h₁ hh₁)
    refine ⟨h, hh, ?_⟩
    have H2 := (homotopic_susp (a := p + a + 1) (b := p + b)
      (by rw [finrank_prod_fin, hV]; omega) (by rw [finrank_prod_fin, hW]; omega)
      (hh.prodMap p) hh₁ H).trans H₁
    rw [bd_conj (peel V p) (peel W p) (prodMap_succ p h) _ (hh.prodMap p).susp]
    have hf : f = ((punctIso (peel W p)).symm : C(_, _)).comp
        (f'.comp (sphereIso (peel V p) : C(sphere (0 : (Fin (p + 1) → ℝ) × V) 1, _))) := by
      refine ContinuousMap.ext fun z => ?_
      change f z = (punctIso (peel W p)).symm ((punctIso (peel W p))
        (f ((sphereIso (peel V p)).symm ((sphereIso (peel V p)) z))))
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    rw [hf]
    exact (homotopic_conj_iff _ _).2 H2

/-! ### Null-homotopy -/

/-- `E − 0` is path connected when `dim E ≥ 2`. -/
theorem pathConnectedSpace_punct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < finrank ℝ E) : PathConnectedSpace (Punct E) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine isPathConnected_compl_singleton_of_one_lt_rank ?_ 0
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hE

/-- Two null-homotopic maps into a path-connected space are homotopic. -/
theorem homotopic_of_nullhomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] {f g : C(X, Y)} (hf : f.Nullhomotopic) (hg : g.Nullhomotopic) :
    f.Homotopic g := by
  obtain ⟨y₁, h₁⟩ := hf
  obtain ⟨y₂, h₂⟩ := hg
  refine h₁.trans (Homotopic.trans ?_ h₂.symm)
  let γ := PathConnectedSpace.somePath y₁ y₂
  exact ⟨{ toFun := fun q => γ q.1
           continuous_toFun := by fun_prop
           map_zero_left := fun _ => by simp
           map_one_left := fun _ => by simp }⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A nonvanishing constant map is admissible. -/
theorem adm_const {w : W} (hw : w ≠ 0) : Adm (fun _ : V => w) :=
  ⟨continuousOn_const, fun _ _ => hw⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- `prodMap p` of a nonvanishing constant is null-homotopic on the sphere. -/
theorem nullhomotopic_prodMap_const (p : ℕ) {w : W} (hw : w ≠ 0) :
    (bd (prodMap p (fun _ : V => w)) ((adm_const hw).prodMap p)).Nullhomotopic := by
  refine ⟨⟨(0, w), by simpa using hw⟩, homotopic_of_segment _ _ fun z s _ _ h0 => hw ?_⟩
  have := congrArg Prod.snd h0
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at this
  change (1 - s) • w + s • w = 0 at this
  rwa [← add_smul, sub_add_cancel, one_smul] at this

/-- **Desuspension of null-homotopy**: for `dim V = a + 2`, `dim W = b + 1`, `b ≥ 2` and
`a + 1 ≤ 2b − 2`, if `prodMap p h` is null on the sphere then so is `h`. -/
theorem nullhomotopic_of_prodMap (hV : finrank ℝ V = a + 1 + 1) (hW : finrank ℝ W = b + 1)
    (hb : 2 ≤ b) (hab : a + 1 ≤ 2 * b - 2) (p : ℕ) {h : V → W} (hh : Adm h)
    (H : (bd (prodMap p h) (hh.prodMap p)).Nullhomotopic) : (bd h hh).Nullhomotopic := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hW]; omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have : PathConnectedSpace (Punct ((Fin p → ℝ) × W)) :=
    pathConnectedSpace_punct _ (by rw [finrank_prod_fin, hW]; omega)
  have H' := homotopic_of_homotopic_prodMap hV hW hb hab p hh (adm_const hw)
    (homotopic_of_nullhomotopic H (nullhomotopic_prodMap_const p hw))
  exact ⟨⟨w, hw⟩, H'⟩

end ProdMap

/-! ### Desuspension in cube form (`FrInjProdStmt`) -/

section FrInj

/-- The radial retraction of `E` onto its closed unit ball. -/
def ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) : E :=
  (max 1 ‖z‖)⁻¹ • z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_ballRetract : Continuous (ballRetract (E := E)) :=
  ((continuous_const.max continuous_norm).inv₀ fun z =>
    (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne').smul continuous_id

theorem ballRetract_mem (z : E) : ballRetract z ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, ballRetract, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖))]
  exact inv_mul_le_one_of_le₀ (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))

theorem ballRetract_of_mem {z : E} (hz : z ∈ closedBall (0 : E) 1) : ballRetract z = z := by
  rw [mem_closedBall_zero_iff] at hz
  simp [ballRetract, max_eq_left hz]

/-- An extension over the closed ball, read as a function on the whole space. -/
def extendBall {Y : Type*} [TopologicalSpace Y] (G : C(closedBall (0 : E) 1, Y)) (z : E) : Y :=
  G ⟨ballRetract z, ballRetract_mem z⟩

theorem continuous_extendBall {Y : Type*} [TopologicalSpace Y] (G : C(closedBall (0 : E) 1, Y)) :
    Continuous (extendBall G) :=
  G.continuous.comp (continuous_ballRetract.subtype_mk _)

theorem extendBall_of_mem {Y : Type*} [TopologicalSpace Y] (G : C(closedBall (0 : E) 1, Y)) {z : E}
    (hz : z ∈ closedBall (0 : E) 1) : extendBall G z = G ⟨z, hz⟩ := by
  simp only [extendBall, ballRetract_of_mem hz]

/-- `q = 1`: a map on `∂[-1,1] = {±1}` into a path-connected space extends over `[-1,1]`. -/
theorem exists_extension_cube_one {c : ℕ} (hc : 2 ≤ c) (h : (Fin 1 → ℝ) → Fin c → ℝ)
    (hne : ∀ s ∈ CubeBd 1, h s ≠ 0) :
    ∃ h' : (Fin 1 → ℝ) → Fin c → ℝ,
      ContinuousOn h' (Cube 1) ∧ MapsTo h' (Cube 1) {0}ᶜ ∧ EqOn h' h (CubeBd 1) := by
  have : PathConnectedSpace (Punct (Fin c → ℝ)) :=
    pathConnectedSpace_punct _ (by rw [Module.finrank_fin_fun]; omega)
  have hp : (fun _ : Fin 1 => (1 : ℝ)) ∈ CubeBd 1 := by simp [CubeBd]
  have hm : (fun _ : Fin 1 => (-1 : ℝ)) ∈ CubeBd 1 := by simp [CubeBd]
  let γ := PathConnectedSpace.somePath (⟨h _, hne _ hm⟩ : Punct (Fin c → ℝ)) ⟨h _, hne _ hp⟩
  refine ⟨fun s => (γ.extend ((s 0 + 1) / 2) : Fin c → ℝ), ?_, fun s _ => coe_ne_zero _, ?_⟩
  · exact (continuous_subtype_val.comp (γ.continuous_extend.comp (by fun_prop))).continuousOn
  · intro s hs
    have h1 : |s 0| = 1 := by
      have : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
      rwa [show ‖s‖ = ‖s 0‖ by
        rw [norm_fin_succ, Subsingleton.elim (Fin.tail s) 0, norm_zero,
          max_eq_left (norm_nonneg _)], Real.norm_eq_abs] at this
    rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h2 | h2
    · have hs' : s = fun _ => 1 := funext fun i => by rw [Subsingleton.elim i 0, h2]
      simp only [h2]
      norm_num
      rw [hs']
    · have hs' : s = fun _ => -1 := funext fun i => by rw [Subsingleton.elim i 0, h2]
      simp only [h2]
      norm_num
      rw [hs']

/-- **`FrInjProdStmt`, homotopy-library form** (Freudenthal injectivity): for `c ≥ 3` and
`q + 3 ≤ 2c`, let `h : [-1,1]^q → ℝ^c` be continuous with `h ≠ 0` on `∂[-1,1]^q`. If `prodMap p h`
on the boundary of the product cube `[-1,1]^p × [-1,1]^q` (the unit sphere of the sup norm)
extends over the cube into `ℝ^{p+c} − 0`, then `h|∂` extends over `[-1,1]^q` into `ℝ^c − 0`. -/
theorem frInjProd (p q c : ℕ) (hc : 3 ≤ c) (hq : q + 3 ≤ 2 * c) (h : (Fin q → ℝ) → Fin c → ℝ)
    (hcont : ContinuousOn h (Cube q)) (hne : ∀ s ∈ CubeBd q, h s ≠ 0)
    (hE : ∃ E : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin c → ℝ),
      ContinuousOn E (closedBall 0 1) ∧ MapsTo E (closedBall 0 1) {0}ᶜ ∧
      EqOn E (prodMap p h) (sphere 0 1)) :
    ∃ h' : (Fin q → ℝ) → Fin c → ℝ,
      ContinuousOn h' (Cube q) ∧ MapsTo h' (Cube q) {0}ᶜ ∧ EqOn h' h (CubeBd q) := by
  -- `q = 0`: the boundary is empty
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · interval_cases q
    · have : Nontrivial (Fin c → ℝ) := Module.nontrivial_of_finrank_pos (R := ℝ)
        (by rw [Module.finrank_fin_fun]; omega)
      obtain ⟨w, hw⟩ := exists_ne (0 : Fin c → ℝ)
      refine ⟨fun _ => w, continuousOn_const, fun _ _ => hw, fun s hs => ?_⟩
      have : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
      rw [Subsingleton.elim s 0, norm_zero] at this
      exact absurd this zero_ne_one
    · exact exists_extension_cube_one (by omega) h hne
  -- `q ≥ 2`
  obtain ⟨E, hEc, hEm, hEe⟩ := hE
  have hh : Adm h := ⟨hcont, hne⟩
  -- `prodMap p h` is null on the sphere: it extends over the ball
  have hnull : (bd (prodMap p h) (hh.prodMap p)).Nullhomotopic := by
    refine (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨⟨fun z => ⟨E z, hEm z.2⟩, (hEc.comp_continuous continuous_subtype_val
        fun z => z.2).subtype_mk _⟩, fun y => ?_⟩
    ext1
    exact hEe y.2
  have hnull' := nullhomotopic_of_prodMap (a := q - 2) (b := c - 1)
    (by rw [Module.finrank_fin_fun]; omega) (by rw [Module.finrank_fin_fun]; omega)
    (by omega) (by omega) p hh hnull
  obtain ⟨G, hG⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1 hnull'
  refine ⟨fun s => ((extendBall G s : Punct (Fin c → ℝ)) : Fin c → ℝ),
    (continuous_subtype_val.comp (continuous_extendBall G)).continuousOn,
    fun s _ => coe_ne_zero _, fun s hs => ?_⟩
  change ((extendBall G s : Punct (Fin c → ℝ)) : Fin c → ℝ) = h s
  rw [extendBall_of_mem G (sphere_subset_closedBall hs)]
  exact congrArg Subtype.val (hG ⟨s, hs⟩)

end FrInj

end TopComb.FrProd
