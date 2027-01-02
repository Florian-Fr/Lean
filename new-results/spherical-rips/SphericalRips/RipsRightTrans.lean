import SphericalRips.RipsRightSnap
import SphericalRips.RipsRightGlue

/-!
# The collapse onto a rigid critical configuration

Manuscript, proof of Proposition `prop:right` at a rigid critical bound `t` (three-level slack
argument). Let `X` be a rigid configuration at the closed pair bound `-αt` and `C₀` an admissible
condition such that the labeled tuples with full positive span at the bound `-αt` failing `C₀`
are exactly the model tuples `L ∘ X ∘ c` (`RigidModel`). At a slightly larger bound `-α₁` every
tuple failing `C₀` is `δ`-near a model; the snap (module `RipsRightSnap`) and the normalized
straight segments to it move the labels by less than `2η`, which fits into the bound
`-α₂ ≥ -α₁ - 4η`. Moving the weights by the balancing tilt along these segments gives

* `snapTD`: the transport data of the segments (from `-α₁` into `-α₂`);
* `snapRet : E_N^{¬C₀}(α₁) → E_N^{¬C₀}(αt)`, the time-one transport (the collapse), an
  equivariant, zero-stratum-preserving left inverse of the level inclusion (`snapRet_mono`);
* `pairData_snap`: with pair data for `E_N^{¬C₀}(α₁) ↪ E_N^{¬C₀}(α₂)` (from descent), the
  sandwich (module `RipsRightGlue`) gives pair data for `E_N^{¬C₀}(αt) ↪ E_N^{¬C₀}(α₁)`.
-/

noncomputable section

open Finset Topology Filter unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m q N : ℕ}

/-! ## Normalized segments -/

/-- Radial normalization. -/
def segNrm (v : Eu m) : Eu m := ‖v‖⁻¹ • v

theorem segNrm_of_norm_one {v : Eu m} (h : ‖v‖ = 1) : segNrm v = v := by
  rw [segNrm, h, inv_one, one_smul]

theorem norm_segNrm {v : Eu m} (h : v ≠ 0) : ‖segNrm v‖ = 1 := by
  rw [segNrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem continuousAt_segNrm {v : Eu m} (h : v ≠ 0) : ContinuousAt segNrm v :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id

theorem norm_segNrm_sub_le {u v : Eu m} (hu : ‖u‖ = 1) {ε : ℝ} (h : ‖v - u‖ ≤ ε) (hε : ε < 1) :
    ‖segNrm v - u‖ ≤ 2 * ε := by
  have h1 : |‖v‖ - ‖u‖| ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
  rw [hu] at h1
  have hv : 0 < ‖v‖ := by
    have := (abs_le.mp h1).1; linarith
  have h2 : ‖segNrm v - v‖ = |1 - ‖v‖| := by
    have : segNrm v - v = (‖v‖⁻¹ - 1) • v := by rw [segNrm, sub_smul, one_smul]
    have e : |‖v‖⁻¹ - 1| * ‖v‖ = |(‖v‖⁻¹ - 1) * ‖v‖| := by rw [abs_mul, abs_of_pos hv]
    rw [this, norm_smul, Real.norm_eq_abs, e, sub_mul, inv_mul_cancel₀ hv.ne', one_mul]
  calc ‖segNrm v - u‖ ≤ ‖segNrm v - v‖ + ‖v - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ε := by rw [h2, abs_sub_comm]; linarith

/-- The point at time `s` of the normalized segment from `u` to `v`. -/
def segPt (s : I) (u v : Eu m) : Eu m := segNrm ((1 - (s : ℝ)) • u + (s : ℝ) • v)

theorem seg_sub (s : I) (u v : Eu m) :
    (1 - (s : ℝ)) • u + (s : ℝ) • v - u = (s : ℝ) • (v - u) := by
  rw [smul_sub, sub_smul, one_smul]; abel

theorem norm_seg_sub_le (s : I) {u v : Eu m} {η : ℝ} (h : ‖v - u‖ < η) :
    ‖(1 - (s : ℝ)) • u + (s : ℝ) • v - u‖ ≤ η := by
  rw [seg_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans h.le

theorem seg_ne_zero (s : I) {u v : Eu m} (hu : ‖u‖ = 1) {η : ℝ} (h : ‖v - u‖ < η)
    (hη : η < 1) : (1 - (s : ℝ)) • u + (s : ℝ) • v ≠ 0 := by
  intro h0
  have := norm_seg_sub_le s h
  rw [h0, zero_sub, norm_neg, hu] at this
  linarith

theorem norm_segPt_sub_le (s : I) {u v : Eu m} (hu : ‖u‖ = 1) {η : ℝ} (h : ‖v - u‖ < η)
    (hη : η < 1) : ‖segPt s u v - u‖ ≤ 2 * η :=
  norm_segNrm_sub_le hu (norm_seg_sub_le s h) hη

theorem segPt_zero {u : Eu m} (hu : ‖u‖ = 1) (v : Eu m) : segPt 0 u v = u := by
  rw [segPt]; simp [segNrm_of_norm_one hu]

theorem segPt_one (u : Eu m) {v : Eu m} (hv : ‖v‖ = 1) : segPt 1 u v = v := by
  rw [segPt]; simp [segNrm_of_norm_one hv]

/-! ## Rigid models -/

/-- **Rigid model data** at the closed pair bound `-αt`: `X` is a spanning unit configuration
with pair bound `-αt`; every model tuple fails `C₀`; and every labeled tuple with full positive
span at pair bound `-αt` failing `C₀` is a model tuple. -/
structure RigidModel (m q : ℕ) (αt : ℝ) (C₀ : Finset (Eu m) → Prop) (X : Fin q → Eu m) :
    Prop where
  spans : Spans X
  unit : ∀ a, ‖X a‖ = 1
  bound : ∀ a b, -αt ≤ ⟪X a, X b⟫
  model : ∀ {N : ℕ} (y : Fin N → Eu m), IsModel X y → ¬ C₀ (univ.image y)
  classify : ∀ {N : ℕ} (y : Fin N → Eu m), y ∈ bandTup m (Fin N) αt → FullPosSpan y →
    ¬ C₀ (univ.image y) → IsModel X y

variable {αt : ℝ} {C₀ : Finset (Eu m) → Prop} {X : Fin q → Eu m}

theorem RigidModel.mem_bandTup (hM : RigidModel m q αt C₀ X) {y : Fin N → Eu m}
    (hy : IsModel X y) : y ∈ bandTup m (Fin N) αt := by
  obtain ⟨L, c, -, hL⟩ := hy
  refine ⟨fun i => by rw [hL i, LinearIsometryEquiv.norm_map, hM.unit], fun i j _ => ?_⟩
  rw [hL i, hL j, LinearIsometryEquiv.inner_map_map]
  exact hM.bound _ _

/-! ## The condition along a path -/

theorem cond_of_path {α : ℝ} (hα : BandParam m α) (hadm : CAdm m N α C₀)
    {γ : I → Fin N → Eu m} (hγ : Continuous γ) (hb : ∀ s, γ s ∈ bandTup m (Fin N) α)
    (h0 : FullPosSpan (γ 0) ∧ ¬ C₀ (univ.image (γ 0))) (s : I) :
    FullPosSpan (γ s) ∧ ¬ C₀ (univ.image (γ s)) := by
  let γ' : I → bandTup m (Fin N) α := fun s => ⟨γ s, hb s⟩
  have hγ' : Continuous γ' := hγ.subtype_mk _
  have hS := (cAdm_not C₀ hα hadm).preimage hγ'
  have hT := hS.eq_univ ⟨0, h0⟩
  have : s ∈ γ' ⁻¹' {x : bandTup m (Fin N) α |
      FullPosSpan (x : Fin N → Eu m) ∧ ¬ C₀ (univ.image (x : Fin N → Eu m))} := by
    rw [hT]; trivial
  exact this

/-! ## The snap transport -/

section Transport

variable {δ η α₁ α₂ : ℝ}

/-- The hypotheses of the collapse: rigid model data, an admissible snapping radius with
displacement `η ≤ 1/4`, room `α₁ + 4η ≤ α₂`, band parameters, admissibility of `C₀` at `α₂`, and
every tuple of `E_N^{¬C₀}(α₁)` within `δ` of a model. -/
structure SnapHyp (m q N : ℕ) (αt α₁ α₂ δ η : ℝ) (C₀ : Finset (Eu m) → Prop)
    (X : Fin q → Eu m) : Prop where
  model : RigidModel m q αt C₀ X
  rad : SnapRad X N δ η
  eta : η ≤ 1 / 4
  room : α₁ + 4 * η ≤ α₂
  band₁ : BandParam m α₁
  band₂ : BandParam m α₂
  adm₂ : CAdm m N α₂ C₀
  near : ∀ z : BalLab m N α₁ (fun S => ¬ C₀ S), NearModel X δ z.1.1

variable (H : SnapHyp m q N αt α₁ α₂ δ η C₀ X)
include H



theorem continuous_snap_balLab :
    Continuous fun z : BalLab m N α₁ (fun S => ¬ C₀ S) => snap X δ z.1.1 :=
  (continuousOn_snap H.rad H.model.unit).comp_continuous
    (continuous_fst.comp continuous_subtype_val) fun z => ⟨z.2.1.1, H.near z⟩

theorem snap_sub_lt (z : BalLab m N α₁ (fun S => ¬ C₀ S)) (i : Fin N) :
    ‖snap X δ z.1.1 i - z.1.1 i‖ < η :=
  norm_snap_sub_lt H.rad H.model.unit z.2.1.1 (H.near z) i

/-- The segments from the labels to the snapped labels. -/
def snapPath : C(I × BalLab m N α₁ (fun S => ¬ C₀ S), Fin N → Eu m) :=
  ⟨fun q i => segPt q.1 (q.2.1.1 i) (snap X δ q.2.1.1 i), by
    refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun q => ?_
    have hcs := continuous_snap_balLab H
    have hv : Continuous fun q : I × BalLab m N α₁ (fun S => ¬ C₀ S) =>
        (1 - (q.1 : ℝ)) • q.2.1.1 i + (q.1 : ℝ) • snap X δ q.2.1.1 i :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_apply i).comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd)))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((continuous_apply i).comp (hcs.comp continuous_snd)))
    have hne := seg_ne_zero q.1 (q.2.2.1.1 i) (snap_sub_lt H q.2 i)
      (by linarith [H.eta])
    exact (continuousAt_segNrm hne).comp (f := fun q : I × BalLab m N α₁ (fun S => ¬ C₀ S) =>
      (1 - (q.1 : ℝ)) • q.2.1.1 i + (q.1 : ℝ) • snap X δ q.2.1.1 i) hv.continuousAt⟩

theorem snapPath_apply (q : I × BalLab m N α₁ (fun S => ¬ C₀ S)) (i : Fin N) :
    snapPath H q i = segPt q.1 (q.2.1.1 i) (snap X δ q.2.1.1 i) := rfl

theorem snapPath_zero (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    snapPath H (0, z) = z.1.1 :=
  funext fun i => segPt_zero (z.2.1.1 i) _

theorem snapPath_one (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    snapPath H (1, z) = snap X δ z.1.1 :=
  funext fun i => segPt_one _ (norm_snap H.rad H.model.unit z.2.1.1 (H.near z) i)

theorem norm_snapPath_sub_le (q : I × BalLab m N α₁ (fun S => ¬ C₀ S)) (i : Fin N) :
    ‖snapPath H q i - q.2.1.1 i‖ ≤ 2 * η :=
  norm_segPt_sub_le q.1 (q.2.2.1.1 i) (snap_sub_lt H q.2 i) (by linarith [H.eta])

theorem snapPath_mem_bandTup (q : I × BalLab m N α₁ (fun S => ¬ C₀ S)) :
    snapPath H q ∈ bandTup m (Fin N) α₂ := by
  have hu : ∀ i, ‖snapPath H q i‖ = 1 := fun i =>
    norm_segNrm (seg_ne_zero q.1 (q.2.2.1.1 i) (snap_sub_lt H q.2 i) (by linarith [H.eta]))
  refine ⟨hu, fun i j hij => ?_⟩
  have h1 := inner_sub_le (a := snapPath H q i) (b := snapPath H q j)
    (a' := q.2.1.1 i) (b' := q.2.1.1 j) (q.2.2.1.1 i) (hu j)
  have h2 := norm_snapPath_sub_le H q i
  have h3 := norm_snapPath_sub_le H q j
  have h4 := q.2.2.1.2 i j hij
  have h5 := (abs_le.mp h1).1
  linarith [H.room]

theorem snapPath_cond (q : I × BalLab m N α₁ (fun S => ¬ C₀ S)) :
    ¬ C₀ (univ.image (snapPath H q)) := by
  have hc : Continuous fun s : I => snapPath H (s, q.2) :=
    (snapPath H).continuous.comp (by fun_prop)
  have h0 : FullPosSpan (snapPath H (0, q.2)) ∧
      ¬ C₀ (univ.image (snapPath H (0, q.2))) := by
    rw [snapPath_zero]
    exact ⟨(fullPosSpan_iff_exists_isBal (H.band₁.noSmall q.2.2.1 univ)).mpr ⟨_, q.2.2.2.2⟩,
      q.2.2.2.1⟩
  exact (cond_of_path H.band₂ H.adm₂ hc
    (fun s => snapPath_mem_bandTup H (s, q.2)) h0 q.1).2

/-- **The transport data of the collapse** (from the bound `-α₁` into `-α₂`). -/
def snapTD : TransportData m N α₁ α₂ (fun S => ¬ C₀ S) I where
  γ := snapPath H
  t₀ := 0
  base z := snapPath_zero H z
  band q := snapPath_mem_bandTup H q
  cond q := snapPath_cond H q

theorem snapTD_one_fst (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    (tiltTransport (snapTD H) H.band₂ (1, z)).1.1 =
      snap X δ z.1.1 := by
  rw [transport_fst]; exact snapPath_one H z

theorem snapTD_mem (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    (tiltTransport (snapTD H) H.band₂ (1, z)).1 ∈
      balLab m N αt (fun S => ¬ C₀ S) := by
  refine ⟨?_, (tiltTransport _ H.band₂ (1, z)).2.2⟩
  rw [snapTD_one_fst]
  exact H.model.mem_bandTup (snap_isModel H.rad H.model.unit z.2.1.1 (H.near z))

/-- **The collapse** `E_N^{¬C₀}(α₁) → E_N^{¬C₀}(αt)`: snap the labels, tilt the weights. -/
def snapRet : C(BalLab m N α₁ (fun S => ¬ C₀ S), BalLab m N αt (fun S => ¬ C₀ S)) :=
  ⟨fun z => ⟨_, snapTD_mem H z⟩,
    (continuous_subtype_val.comp ((tiltTransport _ H.band₂).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem snapRet_coe (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    (snapRet H z : (Fin N → Eu m) × (Fin N → ℝ)) =
      (tiltTransport (snapTD H) H.band₂ (1, z)).1 := rfl

theorem snapPath_smul (ρ : Equiv.Perm (Fin N)) (t : I) (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    snapPath H (t, ρ • z) = snapPath H (t, z) ∘ ρ.symm := by
  funext i
  simp only [snapPath_apply, Function.comp_apply]
  have hx : (ρ • z).1.1 = z.1.1 ∘ ρ.symm := by rw [coe_smul]
  rw [hx, snap_comp_perm H.rad H.model.unit z.2.1.1 (H.near z) ρ.symm]
  rfl

theorem snapTD_smul (ρ : Equiv.Perm (Fin N)) (t : I) (z : BalLab m N α₁ (fun S => ¬ C₀ S)) :
    tiltTransport (snapTD H) H.band₂ (t, ρ • z) =
      ρ • tiltTransport (snapTD H) H.band₂ (t, z) :=
  transport_smul _ H.band₂ (fun ρ t z => snapPath_smul H ρ t z) ρ t z

theorem snapRet_good : MGood (G := Equiv.Perm (Fin N)) (snapRet H)
    (zeroStr m N α₁ (fun S => ¬ C₀ S)) (zeroStr m N αt (fun S => ¬ C₀ S)) := by
  refine ⟨fun ρ z => Subtype.ext ?_, fun z hz => ?_⟩
  · rw [snapRet_coe, snapTD_smul, coe_smul, coe_smul, snapRet_coe]
  · have h1 := (transport_mem_zeroStr_iff (snapTD H) H.band₂
      (1, z)).mpr hz
    exact h1

theorem snapTD_good : HGood (G := Equiv.Perm (Fin N))
    (tiltTransport (snapTD H) H.band₂)
    (zeroStr m N α₁ (fun S => ¬ C₀ S)) (zeroStr m N α₂ (fun S => ¬ C₀ S)) :=
  ⟨fun ρ t z => snapTD_smul H ρ t z,
    fun t z hz => (transport_mem_zeroStr_iff _ H.band₂ (t, z)).mpr hz⟩

/-- The collapse is a left inverse of the level inclusion. -/
theorem snapRet_mono (hαt : BandParam m αt) (h₁ : αt ≤ α₁)
    (z : BalLab m N αt (fun S => ¬ C₀ S)) :
    snapRet H (balLabMono h₁ z) = z := by
  have hmod : IsModel X z.1.1 := H.model.classify _ z.2.1
    ((fullPosSpan_iff_exists_isBal (hαt.noSmall z.2.1 univ)).mpr ⟨_, z.2.2.2⟩) z.2.2.1
  obtain ⟨L, c, hc, hL⟩ := hmod
  have hsn : snap X δ z.1.1 = z.1.1 := by
    have h := snap_model H.rad H.model.spans H.model.unit (L := L) hc
    have e : z.1.1 = fun i => L (X (c i)) := funext hL
    rw [e]; exact h
  apply Subtype.ext
  rw [snapRet_coe]
  change ((snapPath H (1, balLabMono h₁ z),
      balTilt (snapPath H (1, balLabMono h₁ z)) z.1.2) :
      (Fin N → Eu m) × (Fin N → ℝ)) = z.1
  rw [snapPath_one]
  change ((snap X δ z.1.1, balTilt (snap X δ z.1.1) z.1.2) : (Fin N → Eu m) × (Fin N → ℝ)) = z.1
  rw [hsn, balTilt_eq_self (isTiltable_of_isBal (hαt.noSmall z.2.1 univ) z.2.2.2) z.2.2.2]

/-- **Pair data across a rigid critical bound for the part failing `C₀`**, by the sandwich. -/
def pairDataSnap (hαt : BandParam m αt) (h₁ : αt ≤ α₁) (h₂ : α₁ ≤ α₂)
    (J : PairData m N α₁ α₂ (fun S => ¬ C₀ S) h₂) :
    PairData m N αt α₁ (fun S => ¬ C₀ S) h₁ :=
  PairData.sandwich h₁ h₂ J (snapRet H)
    (tiltTransport (snapTD H) H.band₂)
    (snapRet_good H)
    (snapRet_mono H hαt h₁)
    (snapTD_good H)
    (fun y => transport_base _ H.band₂ h₂ y)
    (fun y => Subtype.ext (by rw [← snapRet_coe]; rfl))

end Transport

end SphericalRips.Law
