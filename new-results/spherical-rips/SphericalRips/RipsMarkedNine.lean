import SphericalRips.RipsMarkedSeven

/-!
# The nonagon scale: `B'_N(r₉) ≃ Y^{(9)}_0` and `B_N(r₉) ≃ Y^{(9)}`

Manuscript, §"The nonagon scale", Proposition `prop:fourth`, in the non-merging law spaces `B'_N`
on `S²` (closed pair bound `-cos r₉ = a₉`). Let `B^{(9)}_N(t)` be the laws whose support contains
no pair-covering set of `7` points and none of `10` points (`condNine`), and `B'_N(t)` the laws
whose support contains no pair-covering set of `7` points (`NoPairCov 7`).

* `attData_stack`, `attCond_stack`: the stack `Σ` satisfies the hypotheses of Lemma `lem:attach`
  for `NoPairCov 7`; `attData_nonagon`, `attCond_nonagon`: the regular nonagon pyramid `P₉`
  satisfies them for `NoPairCov 10`; `relCond_nonagon`: every copy of `P₉` has `NoPairCov 7`
  (the last assertion of Lemma `lem:attach`, for `B'`).
* `isPushout_nonagon`: `B'_N(r₉) = B^{(9)}_N(r₉) ∪_{S₉} D₉` and `isPushout_stack`:
  `B_N(r₉) = B'_N(r₉) ∪_{S_s} D_s` (pushouts along the boundaries of the split-weight disk
  bundles).
* `exists_hequiv_condNine_Y7`: `B^{(9)}_N(r₉) ≃ Y^{(7)}` for `N ≥ 8` (Proposition `prop:fourth`:
  the passage right of `r₇`, then the descent to `r₉`).
* **`Y9zero = Y^{(7)} ∪_{f₉} D₉`** and **`Y9 = Y^{(9)}_0 ∪_{f_s} D_s`**, where `f₉` and `f_s`
  are the boundary law maps followed by a chosen (`Classical.choice`) equivalence
  `B^{(9)}_{10}(r₉) ≃ Y^{(7)}` (both attaching maps land in `Y^{(7)}`, as in the manuscript's
  `Y^{(7)} ∪_{f_s} D_s ∪_{f₉} D₉`). As in the manuscript, where `f₉` and `f_s` involve a homotopy
  inverse, the homotopy types of `Y^{(9)}_0` and `Y^{(9)}` do not depend on the choice
  (`exists_hequiv_Y9zero`, `exists_hequiv_Y9`).
* **`exists_hequiv_Y9zero`**: `B'_{10}(r₉) ≃ Y^{(9)}_0`; **`exists_hequiv_Y9`**:
  `B_{10}(r₉) ≃ Y^{(9)}`; padding equivalences for `N ≥ 10`; **`s2LawModel_nine`**.
-/

noncomputable section

open Finset Topology Real CategoryTheory
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.Marked

open SphericalRips.Attach SphericalRips.Law

/-! ## The configurations at `r₉` -/

/-- The closed pair bound `-cos r₉ = a₉`. -/
abbrev α9 : ℝ := -cos (rP 9)

theorem α9_eq : α9 = aP 9 := by rw [α9, cos_rP (by norm_num), neg_neg]

theorem bandParam_nine : BandParam 3 α9 := bandParam_rP (by norm_num)

theorem points_nine {N : ℕ} {x : Fin N → Eu 3} (hx : x ∈ bandTup 3 (Fin N) α9) :
    (∀ v ∈ univ.image x, ‖v‖ = 1) ∧
      ∀ v ∈ univ.image x, ∀ u ∈ univ.image x, v ≠ u → cos (rP 9) ≤ ⟪v, u⟫ :=
  points_of_mem_bandTup hx

/-- At `r₉` a set fails `NoPairCov 7` exactly when it contains a copy of `Σ`
(Lemma `lem:firstoccur`). -/
theorem not_noPairCov_seven_iff {P : Finset (Eu 3)} (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 9) ≤ ⟪v, u⟫) :
    ¬ NoPairCov 7 P ↔ ∃ T ⊆ P, IsCopyOf stack T := by
  constructor
  · intro h
    simp only [NoPairCov, not_forall, not_not] at h
    obtain ⟨T, hTP, hT, hpc⟩ := h
    exact ⟨T, hTP, (firstoccur_seven_uncond hT (fun v hv => hunit v (hTP hv)) hpc
      (rP_pos (by norm_num)).le (rP_lt_pi (by norm_num)).le
      fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).2 rfl⟩
  · rintro ⟨T, hTP, hT⟩ h
    exact h T hTP (by rw [hT.card, card_stackIdx]) (copy_stack_pairCovering hT)

/-- At `r₉` a set fails `NoPairCov 10` exactly when it contains a copy of the nonagon pyramid
(Lemma `lem:firstoccur`). -/
theorem not_noPairCov_ten_iff {P : Finset (Eu 3)} (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 9) ≤ ⟪v, u⟫) :
    ¬ NoPairCov 10 P ↔ ∃ T ⊆ P, IsCopyOf (pyramid 9) T := by
  constructor
  · intro h
    simp only [NoPairCov, not_forall, not_not] at h
    obtain ⟨T, hTP, hT, hpc⟩ := h
    exact ⟨T, hTP, (firstoccur_ten_uncond hT (fun v hv => hunit v (hTP hv)) hpc
      (rP_pos (by norm_num)).le (rP_lt_pi (by norm_num)).le
      fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).2 rfl⟩
  · rintro ⟨T, hTP, hT⟩ h
    exact h T hTP (by rw [hT.card]; simp)
      (copy_pyramid_pairCovering (by decide) (by norm_num) hT)

theorem stack_pairBound' : PairBound stack α9 := by rw [α9_eq]; exact stack_pairBound

theorem stack_rigid' : Rigid stack α9 := by rw [α9_eq]; exact stack_rigid

theorem pyramid9_pairBound : PairBound (pyramid 9) α9 := by
  rw [α9_eq]; exact pyramid_pairBound (by decide) (by norm_num)

theorem pyramid9_rigid : Rigid (pyramid 9) α9 := by
  rw [α9_eq]; exact pyramid_rigid (by decide) (by norm_num)

theorem fullPosSpan_stack : FullPosSpan stack :=
  fullPosSpan_of_pairCovering pairCovering_stack (i := .inl 0) (j := .inl 1)
    fun h => by have := stack_injective h; simp at this

theorem fullPosSpan_pyramid9 : FullPosSpan (pyramid 9) :=
  fullPosSpan_of_pairCovering (pairCovering_pyramid (by decide) (by norm_num))
    (i := none) (j := some 0) fun h => by
      have := pyramid_injective (p := 9) (by norm_num) h; simp at this

/-- **The standing data of `Σ` at `r₉`.** -/
theorem attData_stack : AttData 3 α9 stack :=
  attData_of stack_injective stack_unit stack_pairBound' bandParam_nine.1 fullPosSpan_stack

/-- **The standing data of the nonagon pyramid at `r₉`.** -/
theorem attData_nonagon : AttData 3 α9 (pyramid 9) :=
  attData_of (pyramid_injective (by norm_num)) (pyramid_unit (by norm_num)) pyramid9_pairBound
    bandParam_nine.1 fullPosSpan_pyramid9

/-- **The hypotheses of Lemma `lem:attach` for `Σ` and `NoPairCov 7` at `r₉`.** -/
theorem attCond_stack : AttCond (NoPairCov 7) stack α9 := by
  obtain ⟨s, hs, hdet⟩ := exists_stackSymm_det_neg
  exact attCond_of_copy stack_injective stack_rigid' hs hdet fun x hx =>
    not_noPairCov_seven_iff (points_nine hx).1 (points_nine hx).2

/-- **The hypotheses of Lemma `lem:attach` for `P₉` and `NoPairCov 10` at `r₉`.** -/
theorem attCond_nonagon : AttCond (NoPairCov 10) (pyramid 9) α9 := by
  obtain ⟨s, hs, hdet⟩ := exists_pyramidSymm_det_neg (p := 9) (by decide) (by norm_num)
  exact attCond_of_copy (pyramid_injective (by norm_num)) pyramid9_rigid hs hdet fun x hx =>
    not_noPairCov_ten_iff (points_nine hx).1 (points_nine hx).2

/-- **`B'` relative to `B^{(9)}` for the nonagon pyramid**: every copy of `P₉` contains no
pair-covering set of `7` points. -/
theorem relCond_nonagon : RelCond (pyramid 9) (NoPairCov 10) (NoPairCov 7) condNine :=
  ⟨fun _ => and_comm, hereditary_noPairCov 7, fun g =>
    noPairCov_seven_nonagon_uncond (isCopyOf_rot (pyramid_injective (by norm_num)) g)⟩

/-- The boundary laws of `Σ` have property `condNine`: a subset of a copy of `Σ` has at most
seven points. -/
theorem relCond_stack : RelCond stack (NoPairCov 7) (NoPairCov 10) condNine := by
  refine ⟨fun _ => Iff.rfl, hereditary_noPairCov 10, fun g T hT hcard _ => ?_⟩
  have h1 := card_le_card hT
  have h2 := card_image_le (s := univ) (f := fun e => rot 3 g (stack e))
  rw [card_univ, card_stackIdx] at h2
  omega

theorem cAdm_nine7 {N : ℕ} : CAdm 3 N α9 (NoPairCov 7) := cAdm_noPairCov bandParam_nine 7

theorem cAdm_nine10 {N : ℕ} : CAdm 3 N α9 (NoPairCov 10) := cAdm_noPairCov bandParam_nine 10

theorem cAdm_nine {N : ℕ} : CAdm 3 N α9 condNine := cAdm_condNine bandParam_nine

theorem hN_nonagon {N : ℕ} (hN : 10 ≤ N) : Fintype.card (Option (Fin 9)) ≤ N := by
  simp only [Fintype.card_option, Fintype.card_fin]; omega

theorem hN_stack {N : ℕ} (hN : 7 ≤ N) : Fintype.card StackIdx ≤ N := by
  rw [card_stackIdx]; exact hN

/-! ## The pushouts at `r₉` -/

/-- **`B'_N(r₉) = B^{(9)}_N(r₉) ∪_{S₉} D₉`** (Lemma `lem:attach` for `B'`). -/
theorem isPushout_nonagon (N : ℕ) :
    IsPushout (TopCat.ofHom (snIncl attData_nonagon N))
      (TopCat.ofHom (lawCRel relCond_nonagon bandParam_nine attData_nonagon attCond_nonagon
        (cAdm_nine (N := N))))
      (TopCat.ofHom (lawDRel relCond_nonagon (N := N) (α := α9)))
      (TopCat.ofHom (forgetRel relCond_nonagon (N := N) (α := α9))) :=
  isPushout_attachRel relCond_nonagon bandParam_nine attData_nonagon attCond_nonagon cAdm_nine10
    cAdm_nine (hereditary_noPairCov 10)

/-- **`B_N(r₉) = B'_N(r₉) ∪_{S_s} D_s`** (Lemma `lem:attach` for `Σ`). -/
theorem isPushout_stack (N : ℕ) :
    IsPushout (TopCat.ofHom (snIncl attData_stack N))
      (TopCat.ofHom (lawC bandParam_nine attData_stack attCond_stack (cAdm_nine7 (N := N))))
      (TopCat.ofHom (lawD stack N α9)) (TopCat.ofHom forgetC) :=
  isPushout_attach bandParam_nine attData_stack attCond_stack cAdm_nine7 (hereditary_noPairCov 7)

/-- The boundary laws of `Σ`, as laws with property `condNine`. -/
def lawCStackIn (N : ℕ) : C(SN attData_stack N, BLaw 3 N α9 condNine) :=
  lawCRel relCond_stack bandParam_nine attData_stack attCond_stack cAdm_nine

theorem forgetRel_lawCStackIn (N : ℕ) (a : SN attData_stack N) :
    forgetRel relCond_nonagon (lawCStackIn N a) =
      lawC bandParam_nine attData_stack attCond_stack cAdm_nine7 a := by
  apply forgetC_injective
  rw [forgetC_forgetRel, lawCStackIn, forgetC_lawCRel, forgetC_lawC]

/-! ## `B^{(9)}_N(r₉) ≃ Y^{(7)}` -/

/-- The scale between `r₇` and `r₉` used for the comparison. -/
def tSeven : ℝ := (rP 7 + rP 9) / 2

theorem tSeven_spec : rP 7 < tSeven ∧ tSeven < rP 9 := by
  have := rP_lt_rP (p := 7) (q := 9) (by norm_num) (by norm_num)
  constructor <;> simp only [tSeven] <;> linarith

theorem tSeven_pos : 0 < tSeven := by linarith [tSeven_spec.1, rP_pos (p := 7) (by norm_num)]

theorem bandParam_tSeven : BandParam 3 (-cos tSeven) :=
  bandParam_seven_nine tSeven_spec.1.le tSeven_spec.2

theorem le_seven_tSeven : α7 ≤ -cos tSeven :=
  neg_cos_le' (rP_pos (by norm_num)) tSeven_spec.1.le
    (by linarith [tSeven_spec.2, rP_lt_pi (p := 9) (by norm_num)])

theorem le_tSeven_nine : -cos tSeven ≤ α9 :=
  neg_cos_le_of_le tSeven_pos.le tSeven_spec.2.le (rP_lt_pi (by norm_num)).le

/-- `η₉` of `exists_eta_nine_uncond`. -/
def etaNine : ℝ := exists_eta_nine_uncond.choose

theorem etaNine_spec : 0 < etaNine ∧ rP 9 + etaNine < 2 * π / 3 ∧
    ∀ D, rP 9 < D → D < rP 9 + etaNine → ¬ StationaryDiam 2 D :=
  exists_eta_nine_uncond.choose_spec

/-- The comparison map `B_N(r₇) → B^{(9)}_N(r₉)`: the level inclusion to `t₇ ∈ (r₇, r₉)`, the
identification `B_N(t₇) = B^{(9)}_N(t₇)`, and the level inclusion to `r₉`. -/
def compNine (N : ℕ) : C(BLaw 3 N α7 fun _ => True, BLaw 3 N α9 condNine) :=
  ((BLaw.mono le_tSeven_nine).comp
    (bLawCondNineHomeo katzTiling N tSeven_pos.le tSeven_spec.2 :
      C(BLaw 3 N (-cos tSeven) (fun _ => True), BLaw 3 N (-cos tSeven) condNine))).comp
    (BLaw.mono le_seven_tSeven)

theorem exists_hequiv_compNine (N : ℕ) :
    ∃ e : (BLaw 3 N α7 fun _ => True) ≃ₕ BLaw 3 N α9 condNine, e.toFun = compNine N := by
  obtain ⟨e₁, he₁⟩ := exists_right_seven N tSeven_spec.1 tSeven_spec.2
  obtain ⟨e₂, he₂⟩ := prop_fourth_inclusion_uncond etaNine_spec.2.1 etaNine_spec.2.2
    tSeven_spec.1 tSeven_spec.2 tSeven_spec.2.le (by linarith [etaNine_spec.1]) N
  refine ⟨e₁.trans e₂, ?_⟩
  change e₂.toFun.comp e₁.toFun = _
  rw [he₁, he₂]
  rfl

/-- The identification `B_N(t) = B^{(9)}_N(t)` commutes with padding. -/
theorem homeoNine_pad (N : ℕ) (w : BLaw 3 N (-cos tSeven) fun _ => True) :
    (bLawCondNineHomeo katzTiling (N + 1) tSeven_pos.le tSeven_spec.2 :
      C(BLaw 3 (N + 1) (-cos tSeven) (fun _ => True), BLaw 3 (N + 1) (-cos tSeven) condNine))
      (BLaw.pad bandParam_tSeven w) =
    BLaw.pad bandParam_tSeven ((bLawCondNineHomeo katzTiling N tSeven_pos.le tSeven_spec.2 :
      C(BLaw 3 N (-cos tSeven) (fun _ => True), BLaw 3 N (-cos tSeven) condNine)) w) := by
  induction w using BLaw.ind with
  | h z => exact BLaw.mk_eq_mk_iff.mpr rfl

theorem compNine_pad (N : ℕ) (z : BLaw 3 N α7 fun _ => True) :
    compNine (N + 1) (BLaw.pad bandParam_seven z) = BLaw.pad bandParam_nine (compNine N z) := by
  simp only [compNine, ContinuousMap.comp_apply]
  rw [← pad_mono bandParam_seven bandParam_tSeven, homeoNine_pad,
    pad_mono bandParam_tSeven bandParam_nine]

/-- `B_N(r₇) ≃ Y^{(7)}` for every `N ≥ 8`. -/
theorem exists_hequiv_seven_Y7 (N : ℕ) (hN : 8 ≤ N) :
    Nonempty ((BLaw 3 N α7 fun _ => True) ≃ₕ Y7) := by
  obtain ⟨p, -⟩ := exists_pad_seven_key N hN
  obtain ⟨e, -⟩ := exists_hequiv_Y7
  exact ⟨p.symm.trans e⟩

/-- **`B^{(9)}_N(r₉) ≃ Y^{(7)}`** for `N ≥ 8` (Proposition `prop:fourth`). -/
theorem exists_hequiv_condNine_Y7 (N : ℕ) (hN : 8 ≤ N) :
    Nonempty (BLaw 3 N α9 condNine ≃ₕ Y7) := by
  obtain ⟨e, -⟩ := exists_hequiv_compNine N
  obtain ⟨eY⟩ := exists_hequiv_seven_Y7 N hN
  exact ⟨e.symm.trans eY⟩

/-- **Padding on `B^{(9)}_N(r₉)` is a homotopy equivalence** for `N ≥ 8`. -/
theorem exists_pad_condNine (N : ℕ) (hN : 8 ≤ N) :
    ∃ e : BLaw 3 N α9 condNine ≃ₕ BLaw 3 (N + 1) α9 condNine,
      e.toFun = BLaw.pad bandParam_nine :=
  exists_hequiv_of_conj (exists_hequiv_compNine N) (exists_hequiv_compNine (N + 1))
    (exists_pad_seven N hN) _ (ContinuousMap.ext fun z => (compNine_pad N z).symm)

/-! ## The spaces `Y^{(9)}_0` and `Y^{(9)}` -/

/-- A chosen equivalence `B^{(9)}_{10}(r₉) ≃ Y^{(7)}`. -/
def eqvNine : BLaw 3 10 α9 condNine ≃ₕ Y7 :=
  Classical.choice (exists_hequiv_condNine_Y7 10 (by norm_num))

/-- **The attaching map `f₉ : S₉ → Y^{(7)}`**: the boundary law map of the nonagon disk bundle
followed by a chosen (`Classical.choice`) equivalence `B^{(9)}_{10}(r₉) ≃ Y^{(7)}`. As in the
manuscript, where `f₉` involves a homotopy inverse, the homotopy type of `Y^{(9)}_0` does not
depend on the choice (`exists_hequiv_Y9zero`). -/
def fNine : C(SStar attData_nonagon.inj, Y7) :=
  eqvNine.toFun.comp ((lawCRel relCond_nonagon bandParam_nine attData_nonagon attCond_nonagon
    cAdm_nine).comp (unsplitS attData_nonagon (hN_nonagon le_rfl)))

/-- **The space `Y^{(9)}_0 = Y^{(7)} ∪_{f₉} D₉`**, `D₉ = SO(3) ×_{C₉} P₉`. -/
abbrev Y9zero : Type := AttSp (SStar attData_nonagon.inj) fNine

/-- **The attaching map `f_s : S_s → Y^{(7)}`** of the stack disk bundle: the boundary law map
(its laws have property `condNine`) followed by a chosen (`Classical.choice`) equivalence
`B^{(9)}_{10}(r₉) ≃ Y^{(7)}`. As in the manuscript, where `f_s` involves a homotopy inverse, the
homotopy type of `Y^{(9)}` does not depend on the choice (`exists_hequiv_Y9`). -/
def fStack : C(SStar attData_stack.inj, Y7) :=
  eqvNine.toFun.comp ((lawCStackIn 10).comp (unsplitS attData_stack (hN_stack (by norm_num))))

/-- The attaching map of `D_s` into `Y^{(9)}_0`: `f_s` followed by `Y^{(7)} ⊆ Y^{(9)}_0`. -/
def fStackZero : C(SStar attData_stack.inj, Y9zero) :=
  (attIn (SStar attData_nonagon.inj) fNine).comp fStack

/-- **The space `Y^{(9)} = Y^{(9)}_0 ∪_{f_s} D_s = Y^{(7)} ∪_{f_s} D_s ∪_{f₉} D₉`**,
`D_s = SO(3) ×_{C₃} P_s`. -/
abbrev Y9 : Type := AttSp (SStar attData_stack.inj) fStackZero

/-- **`B'_{10}(r₉) ≃ Y^{(9)}_0`** (Proposition `prop:fourth`), extending the chosen equivalence
`B^{(9)}_{10}(r₉) ≃ Y^{(7)}`. -/
theorem exists_hequiv_Y9zero :
    ∃ e : BLaw 3 10 α9 (NoPairCov 7) ≃ₕ Y9zero,
      ∀ z, e (forgetRel relCond_nonagon z) =
        attIn (SStar attData_nonagon.inj) fNine (eqvNine z) := by
  refine exists_hequiv_attSp attData_nonagon (hN_nonagon le_rfl) (isPushout_nonagon 10) eqvNine
    fNine ?_
  have h := (ContinuousMap.Homotopic.refl (eqvNine.toFun.comp
    (lawCRel relCond_nonagon bandParam_nine attData_nonagon attCond_nonagon cAdm_nine))).comp
    (sEquiv attData_nonagon (hN_nonagon le_rfl)).left_inv.symm
  rw [ContinuousMap.comp_id] at h
  exact h

/-- A chosen equivalence `B'_{10}(r₉) ≃ Y^{(9)}_0` as in `exists_hequiv_Y9zero`. -/
def eqvNineZero : BLaw 3 10 α9 (NoPairCov 7) ≃ₕ Y9zero := exists_hequiv_Y9zero.choose

theorem eqvNineZero_forgetRel (z : BLaw 3 10 α9 condNine) :
    eqvNineZero (forgetRel relCond_nonagon z) =
      attIn (SStar attData_nonagon.inj) fNine (eqvNine z) :=
  exists_hequiv_Y9zero.choose_spec z

/-- **`B_{10}(r₉) ≃ Y^{(9)}`** (Proposition `prop:fourth`), extending `B'_{10}(r₉) ≃ Y^{(9)}_0`. -/
theorem exists_hequiv_Y9 :
    ∃ e : (BLaw 3 10 α9 fun _ => True) ≃ₕ Y9,
      ∀ z, e (forgetC z) = attIn (SStar attData_stack.inj) fStackZero (eqvNineZero z) := by
  refine exists_hequiv_attSp attData_stack (hN_stack (by norm_num)) (isPushout_stack 10)
    eqvNineZero fStackZero ?_
  have hEq : eqvNineZero.toFun.comp (lawC bandParam_nine attData_stack attCond_stack cAdm_nine7) =
      ((attIn (SStar attData_nonagon.inj) fNine).comp eqvNine.toFun).comp (lawCStackIn 10) := by
    ext a
    change eqvNineZero (lawC bandParam_nine attData_stack attCond_stack cAdm_nine7 a) = _
    rw [← forgetRel_lawCStackIn, eqvNineZero_forgetRel]
    rfl
  rw [hEq]
  have h := (ContinuousMap.Homotopic.refl (((attIn (SStar attData_nonagon.inj) fNine).comp
    eqvNine.toFun).comp (lawCStackIn 10))).comp
    (sEquiv attData_stack (hN_stack (by norm_num))).left_inv.symm
  rw [ContinuousMap.comp_id] at h
  exact h

/-! ## Padding at `r₉` -/

theorem forgetRel_pad (N : ℕ) (z : BLaw 3 N α9 condNine) :
    BLaw.pad bandParam_nine (forgetRel relCond_nonagon z) =
      forgetRel relCond_nonagon (BLaw.pad bandParam_nine z) := by
  induction z using BLaw.ind with
  | h z => exact BLaw.mk_eq_mk_iff.mpr rfl

/-- **Padding on `B'_N(r₉)` is a homotopy equivalence** for `N ≥ 10`. -/
theorem exists_pad_noPairCov7 (N : ℕ) (hN : 10 ≤ N) :
    ∃ e : BLaw 3 N α9 (NoPairCov 7) ≃ₕ BLaw 3 (N + 1) α9 (NoPairCov 7),
      e.toFun = BLaw.pad bandParam_nine := by
  refine exists_pad_hequiv bandParam_nine attData_nonagon (hN_nonagon hN) (isPushout_nonagon N)
    (isPushout_nonagon (N + 1)) (BLaw.pad bandParam_nine) (exists_pad_condNine N (by omega))
    (BLaw.pad bandParam_nine) (fun s => ?_) (fun z => forgetRel_pad N z) (fun d => ?_)
  · apply forgetC_injective
    rw [forgetC_lawCRel, forgetC_pad, forgetC_lawCRel]
    exact lawD_padD bandParam_nine s.1
  · apply forgetC_injective
    rw [forgetC_pad, forgetC_lawDRel, forgetC_lawDRel]
    exact (lawD_padD bandParam_nine d).symm

/-- **Padding `B_N(r₉) → B_{N+1}(r₉)` is a homotopy equivalence** for `N ≥ 10` (Proposition
`prop:fourth`, last assertion). -/
theorem exists_pad_nine (N : ℕ) (hN : 10 ≤ N) :
    ∃ e : (BLaw 3 N α9 fun _ => True) ≃ₕ BLaw 3 (N + 1) α9 fun _ => True,
      e.toFun = BLaw.pad bandParam_nine := by
  refine exists_pad_hequiv bandParam_nine attData_stack (hN_stack (by omega)) (isPushout_stack N)
    (isPushout_stack (N + 1)) (BLaw.pad bandParam_nine) (exists_pad_noPairCov7 N hN)
    (BLaw.pad bandParam_nine) (fun s => ?_) (fun z => (forgetC_pad bandParam_nine z).symm)
    (fun d => (lawD_padD bandParam_nine d).symm)
  apply forgetC_injective
  rw [forgetC_lawC, forgetC_pad, forgetC_lawC]
  exact lawD_padD bandParam_nine s.1

/-- Padding `B_{10}(r₉) → B_N(r₉)` is a homotopy equivalence preserving laws. -/
theorem exists_pad_nine_key (N : ℕ) (hN : 10 ≤ N) :
    ∃ e : (BLaw 3 10 α9 fun _ => True) ≃ₕ (BLaw 3 N α9 fun _ => True),
      ∀ q, (e.toFun q).key = q.key := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨ContinuousMap.HomotopyEquiv.refl _, fun _ => rfl⟩
  | succ N hN ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨p, hp⟩ := exists_pad_nine N hN
    refine ⟨e.trans p, fun q => ?_⟩
    change (p.toFun (e.toFun q)).key = q.key
    rw [hp, BLaw.key_pad, he]

/-- **The law-space data at `r₉`**: padding equivalences for `N ≥ 10` and
`B_{10}(r₉) ≃ Y^{(9)}`. -/
theorem s2LawModel_nine : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y9 := by
  refine ⟨10, by norm_num, fun N hN => exists_pad_nine N hN, ?_⟩
  obtain ⟨e, -⟩ := exists_hequiv_Y9
  exact ⟨e⟩

end SphericalRips.Marked
