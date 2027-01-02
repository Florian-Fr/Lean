import SphericalRips.RipsMarkedCopy
import SphericalRips.RipsRightStar
import SphericalRips.RipsS2TypesLevels

/-!
# The heptagonal attachment: `B_N(r₇) ≃ Y^{(7)}`

Manuscript, §"The heptagonal attachment", Proposition `prop:third`, in the non-merging law spaces
`B'_N` on `S²` (closed pair bound `-cos r₇ = a₇`). Let `B^{(7)}_N(t)` be the laws whose support
contains no pair-covering set of `8` points (`condSeven`).

* `attData_seven`, `attCond_seven`: the regular heptagonal pyramid `P₇` satisfies the
  hypotheses of Lemma `lem:attach` for `condSeven` at `r₇` (Lemmas `lem:pyramid`,
  `lem:paircovering`, `lem:firstoccur`, and a reflection of determinant `-1`);
  `rigidModel_seven`: it is a rigid model in the sense of Proposition `prop:right`.
* `exists_hequiv_condSeven_Y3`: for `N ≥ 6`, `B^{(7)}_N(r₇) ≃ Y^{(5)} = Y_3` (the descent of
  Proposition `prop:third`, the passage right of `r₅ = r*_2`, and Theorem `thm:second`'s
  attachment `B'_N(r₅) ≃ Y_3`), and padding on `B^{(7)}_N(r₇)` is a homotopy equivalence.
* **`Y7 = Y^{(5)} ∪_{f₇} D₇`** with `D₇ = SO(3) ×_{C₇} P₇`, where `f₇` is the boundary law map
  followed by a chosen (`Classical.choice`) equivalence `B^{(7)}_8(r₇) ≃ Y^{(5)}`; as in the
  manuscript, where `f₇` involves a homotopy inverse, the homotopy type of `Y^{(7)}` does not
  depend on the choice (`exists_hequiv_Y7`).
* **`exists_hequiv_Y7`**: `B_8(r₇) ≃ Y^{(7)}`, extending the equivalence on `B^{(7)}_8(r₇)`, and
  **`exists_pad_seven`**: padding `B_N(r₇) → B_{N+1}(r₇)` is a homotopy equivalence for `N ≥ 8`.
* **`s2LawModel_seven`**: the law-space data `S2LawModel (rP 7) _ Y7`;
  `exists_right_seven`: Proposition `prop:right` at `r₇` (`P₇` is the only rigid configuration
  there); **`s2LevelData_seven`**: the level data `S2LevelData (rP 7) Y7` of Corollary
  `cor:rightplateau`; `s2RightModel_seven`: `VR(S²; r) ≃ S² ∗ Y^{(7)}` just right of `r₇`, for
  `Y^{(7)}` of CW homotopy type.
-/

noncomputable section

open Finset Topology Real CategoryTheory
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.Marked

open SphericalRips.Attach SphericalRips.Law

/-! ## Homotopy equivalences conjugate to one another -/

/-- A map that is conjugate, through homotopy equivalences, to a homotopy equivalence is a
homotopy equivalence. -/
theorem exists_hequiv_of_conj {A A' B B' : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] {F : C(A, B)} {F' : C(A', B')}
    (hF : ∃ e : A ≃ₕ B, e.toFun = F) (hF' : ∃ e : A' ≃ₕ B', e.toFun = F') {p : C(A, A')}
    (hp : ∃ e : A ≃ₕ A', e.toFun = p) (q : C(B, B')) (hq : q.comp F = F'.comp p) :
    ∃ e : B ≃ₕ B', e.toFun = q := by
  obtain ⟨eF, rfl⟩ := hF
  obtain ⟨eF', rfl⟩ := hF'
  obtain ⟨ep, rfl⟩ := hp
  refine hequiv_of_homotopic' (eF.symm.trans (ep.trans eF')) q ?_
  have h1 := (ContinuousMap.Homotopic.refl q).comp eF.right_inv.symm
  rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc, hq] at h1
  exact h1

/-! ## The heptagonal pyramid at `r₇` -/

/-- The closed pair bound `-cos r₇ = a₇`. -/
abbrev α7 : ℝ := -cos (rP 7)

theorem α7_eq : α7 = aP 7 := by rw [α7, cos_rP (by norm_num), neg_neg]

theorem bandParam_seven : BandParam 3 α7 := bandParam_rP (by norm_num)

theorem pyramid7_pairBound : PairBound (pyramid 7) α7 := by
  rw [α7_eq]; exact pyramid_pairBound (by decide) (by norm_num)

theorem pyramid7_rigid : Rigid (pyramid 7) α7 := by
  rw [α7_eq]; exact pyramid_rigid (by decide) (by norm_num)

theorem fullPosSpan_pyramid7 : FullPosSpan (pyramid 7) :=
  fullPosSpan_of_pairCovering (pairCovering_pyramid (by decide) (by norm_num))
    (i := none) (j := some 0) fun h => by
      have := pyramid_injective (p := 7) (by norm_num) h; simp at this

/-- **The standing data of the heptagonal pyramid at `r₇`.** -/
theorem attData_seven : AttData 3 α7 (pyramid 7) :=
  attData_of (pyramid_injective (by norm_num)) (pyramid_unit (by norm_num)) pyramid7_pairBound
    bandParam_seven.1 fullPosSpan_pyramid7

/-- At `r₇` a band tuple fails `condSeven` exactly when its points contain a copy of `P₇`. -/
theorem not_condSeven_iff_band {N : ℕ} (x : Fin N → Eu 3) (hx : x ∈ bandTup 3 (Fin N) α7) :
    ¬ condSeven (univ.image x) ↔ ∃ T ⊆ univ.image x, IsCopyOf (pyramid 7) T :=
  not_condSeven_iff_uncond (points_of_mem_bandTup hx).1 (points_of_mem_bandTup hx).2

/-- **The hypotheses of Lemma `lem:attach` for `P₇` and `condSeven` at `r₇`.** -/
theorem attCond_seven : AttCond condSeven (pyramid 7) α7 := by
  obtain ⟨s, hs, hdet⟩ := exists_pyramidSymm_det_neg (p := 7) (by decide) (by norm_num)
  exact attCond_of_copy (pyramid_injective (by norm_num)) pyramid7_rigid hs hdet
    fun x hx => not_condSeven_iff_band x hx

theorem card_pyramid7 : Fintype.card (Option (Fin 7)) = 8 := by simp

/-- The labelling of `P₇` by `Fin 8`. -/
def eSevenIdx : Option (Fin 7) ≃ Fin 8 := Fintype.equivFinOfCardEq card_pyramid7

/-- **`r₇` is a rigid level** for `condSeven`: the tuples with full positive span failing it are
exactly the congruent copies of `P₇` (input of Proposition `prop:right` at `r₇`). -/
theorem rigidModel_seven :
    RigidModel 3 8 α7 condSeven (fun a => pyramid 7 (eSevenIdx.symm a)) := by
  obtain ⟨s, hs, hdet⟩ := exists_pyramidSymm_det_neg (p := 7) (by decide) (by norm_num)
  exact rigidModel_of_attCond eSevenIdx bandParam_seven attData_seven attCond_seven hs hdet

theorem cAdm_seven {N : ℕ} : CAdm 3 N α7 condSeven := cAdm_condSeven bandParam_seven

theorem hN_seven {N : ℕ} (hN : 8 ≤ N) : Fintype.card (Option (Fin 7)) ≤ N := by
  rw [card_pyramid7]; exact hN

/-! ## `B^{(7)}_N(r₇) ≃ Y^{(5)}` -/

/-- The scale slightly right of `r₅ = r*_2` used for the comparison. -/
def tFive : ℝ :=
  min (rStar (1 + 1) + (bLaw_right_rStar (k := 1) le_rfl).choose / 2) ((rP 5 + rP 7) / 2)

theorem rStar_two_eq : rStar (1 + 1) = rP 5 := rP_five.symm

theorem tFive_spec :
    rStar (1 + 1) < tFive ∧ tFive < rStar (1 + 1) + (bLaw_right_rStar (k := 1) le_rfl).choose ∧
      rP 5 < tFive ∧ tFive < rP 7 := by
  have hε := (bLaw_right_rStar (k := 1) le_rfl).choose_spec.1
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h1 := min_le_left (rStar (1 + 1) + (bLaw_right_rStar (k := 1) le_rfl).choose / 2)
    ((rP 5 + rP 7) / 2)
  have h2 := min_le_right (rStar (1 + 1) + (bLaw_right_rStar (k := 1) le_rfl).choose / 2)
    ((rP 5 + rP 7) / 2)
  have h3 : rStar (1 + 1) < tFive := lt_min (by linarith) (by rw [rStar_two_eq]; linarith)
  refine ⟨h3, by simp only [tFive]; linarith, by rw [← rStar_two_eq]; exact h3,
    by simp only [tFive]; linarith⟩

theorem tFive_pos : 0 < tFive := by
  linarith [tFive_spec.2.2.1, rP_pos (p := 5) (by norm_num)]

theorem bandParam_rStar2 : BandParam 3 (-cos (rStar (1 + 1))) := bandParam_αs 1

theorem bandParam_tFive : BandParam 3 (-cos tFive) :=
  bandParam_s2' (by linarith [tFive_spec.2.2.1, rP_gt_pi_div_two (p := 5) (by norm_num)])
    (by linarith [tFive_spec.2.2.2, rP_lt_two_pi_div_three (p := 7) (by norm_num)])

theorem le_rStar2_tFive : -cos (rStar (1 + 1)) ≤ -cos tFive :=
  neg_cos_le' (rStar_pos _) tFive_spec.1.le
    (by linarith [tFive_spec.2.2.2, rP_lt_pi (p := 7) (by norm_num)])

theorem le_tFive_seven : -cos tFive ≤ α7 :=
  neg_cos_le_of_le tFive_pos.le tFive_spec.2.2.2.le (rP_lt_pi (by norm_num)).le

/-- The comparison map `B_N(r₅) → B^{(7)}_N(r₇)`: the level inclusion to `t₅ ∈ (r₅, r₇)`, the
identification `B_N(t₅) = B^{(7)}_N(t₅)`, and the level inclusion to `r₇`. -/
def compSeven (N : ℕ) :
    C(BLaw 3 N (-cos (rStar (1 + 1))) fun _ => True, BLaw 3 N α7 condSeven) :=
  ((BLaw.mono le_tFive_seven).comp
    (bLawCondSevenHomeo katzTiling N tFive_pos.le tFive_spec.2.2.2 :
      C(BLaw 3 N (-cos tFive) (fun _ => True), BLaw 3 N (-cos tFive) condSeven))).comp
    (BLaw.mono le_rStar2_tFive)

theorem exists_hequiv_compSeven (N : ℕ) : ∃ e : (BLaw 3 N (-cos (rStar (1 + 1))) fun _ => True) ≃ₕ
    BLaw 3 N α7 condSeven, e.toFun = compSeven N := by
  obtain ⟨e₁, he₁⟩ := (bLaw_right_rStar (k := 1) le_rfl).choose_spec.2.2 N tFive tFive_spec.1
    tFive_spec.2.1 le_rStar2_tFive
  obtain ⟨e₂, he₂⟩ := prop_third_inclusion_uncond tFive_spec.2.2.1 tFive_spec.2.2.2
    tFive_spec.2.2.2.le (rP_lt_rP (by norm_num) (by norm_num)) N
  refine ⟨e₁.trans e₂, ?_⟩
  change e₂.toFun.comp e₁.toFun = _
  rw [he₁, he₂]
  rfl

/-- The identification `B_N(t) = B^{(7)}_N(t)` commutes with padding. -/
theorem homeoSeven_pad (N : ℕ) (w : BLaw 3 N (-cos tFive) fun _ => True) :
    (bLawCondSevenHomeo katzTiling (N + 1) tFive_pos.le tFive_spec.2.2.2 :
      C(BLaw 3 (N + 1) (-cos tFive) (fun _ => True), BLaw 3 (N + 1) (-cos tFive) condSeven))
      (BLaw.pad bandParam_tFive w) =
    BLaw.pad bandParam_tFive ((bLawCondSevenHomeo katzTiling N tFive_pos.le tFive_spec.2.2.2 :
      C(BLaw 3 N (-cos tFive) (fun _ => True), BLaw 3 N (-cos tFive) condSeven)) w) := by
  induction w using BLaw.ind with
  | h z => exact BLaw.mk_eq_mk_iff.mpr rfl

theorem compSeven_pad (N : ℕ) (z : BLaw 3 N (-cos (rStar (1 + 1))) fun _ => True) :
    compSeven (N + 1) (BLaw.pad bandParam_rStar2 z) = BLaw.pad bandParam_seven (compSeven N z) := by
  simp only [compSeven, ContinuousMap.comp_apply]
  rw [← pad_mono bandParam_rStar2 bandParam_tFive, homeoSeven_pad,
    pad_mono bandParam_tFive bandParam_seven]

/-- **`B^{(7)}_N(r₇) ≃ Y^{(5)}`** for `N ≥ 6`. -/
theorem exists_hequiv_condSeven_Y3 (N : ℕ) (hN : 6 ≤ N) :
    Nonempty (BLaw 3 N α7 condSeven ≃ₕ Yd (k := 1) le_rfl) := by
  obtain ⟨e, -⟩ := exists_hequiv_compSeven N
  obtain ⟨eY, -⟩ := exists_homotopyEquiv_Yd (k := 1) le_rfl (N := N) hN
  exact ⟨e.symm.trans eY⟩

/-- **Padding on `B^{(7)}_N(r₇)` is a homotopy equivalence** for `N ≥ 6`. -/
theorem exists_pad_condSeven (N : ℕ) (hN : 6 ≤ N) :
    ∃ e : BLaw 3 N α7 condSeven ≃ₕ BLaw 3 (N + 1) α7 condSeven,
      e.toFun = BLaw.pad bandParam_seven :=
  exists_hequiv_of_conj (exists_hequiv_compSeven N) (exists_hequiv_compSeven (N + 1))
    (exists_homotopyEquiv_pad_rStar (k := 1) le_rfl (N := N) hN) _
    (ContinuousMap.ext fun z => (compSeven_pad N z).symm)

/-! ## The space `Y^{(7)}` -/

/-- A chosen equivalence `B^{(7)}_N(r₇) ≃ Y^{(5)}`. -/
def eqvSeven (N : ℕ) (hN : 6 ≤ N) : BLaw 3 N α7 condSeven ≃ₕ Yd (k := 1) le_rfl :=
  Classical.choice (exists_hequiv_condSeven_Y3 N hN)

/-- The boundary law map `S₇ → B^{(7)}_8(r₇)` of the heptagonal disk bundle. -/
def lawSSeven : C(SStar attData_seven.inj, BLaw 3 8 α7 condSeven) :=
  (lawC bandParam_seven attData_seven attCond_seven cAdm_seven).comp
    (unsplitS attData_seven (hN_seven le_rfl))

/-- **The attaching map `f₇ : S₇ → Y^{(5)}`**: the boundary law map followed by a chosen
(`Classical.choice`) equivalence `B^{(7)}_8(r₇) ≃ Y^{(5)}`. As in the manuscript, where `f₇`
involves a homotopy inverse, the homotopy type of `Y^{(7)}` does not depend on the choice
(`exists_hequiv_Y7`). -/
def fSeven : C(SStar attData_seven.inj, Yd (k := 1) le_rfl) :=
  (eqvSeven 8 (by norm_num)).toFun.comp lawSSeven

/-- **The space `Y^{(7)} = Y^{(5)} ∪_{f₇} D₇`**, `D₇ = SO(3) ×_{C₇} P₇`. -/
abbrev Y7 : Type := AttSp (SStar attData_seven.inj) fSeven

/-- The pushout `B_N(r₇) = B^{(7)}_N(r₇) ∪_{S_N} D_N` (Lemma `lem:attach` at `r₇`). -/
theorem isPushout_seven (N : ℕ) :
    IsPushout (TopCat.ofHom (snIncl attData_seven N))
      (TopCat.ofHom (lawC bandParam_seven attData_seven attCond_seven (cAdm_seven (N := N))))
      (TopCat.ofHom (lawD (pyramid 7) N α7)) (TopCat.ofHom forgetC) :=
  isPushout_attach (N := N) bandParam_seven attData_seven attCond_seven cAdm_seven
    hereditary_condSeven

/-- **`B_8(r₇) ≃ Y^{(7)}`** (Proposition `prop:third`), by an equivalence extending the fixed
equivalence `B^{(7)}_8(r₇) ≃ Y^{(5)}`. -/
theorem exists_hequiv_Y7 :
    ∃ e : (BLaw 3 8 α7 fun _ => True) ≃ₕ Y7,
      ∀ z, e (forgetC z) = attIn (SStar attData_seven.inj) fSeven (eqvSeven 8 (by norm_num) z) := by
  refine exists_hequiv_attSp attData_seven (hN_seven le_rfl) (isPushout_seven 8)
    (eqvSeven 8 (by norm_num)) fSeven ?_
  have h := (ContinuousMap.Homotopic.refl ((eqvSeven 8 (by norm_num)).toFun.comp
    (lawC bandParam_seven attData_seven attCond_seven cAdm_seven))).comp
    (sEquiv attData_seven (hN_seven le_rfl)).left_inv.symm
  rw [ContinuousMap.comp_id] at h
  exact h

/-- **Padding `B_N(r₇) → B_{N+1}(r₇)` is a homotopy equivalence** for `N ≥ 8` (Proposition
`prop:third`, last assertion). -/
theorem exists_pad_seven (N : ℕ) (hN : 8 ≤ N) :
    ∃ e : (BLaw 3 N α7 fun _ => True) ≃ₕ BLaw 3 (N + 1) α7 fun _ => True,
      e.toFun = BLaw.pad bandParam_seven := by
  refine exists_pad_hequiv bandParam_seven attData_seven (hN_seven hN) (isPushout_seven N)
    (isPushout_seven (N + 1)) (BLaw.pad bandParam_seven)
    (exists_pad_condSeven N (by omega)) (BLaw.pad bandParam_seven) (fun s => ?_)
    (fun z => (forgetC_pad bandParam_seven z).symm)
    (fun d => (lawD_padD bandParam_seven d).symm)
  apply forgetC_injective
  rw [forgetC_lawC, forgetC_pad, forgetC_lawC]
  exact lawD_padD bandParam_seven s.1

/-- **The law-space data at `r₇`** consumed by `thm_s2types_of_laws`: padding equivalences for
`N ≥ 8` and `B_8(r₇) ≃ Y^{(7)}`. -/
theorem s2LawModel_seven : S2LawModel (rP 7) (bandParam_rP (by norm_num)) Y7 := by
  refine ⟨8, by norm_num, fun N hN => exists_pad_seven N hN, ?_⟩
  obtain ⟨e, -⟩ := exists_hequiv_Y7
  exact ⟨e⟩

/-! ## Right of `r₇` -/

theorem zeta_two_lt_seven : zeta 2 < rP 7 := by
  have := zeta_lt_rStar (n := 2) (by norm_num)
  rw [← rP_five] at this
  linarith [rP_lt_rP (p := 5) (q := 7) (by norm_num) (by norm_num)]

theorem seven_add_lt : rP 7 + (rP 9 - rP 7) < zeta (2 - 1) := by
  rw [show (2 : ℕ) - 1 = 1 from rfl, zeta_one]
  linarith [rP_lt_two_pi_div_three (p := 9) (by norm_num)]

theorem bandParam_seven_nine {b : ℝ} (h1 : rP 7 ≤ b) (h2 : b < rP 9) : BandParam 3 (-cos b) :=
  bandParam_s2' (by linarith [rP_gt_pi_div_two (p := 7) (by norm_num)])
    (by linarith [rP_lt_two_pi_div_three (p := 9) (by norm_num)])

/-- **Proposition `prop:right` at `r₇`**: `B_N(r₇) ↪ B_N(b)` is a homotopy equivalence for
`r₇ < b < r₉` (the heptagonal pyramid is the only rigid configuration at `r₇`). -/
theorem exists_right_seven (N : ℕ) {b : ℝ} (h1 : rP 7 < b) (h2 : b < rP 9) :
    ∃ e : (BLaw 3 N α7 fun _ => True) ≃ₕ BLaw 3 N (-cos b) fun _ => True,
      e.toFun = BLaw.mono (neg_cos_le' (rP_pos (by norm_num)) h1.le
        (by linarith [rP_lt_pi (p := 9) (by norm_num)])) := by
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  exact bLaw_right_rigid (n := 2) (q := 8) (by norm_num) zeta_two_lt_seven
    seven_add_lt rigidModel_seven
    (fun N b h1 h2 => cAdm_condSeven (bandParam_seven_nine h1 (by linarith)))
    (fun N D h1 h2 => not_stationaryC_condSeven katzTiling (by linarith) (by linarith))
    (fun D h1 h2 => spectrum_free katzTiling (Or.inr ⟨h1, by linarith⟩)) N h1
    (by linarith)

/-- Padding `B_8(r₇) → B_N(r₇)` is a homotopy equivalence preserving laws. -/
theorem exists_pad_seven_key (N : ℕ) (hN : 8 ≤ N) :
    ∃ e : (BLaw 3 8 α7 fun _ => True) ≃ₕ (BLaw 3 N α7 fun _ => True),
      ∀ q, (e.toFun q).key = q.key := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨ContinuousMap.HomotopyEquiv.refl _, fun _ => rfl⟩
  | succ N hN ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨p, hp⟩ := exists_pad_seven N hN
    refine ⟨e.trans p, fun q => ?_⟩
    change (p.toFun (e.toFun q)).key = q.key
    rw [hp, BLaw.key_pad, he]

/-- **The hypotheses of Corollary `cor:rightplateau` at `r₇`** with `ε = r₉ - r₇`, `m = 8`. -/
theorem rightPlateauHyp_seven : RightPlateauHyp 2 (rP 7) (rP 9 - rP 7) 8 := by
  refine ⟨zeta_two_lt_seven, by linarith [rP_lt_pi (p := 9) (by norm_num)],
    fun b h1 h2 => bandParam_seven_nine h1 (by linarith), exists_pad_seven_key,
    fun N b h1 h2 => ?_⟩
  obtain ⟨e, he⟩ := exists_right_seven N h1 (by linarith)
  exact ⟨e, fun q => by rw [he, BLaw.key_mono]⟩

/-- **The level data at `r₇`**: `S2LevelData (rP 7) Y^{(7)}`. -/
theorem s2LevelData_seven : S2LevelData (rP 7) Y7 := by
  obtain ⟨e, -⟩ := exists_hequiv_Y7
  exact ⟨rP 9 - rP 7, by linarith [rP_lt_rP (p := 7) (q := 9) (by norm_num) (by norm_num)],
    8, rightPlateauHyp_seven, ⟨e⟩⟩

/-- **Right model at `r₇`**: if `Y^{(7)}` has CW homotopy type, then `VR(S²; r) ≃ S² ∗ Y^{(7)}`
just to the right of `r₇`. -/
theorem s2RightModel_seven (hY : TauCeti.CWType Y7) : S2RightModel (rP 7) Y7 :=
  s2RightModel_of_levelData s2LevelData_seven

end SphericalRips.Marked
