import SphericalRips.RipsRightMultiLevel
import SphericalRips.RipsS2TypesLevels

/-!
# Leaving `r₉` on `S²`

Manuscript, Proposition `prop:fourth` and Theorem `thm:s2types` at the level `r₉`. At the closed
bound `r₉` a set of points of `S²` fails the condition `condNine` exactly when it contains a copy
of the stacked configuration `Σ` or of the regular nonagon pyramid `P₉` (`not_condNine_iff`).
Both are rigid (Lemmas `lem:stack`, `lem:pyramid`), so a tuple failing `condNine` at `r₉` is a
copy of one of them, and they are not congruent (`10 ≠ 7` points). Hence:

* `rigidModelFamily_rP_nine`: `P₉` and `Σ` form a `RigidModelFamily` for `condNine` at `r₉`;
* `bLaw_right_rP_nine`: **Proposition `prop:right` at `r₉`**: `B'_N(r₉) ↪ B'_N(b)` is a homotopy
  equivalence for `b ∈ (r₉, r₉ + δ)` whenever no stationary diameter lies in `(r₉, r₉ + δ)`;
* `rightPlateauHyp_rP_nine_of`, `rightPlateauHyp_rP_nine`: the hypotheses `RightPlateauHyp` of
  Corollary `cor:rightplateau` at `r₉`, given that the padding inclusions
  `B'_N(r₉) ↪ B'_{N+1}(r₉)` are homotopy equivalences for `N ≥ m`;
* `rightPlateauS2_rP_nine`: Corollary `cor:rightplateau` on `S²` at `r₉` (the statement
  `RightPlateauS2` with `t = r₉`);
* `s2LevelData_rP_nine`, `s2RightModel_rP_nine`: the level data `S2LevelData` and the right
  model `S2RightModel` at `r₉` from the law-space model `S2LawModel`.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.Law

/-! ## Configurations relabeled by `Fin q` -/

section Relabel

variable {m q N : ℕ} {κ : Type*} {z : κ → Eu m}

/-- A rigid unit configuration at a nonnegative bound spans the space. -/
theorem spans_comp_of_rigid {a : ℝ} (ha : 0 ≤ a) (hz : ∀ k, ‖z k‖ = 1) (hr : Rigid z a)
    (e : κ ≃ Fin q) : Spans (z ∘ e.symm) := by
  intro u hu
  by_contra hu0
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set y := ‖u‖⁻¹ • u
  have hy : ‖y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hyz : ∀ k, ⟪y, z k⟫ = 0 := fun k => by
    have h := hu (e k)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
    rw [real_inner_smul_left, real_inner_comm, h, mul_zero]
  obtain ⟨k, hk⟩ := hr y hy fun k => by rw [hyz k]; linarith
  have h := hyz k
  rw [hk, real_inner_self_eq_norm_sq, hz k] at h
  norm_num at h

theorem bound_comp_of_pairBound {a : ℝ} (ha : 0 ≤ a) (hz : ∀ k, ‖z k‖ = 1) (hb : PairBound z a)
    (e : κ ≃ Fin q) (i j : Fin q) : -a ≤ ⟪(z ∘ e.symm) i, (z ∘ e.symm) j⟫ := by
  by_cases h : i = j
  · subst h
    rw [real_inner_self_eq_norm_sq, Function.comp_apply, hz, one_pow]; linarith
  · exact hb _ _ fun h' => h (e.symm.injective h')

/-- The set of points of a copy of an injective configuration is a congruent copy. -/
theorem isCopyOf_image_of_isModel (hinj : Function.Injective z) (e : κ ≃ Fin q)
    {y : Fin N → Eu m} (h : IsModel (z ∘ e.symm) y) : IsCopyOf z (univ.image y) := by
  obtain ⟨L, c, hc, hL⟩ := h
  have hmem : ∀ k, L (z k) ∈ univ.image y := fun k => by
    obtain ⟨i, hi⟩ := hc (e k)
    exact mem_image.mpr ⟨i, mem_univ _, by
      rw [hL i, Function.comp_apply, hi, Equiv.symm_apply_apply]⟩
  refine ⟨Equiv.ofBijective (fun k => ⟨L (z k), hmem k⟩)
    ⟨fun k k' hkk => hinj (L.injective (congrArg Subtype.val hkk)), fun ⟨v, hv⟩ => ?_⟩,
    L, fun k => rfl⟩
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  exact ⟨e.symm (c i), Subtype.ext (hL i).symm⟩

/-- A tuple whose points form a congruent copy of `z` is a copy of `z` with a surjective
labeling. -/
theorem isModel_of_copy (e : κ ≃ Fin q) {y : Fin N → Eu m} {T : Finset (Eu m)}
    (hT : IsCopyOf z T) (hsub : ∀ i, y i ∈ T) (hTy : T ⊆ univ.image y) :
    IsModel (z ∘ e.symm) y := by
  obtain ⟨f, L, hL⟩ := hT
  refine ⟨L, fun i => e (f.symm ⟨y i, hsub i⟩), fun a => ?_, fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_image.mp (hTy (f (e.symm a)).2)
    refine ⟨i, ?_⟩
    have : (⟨y i, hsub i⟩ : T) = f (e.symm a) := Subtype.ext hi
    simp only [this, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, hL, Equiv.apply_symm_apply]

/-- **A tuple in the band containing a copy of a rigid configuration is a copy of it.** -/
theorem isModel_of_copy_rigid {a : ℝ} (ha : 0 ≤ a) (hr : Rigid z a) (e : κ ≃ Fin q)
    {y : Fin N → Eu m} (hy : y ∈ bandTup m (Fin N) a) {T : Finset (Eu m)}
    (hT : IsCopyOf z T) (hTy : T ⊆ univ.image y) : IsModel (z ∘ e.symm) y := by
  refine isModel_of_copy e hT (fun i => hT.mem_of_rigid hr (hy.1 i) fun s hs => ?_) hTy
  obtain ⟨k, -, rfl⟩ := mem_image.mp (hTy hs)
  by_cases h : i = k
  · subst h; rw [real_inner_self_eq_norm_sq, hy.1 i, one_pow]; linarith
  · exact hy.2 i k h

end Relabel

/-! ## The nonagon pyramid and `Σ` as a rigid family -/

/-- The labels of the nonagon pyramid, numbered. -/
def pyrIdx : Option (Fin 9) ≃ Fin 10 := Fintype.equivFinOfCardEq (by simp)

/-- The labels of `Σ`, numbered. -/
def stackIdx : StackIdx ≃ Fin 7 := Fintype.equivFinOfCardEq card_stackIdx

/-- The two rigid configurations at `r₉`: the nonagon pyramid `P₉` and the stacked
configuration `Σ`. -/
def nineModels : Fin 2 → Σ q : ℕ, Fin q → Eu 3 :=
  ![⟨10, pyramid 9 ∘ pyrIdx.symm⟩, ⟨7, stack ∘ stackIdx.symm⟩]

theorem neg_cos_rP_nine : -cos (rP 9) = aP 9 := by rw [cos_rP (by norm_num), neg_neg]

/-- **`P₉` and `Σ` are a rigid family for `condNine` at `r₉`**: a tuple with pair bound `r₉`
failing `condNine` is a copy of one of them (`not_condNine_iff`, rigidity), their copies fail
`condNine` (they are pair-covering), and they are not congruent. -/
theorem rigidModelFamily_rP_nine : RigidModelFamily 3 (-cos (rP 9)) condNine nineModels := by
  have ha := (aP_pos (p := 9) (by norm_num)).le
  have hpu : ∀ k, ‖pyramid 9 k‖ = 1 := pyramid_unit (by norm_num)
  have hsu : ∀ k, ‖stack k‖ = 1 := stack_unit
  have hpi : Function.Injective (pyramid 9) := pyramid_injective (by norm_num)
  have hpr : Rigid (pyramid 9) (aP 9) := pyramid_rigid (by decide) (by norm_num)
  have hpb : PairBound (pyramid 9) (aP 9) := pyramid_pairBound (by decide) (by norm_num)
  have hcp : ∀ {N : ℕ} (y : Fin N → Eu 3), IsModel (pyramid 9 ∘ pyrIdx.symm) y →
      IsCopyOf (pyramid 9) (univ.image y) := fun y h => isCopyOf_image_of_isModel hpi _ h
  have hcs : ∀ {N : ℕ} (y : Fin N → Eu 3), IsModel (stack ∘ stackIdx.symm) y →
      IsCopyOf stack (univ.image y) := fun y h => isCopyOf_image_of_isModel stack_injective _ h
  refine ⟨Fin.forall_fin_two.mpr ⟨spans_comp_of_rigid ha hpu hpr _,
      spans_comp_of_rigid ha hsu stack_rigid _⟩,
    Fin.forall_fin_two.mpr ⟨fun a => hpu _, fun a => hsu _⟩,
    Fin.forall_fin_two.mpr ⟨fun a b => ?_, fun a b => ?_⟩,
    Fin.forall_fin_two.mpr ⟨hpi.comp pyrIdx.symm.injective,
      stack_injective.comp stackIdx.symm.injective⟩,
    Fin.forall_fin_two.mpr ⟨fun y h hC => ?_, fun y h hC => ?_⟩,
    fun y hy _ hC => ?_, ?_⟩
  · rw [neg_cos_rP_nine]; exact bound_comp_of_pairBound ha hpu hpb _ a b
  · rw [neg_cos_rP_nine]; exact bound_comp_of_pairBound ha hsu stack_pairBound _ a b
  · exact hC.2 _ subset_rfl (by rw [(hcp y h).card]; simp)
      (copy_pyramid_pairCovering (by decide) (by norm_num) (hcp y h))
  · exact hC.1 _ subset_rfl (by rw [(hcs y h).card, card_stackIdx])
      (copy_stack_pairCovering (hcs y h))
  · obtain ⟨hunit, hb⟩ := points_of_mem_bandTup hy
    rw [neg_cos_rP_nine] at hy
    rcases (not_condNine_iff_uncond hunit hb).mp hC with ⟨T, hTy, hT⟩ | ⟨T, hTy, hT⟩
    · exact ⟨1, isModel_of_copy_rigid ha stack_rigid _ hy hT hTy⟩
    · exact ⟨0, isModel_of_copy_rigid ha hpr _ hy hT hTy⟩
  · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h,
      fun _ N y h h' => ?_⟩, Fin.forall_fin_two.mpr ⟨fun _ N y h h' => ?_,
      fun h => absurd rfl h⟩⟩
    · have h1 := (hcp y h).card
      rw [(hcs y h').card, card_stackIdx] at h1
      simp at h1
    · have h1 := (hcs y h).card
      rw [(hcp y h').card, card_stackIdx] at h1
      simp at h1

/-! ## Proposition `prop:right` at `r₉` -/

theorem zeta_two_lt_rP_nine : zeta 2 < rP 9 := by
  rw [← rP_three]; exact rP_lt_rP (by norm_num) (by norm_num)

theorem zeta_two_sub_one : zeta (2 - 1) = 2 * π / 3 := zeta_one

/-- **Proposition `prop:right` at `r₉`** (non-merging law spaces): if `r₉ + δ < 2π/3` and no
stationary diameter lies in `(r₉, r₉ + δ)`, then `B'_N(r₉) ↪ B'_N(b)` is a homotopy equivalence
for every `N` and every `b ∈ (r₉, r₉ + δ)`. -/
theorem bLaw_right_rP_nine {δ : ℝ} (hδb : rP 9 + δ < 2 * π / 3)
    (hno : ∀ D, rP 9 < D → D < rP 9 + δ → ¬ StationaryDiam 2 D) (N : ℕ) {b : ℝ}
    (htb : rP 9 < b) (hb : b < rP 9 + δ) (h : -cos (rP 9) ≤ -cos b) :
    ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ (BLaw 3 N (-cos b) fun _ => True),
      e.toFun = BLaw.mono h := by
  have hz := zeta_two_lt_rP_nine
  have hδz : rP 9 + δ < zeta (2 - 1) := by rw [zeta_two_sub_one]; exact hδb
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  exact bLaw_right_rigidFamily (n := 2) (by norm_num) hz hδz rigidModelFamily_rP_nine
    (fun N b h1 h2 => cAdm_condNine (bandParam_of_mem (n := 2) (by norm_num) (hz.trans_le h1)
      (h2.trans hδz)))
    (fun N D h1 h2 => not_stationaryC_condNine katzTiling hno (h79.trans_le h1) h2) hno N htb hb

/-! ## Corollary `cor:rightplateau` at `r₉` -/

/-- Padding equivalences `B'_N(t) ≃ B'_{N+1}(t)` for `N ≥ m` give law-preserving equivalences
`B'_m(t) ≃ B'_N(t)` for `N ≥ m`. -/
theorem exists_pad_key {t : ℝ} (hα : BandParam 3 (-cos t)) {m : ℕ}
    (hpad : ∀ N, m ≤ N → ∃ e : (BLaw 3 N (-cos t) fun _ => True) ≃ₕ
      (BLaw 3 (N + 1) (-cos t) fun _ => True), e.toFun = BLaw.pad hα) (N : ℕ) (hN : m ≤ N) :
    ∃ e : (BLaw 3 m (-cos t) fun _ => True) ≃ₕ (BLaw 3 N (-cos t) fun _ => True),
      ∀ q, (e.toFun q).key = q.key := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨ContinuousMap.HomotopyEquiv.refl _, fun _ => rfl⟩
  | succ N hN ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨p, hp⟩ := hpad N hN
    refine ⟨e.trans p, fun q => ?_⟩
    change (p.toFun (e.toFun q)).key = q.key
    rw [hp, BLaw.key_pad, he]

/-- **The hypotheses of Corollary `cor:rightplateau` at `r₉`**, for every `δ > 0` with
`r₉ + δ < 2π/3` and no stationary diameter in `(r₉, r₉ + δ)`, given that the padding inclusions
`B'_N(r₉) ↪ B'_{N+1}(r₉)` are homotopy equivalences for `N ≥ m`. -/
theorem rightPlateauHyp_rP_nine_of {δ : ℝ} (hδb : rP 9 + δ < 2 * π / 3)
    (hno : ∀ D, rP 9 < D → D < rP 9 + δ → ¬ StationaryDiam 2 D)
    (hα : BandParam 3 (-cos (rP 9))) {m : ℕ}
    (hpad : ∀ N, m ≤ N → ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ
      (BLaw 3 (N + 1) (-cos (rP 9)) fun _ => True), e.toFun = BLaw.pad hα) :
    RightPlateauHyp 2 (rP 9) δ m := by
  have hz := zeta_two_lt_rP_nine
  have hδz : rP 9 + δ < zeta (2 - 1) := by rw [zeta_two_sub_one]; exact hδb
  refine ⟨hz, by linarith [pi_pos], fun b h1 h2 => bandParam_of_mem (n := 2) (by norm_num)
    (hz.trans_le h1) (h2.trans hδz), fun N hN => exists_pad_key hα hpad N hN,
    fun N b hb hbδ => ?_⟩
  obtain ⟨e, he⟩ := bLaw_right_rP_nine hδb hno N hb hbδ
    (neg_cos_le' (rP_pos (by norm_num)) hb.le (by linarith [pi_pos]))
  exact ⟨e, fun q => by rw [he, BLaw.key_mono]⟩

/-- **The hypotheses of Corollary `cor:rightplateau` at `r₉`** with `ε = η₉`, given that the
padding inclusions `B'_N(r₉) ↪ B'_{N+1}(r₉)` are homotopy equivalences for `N ≥ m`. -/
theorem rightPlateauHyp_rP_nine (hα : BandParam 3 (-cos (rP 9))) {m : ℕ}
    (hpad : ∀ N, m ≤ N → ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ
      (BLaw 3 (N + 1) (-cos (rP 9)) fun _ => True), e.toFun = BLaw.pad hα) :
    ∃ ε > 0, rP 9 + ε < 2 * π / 3 ∧ RightPlateauHyp 2 (rP 9) ε m := by
  obtain ⟨η, hη, hηb, hno⟩ := exists_eta_nine_uncond
  exact ⟨η, hη, hηb, rightPlateauHyp_rP_nine_of hηb hno hα hpad⟩

/-- **Corollary `cor:rightplateau` on `S²` at `r₉`** (the statement `RightPlateauS2` at the level
`t = r₉`): let `r₉ + δ < 2π/3` with no stationary diameter in `(r₉, r₉ + δ)`, let the padding
inclusions `B'_N(r₉) ↪ B'_{N+1}(r₉)` be homotopy equivalences for `N ≥ m`, and let `B'_m(r₉)` be
homotopy equivalent to a space `Y` of CW homotopy type. Then `VR(S²; r) ≃ S² ∗ Y` just to the
right of `r₉`. -/
theorem rightPlateauS2_rP_nine (δ : ℝ) (Y : Type) [TopologicalSpace Y] (hδ : 0 < δ)
    (hδb : rP 9 + δ < 2 * π / 3) (hno : ∀ D, rP 9 < D → D < rP 9 + δ → ¬ StationaryDiam 2 D)
    (hY : TauCeti.CWType Y) (hα : BandParam 3 (-cos (rP 9))) (m : ℕ)
    (hpad : ∀ N, m ≤ N → ∃ e : (BLaw 3 N (-cos (rP 9)) fun _ => True) ≃ₕ
      (BLaw 3 (N + 1) (-cos (rP 9)) fun _ => True), e.toFun = BLaw.pad hα)
    (he : Nonempty ((BLaw 3 m (-cos (rP 9)) fun _ => True) ≃ₕ Y)) :
    S2RightModel (rP 9) Y := by
  obtain ⟨e⟩ := he
  exact s2RightModel_of_rightPlateauHyp (rightPlateauHyp_rP_nine_of hδb hno hα hpad) hδ e

/-- **The level data at `r₉`** from the law-space model at `r₉`. -/
theorem s2LevelData_rP_nine {Y : Type} [TopologicalSpace Y]
    (h : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y) : S2LevelData (rP 9) Y := by
  obtain ⟨m, -, hp, he⟩ := h
  obtain ⟨ε, hε, -, H⟩ := rightPlateauHyp_rP_nine _ hp
  exact ⟨ε, hε, m, H, he⟩

/-- **The homotopy type just to the right of `r₉`** from the law-space model at `r₉`, for a
space of CW homotopy type. -/
theorem s2RightModel_rP_nine {Y : Type} [TopologicalSpace Y] [TauCeti.CWType Y]
    (h : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y) : S2RightModel (rP 9) Y :=
  s2RightModel_of_levelData (s2LevelData_rP_nine h)

end SphericalRips.Law
