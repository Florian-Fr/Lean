import SphericalRips.RipsCircLawCond

/-!
# Proposition `prop:circle`(1): the circle law spaces at the scales `u_p`

Manuscript, Proposition `prop:circle`(1): *for odd `p ≥ 5` the inclusion
`C_N(u_{p-2}) ↪ C^{(p)}_N(u_p)` is a homotopy equivalence, and `C_N(u_p)` is the homotopy pushout
`C^{(p)}_N(u_p) ∪_{S°_p} D°_p`, with `D°_p = SO(2) ×_{C_p} P°_p` and `S°_p = SO(2) ×_{C_p} ∂P°_p`.*
Here `C_N(t)` is the non-merging law space `C'_N(t)` of the circle (`m = 2`) and `C^{(p)}_N(t)`
the one with condition `NoPairCov p`. The name `C'_N` is used for the circle case to avoid a clash
with the manuscript's `B'_N`, which denotes a different space of laws on `S²`.

* `circle_right`: `C_N(u_{p-2}) ↪ C_N(b)` is a homotopy equivalence for `u_{p-2} < b < u_p`
  (for `p = 5` from the triangle laws, Proposition `prop:initial`; for `p ≥ 7` from
  Proposition `prop:right` at the rigid bound `u_{p-2}` of the regular `(p-2)`-gon);
* `circIncl` and `circle_incl_hequiv`: the inclusion `C_N(u_{p-2}) ↪ C^{(p)}_N(u_p)` is a
  homotopy equivalence (with `C_N(b) = C^{(p)}_N(b)` for `b < u_p`, Lemma `lem:firstoccur`, and
  Proposition `prop:descent` for the condition `NoPairCov p`);
* `circle_isPushout`: `C_N(u_p)` is the strict pushout of `C^{(p)}_N(u_p) ← S_N → D_N` along the
  split-weight bundle pair `S_N ⊂ D_N` (Lemma `lem:attach` for the regular `p`-gon), where
  `S_N ⊂ D_N` is a cofibration homotopy equivalent to `S°_p ⊂ D°_p`;
* `circAttMap` and `circle_attach_hequiv`: the map `C^{(p)}_N(u_p) ∪_f D°_p → C_N(u_p)` from the
  attachment of `D°_p` itself along `f = lawC ∘ unsplit` is a homotopy equivalence (`N ≥ p`).
-/

noncomputable section

open Finset Topology Real CategoryTheory
open scoped RealInnerProductSpace

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom

/-! ## Two out of three for homotopy equivalences -/

section Hequiv

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem hequiv_comp {f : C(X, Y)} {g : C(Y, Z)} (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y,
    e.toFun = f) (hg : ∃ e : ContinuousMap.HomotopyEquiv Y Z, e.toFun = g) :
    ∃ e : ContinuousMap.HomotopyEquiv X Z, e.toFun = g.comp f := by
  obtain ⟨e1, rfl⟩ := hf
  obtain ⟨e2, rfl⟩ := hg
  exact ⟨e1.trans e2, rfl⟩

/-- If `f` and `g ∘ f` are homotopy equivalences, so is `g`. -/
theorem hequiv_of_comp_left {f : C(X, Y)} {g : C(Y, Z)}
    (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f)
    (hgf : ∃ e : ContinuousMap.HomotopyEquiv X Z, e.toFun = g.comp f) :
    ∃ e : ContinuousMap.HomotopyEquiv Y Z, e.toFun = g := by
  obtain ⟨e1, rfl⟩ := hf
  obtain ⟨e2, he2⟩ := hgf
  refine hequiv_of_homotopic (e1.symm.trans e2) g ?_
  change g.Homotopic (e2.toFun.comp e1.invFun)
  rw [he2, ContinuousMap.comp_assoc]
  have := (ContinuousMap.Homotopic.refl g).comp e1.right_inv
  simpa using this.symm

/-- If `g` and `g ∘ f` are homotopy equivalences, so is `f`. -/
theorem hequiv_of_comp_right {f : C(X, Y)} {g : C(Y, Z)}
    (hg : ∃ e : ContinuousMap.HomotopyEquiv Y Z, e.toFun = g)
    (hgf : ∃ e : ContinuousMap.HomotopyEquiv X Z, e.toFun = g.comp f) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f := by
  obtain ⟨e1, rfl⟩ := hg
  obtain ⟨e2, he2⟩ := hgf
  refine hequiv_of_homotopic (e2.trans e1.symm) f ?_
  change f.Homotopic (e1.invFun.comp e2.toFun)
  rw [he2, ← ContinuousMap.comp_assoc]
  have := e1.left_inv.comp (ContinuousMap.Homotopic.refl f)
  simpa using this.symm

/-- In a commutative square whose horizontal maps and left map are homotopy equivalences, the
right map is a homotopy equivalence. -/
theorem hequiv_square {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} {a : C(X, X')} {b : C(Y, Y')} (hsq : b.comp f = f'.comp a)
    (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f)
    (hf' : ∃ e : ContinuousMap.HomotopyEquiv X' Y', e.toFun = f')
    (ha : ∃ e : ContinuousMap.HomotopyEquiv X X', e.toFun = a) :
    ∃ e : ContinuousMap.HomotopyEquiv Y Y', e.toFun = b :=
  hequiv_of_comp_left hf (hsq ▸ hequiv_comp ha hf')

/-- A map with a homotopy-equivalence left inverse that is a homotopy equivalence. -/
theorem hequiv_of_leftInverse {f : C(X, Y)} {g : C(Y, X)}
    (hg : ∃ e : ContinuousMap.HomotopyEquiv Y X, e.toFun = g) (h : g.comp f = ContinuousMap.id X) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f :=
  hequiv_of_comp_right hg ⟨ContinuousMap.HomotopyEquiv.refl X, h.symm⟩

end Hequiv

/-! ## Right of `u_{p-2}` -/

section Right

variable {p : ℕ}

theorem uP_two_lt (hp5 : 5 ≤ p) : uP (p - 2) < uP p := uP_lt_uP (by omega) (by omega)

theorem odd_sub_two (hp : Odd p) (hp3 : 3 ≤ p) : Odd (p - 2) := by
  obtain ⟨k, rfl⟩ := hp; exact ⟨k - 1, by omega⟩

theorem bandParam_of_uP_le {b : ℝ} (hb1 : uP 3 ≤ b) (hb2 : b < π) : BandParam 2 (-cos b) :=
  bandParam_le ((pi_div_two_le_uP (by norm_num)).trans hb1) hb2

theorem not_stationaryDiam_of_mem {q : ℕ} (hq : Odd q) {D : ℝ} (h1 : uP q < D)
    (h2 : D < uP (q + 2)) : ¬ StationaryDiam 1 D := not_stationaryDiam_gap hq h1 h2

/-- The triangle step: `C_N(u₃) ↪ C_N(b)` is a homotopy equivalence for `u₃ < b < u₅`. -/
theorem circle_right_three {N : ℕ} (hN : 3 ≤ N) {b : ℝ} (hb1 : zeta 1 < b) (hb2 : b < uP 5)
    (h : -cos (zeta 1) ≤ -cos b) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (zeta 1)) fun _ => True)
      (BLaw 2 N (-cos b) fun _ => True), e.toFun = BLaw.mono h := by
  have h3 : uP 3 = zeta 1 := uP_three
  have hbπ : b < π := hb2.trans (uP_lt_pi (by norm_num))
  obtain ⟨ε, hε, -, htri⟩ := triangle_hequiv
  set c := min b (zeta 1 + ε) with hc
  have hζc : zeta 1 ≤ c := le_min hb1.le (by linarith)
  have hζc' : zeta 1 < c := lt_min hb1 (by linarith)
  have hcb : c ≤ b := min_le_left _ _
  have hζ0 : 0 ≤ zeta 1 := by rw [← h3]; exact (uP_pos (by norm_num)).le
  have h1 : -cos (zeta 1) ≤ -cos c := neg_cos_le_of_le hζ0 hζc (hcb.trans hbπ.le)
  have h2 : -cos c ≤ -cos b := neg_cos_le_of_le (hζ0.trans hζc) hcb hbπ.le
  -- the triangle laws at `u₃` and at `c`
  have hmono : ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (zeta 1)) fun _ => True)
      (BLaw 2 N (-cos c) fun _ => True), e.toFun = BLaw.mono h1 := by
    refine hequiv_of_comp_left (triangle_hequiv_crit hN) ?_
    obtain ⟨e, he⟩ := htri c hζc (min_le_right _ _) (hcb.trans hbπ.le) N hN
    exact ⟨e, by rw [he, mono_comp_triIncl]⟩
  -- descent from `c` to `b`
  have hdesc := bLaw_descent_true (n := 1) (lt_of_le_of_lt hζ0 hζc') hcb hbπ
    (bandParam_of_uP_le (h3 ▸ hζc) (hcb.trans_lt hbπ)) (bandParam_of_uP_le (h3 ▸ hζc.trans hcb) hbπ)
    (fun D hD1 hD2 => not_stationaryDiam_of_mem (q := 3) (by decide)
      (by rw [h3]; linarith) (by simpa using hD2.trans_lt hb2)) N
  obtain ⟨e, he⟩ := hequiv_comp hmono hdesc
  refine ⟨e, ?_⟩
  rw [he, BLaw.mono_comp]

/-- **Right of `u_{p-2}`** (Proposition `prop:circle`(1), first step): for odd `p ≥ 5`, `N ≥ 3`
and `u_{p-2} < b < u_p`, the inclusion `C_N(u_{p-2}) ↪ C_N(b)` is a homotopy equivalence. -/
theorem circle_right (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : 3 ≤ N) {b : ℝ}
    (hb1 : uP (p - 2) < b) (hb2 : b < uP p) (h : -cos (uP (p - 2)) ≤ -cos b) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP (p - 2))) fun _ => True)
      (BLaw 2 N (-cos b) fun _ => True), e.toFun = BLaw.mono h := by
  have hq := odd_sub_two hp (by omega)
  have hpq : p - 2 + 2 = p := by omega
  rcases (show p = 5 ∨ 7 ≤ p by obtain ⟨k, rfl⟩ := hp; omega) with rfl | hp7
  · generalize ht : uP (5 - 2) = t at hb1 h ⊢
    have ht' : t = zeta 1 := by rw [← ht]; exact uP_three
    subst ht'
    exact circle_right_three hN hb1 hb2 h
  · have hbπ : b < π := hb2.trans (uP_lt_pi (by omega))
    have ht : zeta 1 < uP (p - 2) := by rw [← uP_three]; exact uP_lt_uP (by norm_num) (by omega)
    have htε : uP (p - 2) + (uP p - uP (p - 2)) < zeta (1 - 1) := by
      rw [zeta_zero]; linarith [uP_lt_pi (p := p) (by omega)]
    have hb' : b < uP (p - 2) + (uP p - uP (p - 2)) := by linarith
    obtain ⟨e, he⟩ := bLaw_right_rigid (n := 1) le_rfl ht htε (rigidModel_poly hq (by omega))
      (fun N' b' h1 h2 => cAdm_noPairCov (bandParam_of_uP_le
        ((uP_le_uP (by norm_num) (by omega)).trans h1)
        (by linarith [uP_lt_pi (p := p) (by omega)])) (p - 2))
      (fun N' D h1 h2 => not_stationaryC_right hq (by omega) h1 (by rw [hpq]; linarith))
      (fun D h1 h2 => not_stationaryDiam_gap hq h1 (by rw [hpq]; linarith)) N hb1 hb'
    exact ⟨e, he⟩

end Right

/-! ## The inclusion `C_N(u_{p-2}) ↪ C^{(p)}_N(u_p)` -/

section Vals

variable {m N : ℕ} {α₁ α₂ α₃ : ℝ} {C : Finset (Eu m) → Prop}

/-- Forgetting the condition after imposing it at a lower level is the level inclusion. -/
theorem forgetC_mono_cond (hc : ∀ x ∈ bandTup m (Fin N) α₁, True → C (univ.image x))
    (h : α₁ ≤ α₂) (q : BLaw m N α₁ fun _ => True) :
    forgetC (BLaw.mono h (BLaw.cond hc q)) = BLaw.mono h q := by
  induction q using BLaw.ind with
  | h z => rfl

/-- Imposing the condition at an intermediate level gives the same inclusion. -/
theorem mono_cond_mono (h12 : α₁ ≤ α₂) (h23 : α₂ ≤ α₃) (h13 : α₁ ≤ α₃)
    (hc2 : ∀ x ∈ bandTup m (Fin N) α₂, True → C (univ.image x))
    (hc1 : ∀ x ∈ bandTup m (Fin N) α₁, True → C (univ.image x)) (q : BLaw m N α₁ fun _ => True) :
    BLaw.mono h23 (BLaw.cond hc2 (BLaw.mono h12 q)) = BLaw.mono h13 (BLaw.cond hc1 q) := by
  induction q using BLaw.ind with
  | h z => rfl

end Vals

section Incl

variable {p : ℕ}

theorem neg_cos_uP_le {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) : -cos (uP q) ≤ -cos (uP r) :=
  neg_cos_le_of_le (uP_pos hq).le (uP_le_uP (by omega) hqr) (uP_lt_pi (by omega)).le

theorem noPairCov_of_two (hp5 : 5 ≤ p) {N : ℕ} :
    ∀ x ∈ bandTup 2 (Fin N) (-cos (uP (p - 2))), True → NoPairCov p (univ.image x) :=
  fun _ hx _ => noPairCov_of_lt (by omega) (uP_pos (by omega)).le (uP_two_lt hp5) hx

/-- **The inclusion `C_N(u_{p-2}) ↪ C^{(p)}_N(u_p)`** (every law at the bound `u_{p-2}` has
property `NoPairCov p`). -/
def circIncl (hp5 : 5 ≤ p) (N : ℕ) :
    C(BLaw 2 N (-cos (uP (p - 2))) fun _ => True, BLaw 2 N (-cos (uP p)) (NoPairCov p)) :=
  (BLaw.mono (neg_cos_uP_le (by omega) (by omega))).comp (BLaw.cond (noPairCov_of_two hp5))

theorem circIncl_apply (hp5 : 5 ≤ p) {N : ℕ} (q : BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :
    circIncl hp5 N q = BLaw.mono (neg_cos_uP_le (by omega) (by omega))
      (BLaw.cond (noPairCov_of_two hp5) q) := rfl

theorem forgetC_circIncl (hp5 : 5 ≤ p) {N : ℕ} (q : BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :
    forgetC (circIncl hp5 N q) = BLaw.mono (neg_cos_uP_le (by omega) (by omega)) q :=
  forgetC_mono_cond _ _ q

/-- **`circIncl` is `K`-equivariant.** -/
theorem circIncl_rotB (hp5 : 5 ≤ p) {N : ℕ} (g : SOg 2)
    (q : BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :
    circIncl hp5 N (rotB g q) = rotB g (circIncl hp5 N q) := by
  induction q using BLaw.ind with
  | h z => rfl

theorem circIncl_kSmul (hp5 : 5 ≤ p) {N : ℕ} (k : SphericalRips.ModelHom.K)
    (q : BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :
    circIncl hp5 N (k • q) = k • circIncl hp5 N q := by
  rw [kSmul_def, kSmul_def]; exact circIncl_rotB hp5 _ q

/-- **Proposition `prop:circle`(1), first assertion**: for odd `p ≥ 5` and `N ≥ 3`, the
inclusion `C_N(u_{p-2}) ↪ C^{(p)}_N(u_p)` is a homotopy equivalence. -/
theorem circle_incl_hequiv (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : 3 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP (p - 2))) fun _ => True)
      (BLaw 2 N (-cos (uP p)) (NoPairCov p)), e.toFun = circIncl hp5 N := by
  set b := (uP (p - 2) + uP p) / 2 with hb
  have h2 := uP_two_lt hp5
  have hb1 : uP (p - 2) < b := by rw [hb]; linarith
  have hb2 : b < uP p := by rw [hb]; linarith
  have hpπ := uP_lt_pi (p := p) (by omega)
  have hb0 : 0 < b := (uP_pos (by omega)).trans hb1
  have hαb : BandParam 2 (-cos b) :=
    bandParam_of_uP_le ((uP_le_uP (by norm_num) (by omega)).trans hb1.le) (hb2.trans hpπ)
  have h1 : -cos (uP (p - 2)) ≤ -cos b :=
    neg_cos_le_of_le (uP_pos (by omega)).le hb1.le (hb2.trans hpπ).le
  have e1 := circle_right hp hp5 hN hb1 hb2 h1
  have hcond : ∀ x ∈ bandTup 2 (Fin N) (-cos b), (True ↔ NoPairCov p (univ.image x)) :=
    fun x hx => ⟨fun _ => noPairCov_of_lt (by omega) hb0.le hb2 hx, fun _ => trivial⟩
  have e2 : ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos b) fun _ => True)
      (BLaw 2 N (-cos b) (NoPairCov p)), e.toFun = BLaw.cond fun x hx => (hcond x hx).mp :=
    ⟨(bLawCondHomeo hcond).toHomotopyEquiv, rfl⟩
  have e3 := bLaw_descent_all (n := 1) hb0 hb2.le hpπ hαb (bandParam_uP (by omega))
    (hereditary_noPairCov p) (fun N' => cAdm_noPairCov (bandParam_uP (by omega)) p)
    (fun N' D hD1 hD2 => not_stationaryC_left hp hp5 (hb1.trans_le hD1) hD2) N
  obtain ⟨e, he⟩ := hequiv_comp (hequiv_comp e1 e2) e3
  refine ⟨e, ?_⟩
  rw [he]
  ext q
  exact mono_cond_mono (m := 2) h1 (neg_cos_le_of_le hb0.le hb2.le hpπ.le)
    (neg_cos_uP_le (by omega) (by omega)) (fun x hx => (hcond x hx).mp) (noPairCov_of_two hp5) q

/-- The triangle laws at the bound `u₃` (`= ζ₁`), in the form used by `circIncl`. -/
theorem triangle_hequiv_three {N : ℕ} (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ -cos (uP 3)) :
    ∃ e : ContinuousMap.HomotopyEquiv (SphericalRips.ModelHom.K ⧸ SphericalRips.ModelHom.C3)
      (BLaw 2 N (-cos (uP 3)) fun _ => True), e.toFun = triIncl hN hα := by
  generalize ht : uP 3 = t at hα ⊢
  have ht' : t = zeta 1 := by rw [← ht]; exact uP_three
  subst ht'
  exact triangle_hequiv_crit hN

/-- **The circle of triangle laws in `C^{(5)}_N(u₅)`**: the `K`-equivariant map
`K ⧸ C₃ → C^{(5)}_N(u₅)`, `[k] ↦ k • t₀`, is a homotopy equivalence (`N ≥ 3`). -/
theorem orbit_five_hequiv {N : ℕ} (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ -cos (uP 3)) :
    ∃ e : ContinuousMap.HomotopyEquiv (SphericalRips.ModelHom.K ⧸ SphericalRips.ModelHom.C3)
      (BLaw 2 N (-cos (uP 5)) (NoPairCov 5)),
      e.toFun = (circIncl (p := 5) le_rfl N).comp (triIncl hN hα) :=
  hequiv_comp (triangle_hequiv_three hN hα) (circle_incl_hequiv (p := 5) (by decide) le_rfl hN)

theorem orbit_five_mk {N : ℕ} (hN : 3 ≤ N) (hα : 1 / (((1 : ℕ) : ℝ) + 1) ≤ -cos (uP 3))
    (k : SphericalRips.ModelHom.K) :
    (circIncl (p := 5) le_rfl N) (triIncl hN hα (QuotientGroup.mk k)) =
      k • circIncl (p := 5) le_rfl N (triBase hN hα) := by
  rw [triIncl_eq_smul, circIncl_kSmul]

end Incl

/-! ## The attachment of the polygon bundle -/

section Attach

variable {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p)

omit [NeZero p] in
/-- The bound `-cos u_p` is a band parameter. -/
theorem bandParam_circ (hp3 : 3 ≤ p) : BandParam 2 (-cos (uP p)) := bandParam_uP (by omega)

/-- **Lemma `lem:attach` for the regular `p`-gon** (Proposition `prop:circle`(1), second
assertion): `C_N(u_p)` is the pushout of `C^{(p)}_N(u_p) ← S_N → D_N`, where
`S_N ⊂ D_N` is the split-weight bundle pair over `SO(2)/C_p`, the inclusion being a cofibration
(`hasHomotopyExtensionProperty_SN`) homotopy equivalent to `S°_p ⊂ D°_p` (`sEquiv`, `dEquiv`). -/
theorem circle_isPushout (N : ℕ) :
    IsPushout (TopCat.ofHom (snIncl (attData_polyM hp hp3) N))
      (TopCat.ofHom (lawC (bandParam_circ hp3) (attData_polyM hp hp3) (attCond_polyM hp hp3)
        (cAdm_noPairCov (N := N) (bandParam_circ hp3) p)))
      (TopCat.ofHom (lawD (polyM p) N (-cos (uP p)))) (TopCat.ofHom forgetC) :=
  isPushout_attach _ _ _ _ (hereditary_noPairCov p)

theorem card_zmod_le {N : ℕ} (hN : p ≤ N) : Fintype.card (ZMod p) ≤ N := by
  rw [ZMod.card]; exact hN

/-- The attaching map `S°_p → C^{(p)}_N(u_p)`: the law of the unsplit boundary law. -/
def circAttF {N : ℕ} (hN : p ≤ N) :
    C(SStar (attData_polyM hp hp3).inj, BLaw 2 N (-cos (uP p)) (NoPairCov p)) :=
  (lawC (bandParam_circ hp3) (attData_polyM hp hp3) (attCond_polyM hp hp3)
    (cAdm_noPairCov (bandParam_circ hp3) p)).comp
    (unsplitS (attData_polyM hp hp3) (card_zmod_le hN))

theorem circAtt_compat {N : ℕ} (hN : p ≤ N) (s : SStar (attData_polyM hp hp3).inj) :
    ((lawD (polyM p) N (-cos (uP p))).comp (unsplit (card_zmod_le hN) (attData_polyM hp hp3))) s =
      forgetC (circAttF hp hp3 hN s) := by
  have := forgetC_lawC (bandParam_circ hp3) (attData_polyM hp hp3) (attCond_polyM hp hp3)
    (cAdm_noPairCov (N := N) (bandParam_circ hp3) p)
    (unsplitS (attData_polyM hp hp3) (card_zmod_le hN) s)
  exact this.symm

/-- **The map `C^{(p)}_N(u_p) ∪_f D°_p → C_N(u_p)`** from the attachment of the disk bundle
`D°_p = SO(2) ×_{C_p} P°_p` along `f = circAttF`: the inclusion on `C^{(p)}_N(u_p)` and the law of
the unsplit law on `D°_p`. -/
def circAttMap {N : ℕ} (hN : p ≤ N) :
    C(AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN), TLaw 2 N (-cos (uP p))) :=
  attDesc _ _ ((lawD (polyM p) N (-cos (uP p))).comp (unsplit (card_zmod_le hN)
    (attData_polyM hp hp3))) forgetC (circAtt_compat hp hp3 hN)

/-- **Proposition `prop:circle`(1), the attachment**: for odd `p ≥ 3` and `N ≥ p`, the map
`C^{(p)}_N(u_p) ∪_f D°_p → C_N(u_p)` is a homotopy equivalence; here `D°_p` is the disk bundle
`SO(2) ×_{C_p} P°_p` of the balancing polytope of the regular `p`-gon, `S°_p` its boundary bundle,
and `Q ∪_f D` the strict attachment (a pushout along the cofibration `S°_p ⊂ D°_p`). -/
theorem circle_attach_hequiv {N : ℕ} (hN : p ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv
      (AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) (TLaw 2 N (-cos (uP p))),
      e.toFun = circAttMap hp hp3 hN := by
  set D := attData_polyM hp hp3
  have hN' := card_zmod_le hN
  refine TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout
    (isPushout_attSp (SStar D.inj) (circAttF hp hp3 hN)) (circle_isPushout hp hp3 N)
    IsEmbedding.subtypeVal ?_ IsEmbedding.subtypeVal ?_
    (sEquiv D hN').symm (dEquiv D hN').symm (ContinuousMap.HomotopyEquiv.refl _)
    (circAttMap hp hp3 hN) (fun a => rfl) (fun a => rfl) (fun d => rfl) (fun z => rfl)
  · change TauCeti.HasHomotopyExtensionProperty (Set.range (Subtype.val : SStar D.inj → _))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_sStar D.inj D.intPt
  · change TauCeti.HasHomotopyExtensionProperty (Set.range (Subtype.val : SN D N → DN _ N _))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_SN D

end Attach

end SphericalRips.CircLaw
