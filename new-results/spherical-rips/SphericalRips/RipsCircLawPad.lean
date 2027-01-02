import SphericalRips.RipsCircLawStep
import TauCeti.Topology.Homotopy.HomotopyEquiv

/-!
# Proposition `prop:circle`(2) and the path-connectedness of `T_p`

Manuscript, Proposition `prop:circle`(2): *the inclusions `C_p(u_p) ↪ C_N(u_p)` are homotopy
equivalences* (by induction on `p`, starting from the triangle laws, since the attached disk
bundles do not depend on `N`), and the space `T_p = C_N(u_p)` is path-connected (it is built from
the circle of triangle laws by attaching path-connected disk bundles along nonempty boundaries;
this is the degree-zero part of Proposition `prop:circle`(3)).

* `pad_hequiv_of_attach`: at a rigid critical bound where Lemma `lem:attach` applies, the padding
  map `B'_N ↪ B'_{N+1}` is a homotopy equivalence as soon as it is one for the laws with the
  condition `C` (gluing lemma; general `m`);
* `circle_pad_cond`, `circle_pad`: the padding maps `C^{(p)}_N(u_p) ↪ C^{(p)}_{N+1}(u_p)`
  (`N ≥ p - 2`, `N ≥ 3`) and `C_N(u_p) ↪ C_{N+1}(u_p)` (`N ≥ p`) are homotopy equivalences, for
  every odd `p ≥ 3`;
* `padIter`, `circle_padIter`: the iterated padding `C_N(u_p) ↪ C_{N+k}(u_p)`, in particular
  `C_p(u_p) ↪ C_N(u_p)`, is a homotopy equivalence;
* `pathConnectedSpace_circ`: `T_p = C_N(u_p)` is path-connected for odd `p ≥ 3` and `N ≥ p`;
  `compactSpace_circ`: it is compact.
-/

noncomputable section

open Finset Topology Real CategoryTheory
open scoped RealInnerProductSpace

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom

/-! ## Padding and the split-weight bundles -/

section PadAttach

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}
  {C : Finset (Eu m) → Prop}

/-- Padding on the split-weight disk bundles is a homotopy equivalence (it commutes with the
merging maps, which are homotopy equivalences). -/
theorem padD_hequiv (hα : BandParam m α) (D : AttData m α X) (hN : Fintype.card ι ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (DN X N α) (DN X (N + 1) α), e.toFun = padD hα :=
  hequiv_of_comp_right (g := merge (N := N + 1) D) ⟨dEquiv D (by omega), rfl⟩
    ⟨dEquiv D hN, by ext d; exact (merge_padD hα D d).symm⟩

theorem padD_mem_SN_succ (hα : BandParam m α) (D : AttData m α X) (a : SN D N) :
    padD hα a.1 ∈ SN D (N + 1) := by
  change merge D (padD hα a.1) ∈ SStar D.inj
  rw [merge_padD]; exact a.2

/-- Padding on the boundary bundles. -/
def padSN (hα : BandParam m α) (D : AttData m α X) : C(SN D N, SN D (N + 1)) :=
  ⟨fun a => ⟨padD hα a.1, padD_mem_SN_succ hα D a⟩,
    ((padD hα).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem padSN_hequiv (hα : BandParam m α) (D : AttData m α X) (hN : Fintype.card ι ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (SN D N) (SN D (N + 1)), e.toFun = padSN hα D :=
  hequiv_of_comp_right (g := mergeS (N := N + 1) D) ⟨sEquiv D (by omega), rfl⟩
    ⟨sEquiv D hN, by
      ext a
      change merge D a.1 = merge D (padD hα a.1)
      exact (merge_padD hα D a.1).symm⟩

/-- **Padding at an attachment** (proof of Proposition `prop:circle`(2) and of the stability in
`N` at the critical bounds): if `B'_N(t)` is obtained by Lemma `lem:attach` from `B'^C_N(t)` and
padding is a homotopy equivalence on the laws with property `C`, then padding
`B'_N(t) ↪ B'_{N+1}(t)` is a homotopy equivalence (`N ≥ |X|`). -/
theorem pad_hequiv_of_attach (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α)
    (hadm : CAdm m N α C) (hadm' : CAdm m (N + 1) α C) (hCh : Hereditary C)
    (hN : Fintype.card ι ≤ N)
    (hpadC : ∃ e : ContinuousMap.HomotopyEquiv (BLaw m N α C) (BLaw m (N + 1) α C),
      e.toFun = BLaw.pad hα) :
    ∃ e : ContinuousMap.HomotopyEquiv (TLaw m N α) (TLaw m (N + 1) α), e.toFun = BLaw.pad hα := by
  obtain ⟨eA, heA⟩ := padSN_hequiv hα D hN
  obtain ⟨eB, heB⟩ := padD_hequiv hα D hN
  obtain ⟨eZ, heZ⟩ := hpadC
  refine TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout
    (isPushout_attach hα D hc hadm hCh) (isPushout_attach hα D hc hadm' hCh)
    IsEmbedding.subtypeVal ?_ IsEmbedding.subtypeVal ?_ eA eB eZ (BLaw.pad hα)
    (fun a => ?_) (fun a => ?_) (fun d => ?_) (fun z => ?_)
  · change TauCeti.HasHomotopyExtensionProperty (Set.range (Subtype.val : SN D N → DN X N α))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_SN D
  · change TauCeti.HasHomotopyExtensionProperty
      (Set.range (Subtype.val : SN D (N + 1) → DN X (N + 1) α))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_SN D
  · change eB.toFun a.1 = (eA.toFun a).1
    rw [heA, heB]; rfl
  · change eZ.toFun (lawC hα D hc hadm a) = lawC hα D hc hadm' (eA.toFun a)
    rw [heA, heZ]
    apply forgetC_injective
    rw [forgetC_pad, forgetC_lawC, forgetC_lawC]
    exact (lawD_padD hα a.1).symm
  · change BLaw.pad hα (lawD X N α d) = lawD X (N + 1) α (eB.toFun d)
    rw [heB, lawD_padD]
  · change BLaw.pad hα (forgetC z) = forgetC (eZ.toFun z)
    rw [heZ, forgetC_pad]

end PadAttach

/-! ## Padding on the circle -/

section CirclePad

variable {m N : ℕ} {α₁ α₂ : ℝ} {C : Finset (Eu m) → Prop}

/-- Padding commutes with imposing a condition and raising the level. -/
theorem pad_mono_cond (hα₁ : BandParam m α₁) (hα₂ : BandParam m α₂) (h : α₁ ≤ α₂)
    (hc : ∀ x ∈ bandTup m (Fin N) α₁, True → C (univ.image x))
    (hc' : ∀ x ∈ bandTup m (Fin (N + 1)) α₁, True → C (univ.image x))
    (q : BLaw m N α₁ fun _ => True) :
    BLaw.pad hα₂ (BLaw.mono h (BLaw.cond hc q)) = BLaw.mono h (BLaw.cond hc' (BLaw.pad hα₁ q)) := by
  induction q using BLaw.ind with
  | h z => rfl

/-- The triangle step: padding is a homotopy equivalence on `C_N(u₃)`, `N ≥ 3`. -/
theorem pad_zeta_one {N : ℕ} (hN : 3 ≤ N) (hα : BandParam 2 (-cos (zeta 1))) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (zeta 1)) fun _ => True)
      (BLaw 2 (N + 1) (-cos (zeta 1)) fun _ => True), e.toFun = BLaw.pad hα := by
  refine hequiv_of_comp_left (triangle_hequiv_crit hN) ?_
  rw [pad_comp_triIncl]
  exact triangle_hequiv_crit (N := N + 1) (by omega)

/-- **Padding on the circle law spaces**, with and without the condition, for every odd
`p ≥ 3`: `C^{(p)}_N(u_p) ↪ C^{(p)}_{N+1}(u_p)` for `N ≥ p - 2`, `N ≥ 3` (when `p ≥ 5`), and
`C_N(u_p) ↪ C_{N+1}(u_p)` for `N ≥ p`, are homotopy equivalences. -/
theorem circle_pad_both (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) :
    (5 ≤ p → ∀ N, p - 2 ≤ N → 3 ≤ N → ∀ hα : BandParam 2 (-cos (uP p)),
      ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) (NoPairCov p))
        (BLaw 2 (N + 1) (-cos (uP p)) (NoPairCov p)), e.toFun = BLaw.pad hα) ∧
    (∀ N, p ≤ N → ∀ hα : BandParam 2 (-cos (uP p)),
      ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) fun _ => True)
        (BLaw 2 (N + 1) (-cos (uP p)) fun _ => True), e.toFun = BLaw.pad hα) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases (show p = 3 ∨ 5 ≤ p by obtain ⟨k, rfl⟩ := hp; omega) with rfl | hp5
  · refine ⟨fun h => absurd h (by norm_num), fun N hN hα => ?_⟩
    generalize ht : uP 3 = t at hα ⊢
    have ht' : t = zeta 1 := by rw [← ht]; exact uP_three
    subst ht'
    exact pad_zeta_one hN hα
  · have hq := odd_sub_two hp hp3
    have IH := (ih (p - 2) (by omega) hq (by omega)).2
    have hcond : 5 ≤ p → ∀ N, p - 2 ≤ N → 3 ≤ N → ∀ hα : BandParam 2 (-cos (uP p)),
        ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) (NoPairCov p))
          (BLaw 2 (N + 1) (-cos (uP p)) (NoPairCov p)), e.toFun = BLaw.pad hα := by
      intro _ N hN hN3 hα
      have hαq : BandParam 2 (-cos (uP (p - 2))) := bandParam_uP (by omega)
      refine hequiv_square (f := circIncl hp5 N) (f' := circIncl hp5 (N + 1))
        (a := BLaw.pad hαq) ?_ (circle_incl_hequiv hp hp5 hN3)
        (circle_incl_hequiv hp hp5 (by omega)) (IH N hN hαq)
      ext q
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, circIncl_apply, circIncl_apply]
      exact pad_mono_cond (m := 2) hαq hα (neg_cos_uP_le (by omega) (by omega))
        (noPairCov_of_two hp5) (noPairCov_of_two hp5) q
    refine ⟨hcond, fun N hN hα => ?_⟩
    have : NeZero p := ⟨by omega⟩
    exact pad_hequiv_of_attach hα (attData_polyM hp hp3) (attCond_polyM hp hp3)
      (cAdm_noPairCov hα p) (cAdm_noPairCov hα p) (hereditary_noPairCov p)
      (card_zmod_le hN) (hcond hp5 N (by omega) (by omega) hα)

/-- **Proposition `prop:circle`(2)**: padding `C_N(u_p) ↪ C_{N+1}(u_p)` is a homotopy
equivalence for odd `p ≥ 3` and `N ≥ p`. -/
theorem circle_pad {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N)
    (hα : BandParam 2 (-cos (uP p))) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) fun _ => True)
      (BLaw 2 (N + 1) (-cos (uP p)) fun _ => True), e.toFun = BLaw.pad hα :=
  (circle_pad_both p hp hp3).2 N hN hα

/-- Padding on `C^{(p)}_N(u_p)` is a homotopy equivalence for odd `p ≥ 5`, `N ≥ p - 2`, `N ≥ 3`. -/
theorem circle_pad_cond {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : p - 2 ≤ N)
    (hN3 : 3 ≤ N) (hα : BandParam 2 (-cos (uP p))) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) (NoPairCov p))
      (BLaw 2 (N + 1) (-cos (uP p)) (NoPairCov p)), e.toFun = BLaw.pad hα :=
  (circle_pad_both p hp (by omega)).1 hp5 N hN hN3 hα

/-- The iterated padding `B'_N ↪ B'_{N+k}`. -/
def padIter {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α) :
    (k : ℕ) → C(BLaw m N α C, BLaw m (N + k) α C)
  | 0 => ContinuousMap.id _
  | k + 1 => (BLaw.pad hα).comp (padIter hα k)

/-- **Proposition `prop:circle`(2), iterated**: `C_N(u_p) ↪ C_{N+k}(u_p)` is a homotopy
equivalence for odd `p ≥ 3`, `N ≥ p` and every `k`; in particular `C_p(u_p) ↪ C_N(u_p)`. -/
theorem circle_padIter {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N)
    (hα : BandParam 2 (-cos (uP p))) (k : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) fun _ => True)
      (BLaw 2 (N + k) (-cos (uP p)) fun _ => True), e.toFun = padIter hα k := by
  induction k with
  | zero => exact ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩
  | succ k ih => exact hequiv_comp ih (circle_pad hp hp3 (hN.trans (Nat.le_add_right _ _)) hα)

end CirclePad

/-! ## Path-connectedness -/

section Connected

/-- A strict attachment `Q ∪_f D` of a path-connected space to a path-connected space along a
nonempty subspace is path-connected. -/
theorem pathConnectedSpace_attSp_of {D Q : Type} [TopologicalSpace D] [TopologicalSpace Q]
    (S : Set D) (f : C(S, Q)) [PathConnectedSpace Q] [PathConnectedSpace D] (s₀ : S) :
    PathConnectedSpace (AttSp S f) := by
  have hb : ∀ y : AttSp S f, Joined (attIn S f (f s₀)) y := by
    intro y
    rcases attSp_cases S f y with ⟨q, rfl⟩ | ⟨x, rfl⟩
    · exact (PathConnectedSpace.joined (f s₀) q).map (attIn S f).continuous
    · have h1 : Joined (attDk S f s₀.1) (attDk S f x) :=
        (PathConnectedSpace.joined s₀.1 x).map (attDk S f).continuous
      rwa [attDk_comp_incl] at h1
  exact ⟨⟨attIn S f (f s₀)⟩, fun y y' => (hb y).symm.trans (hb y')⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : F → ℝ}

theorem pathConnectedSpace_disk (hμ : IsDiskGauge μ) : PathConnectedSpace (Disk μ) := by
  have hstar : StarConvex ℝ 0 (diskSet μ) := by
    intro y hy a b _ hb hab
    change μ (a • (0 : F) + b • y) ≤ 1
    rw [smul_zero, zero_add, hμ.smul hb]
    have hy' : μ y ≤ 1 := hy
    have hb1 : b ≤ 1 := by linarith
    nlinarith [hμ.nonneg y]
  have h0 : (0 : F) ∈ diskSet μ := by change μ 0 ≤ 1; rw [hμ.map_zero]; norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp (hstar.isPathConnected h0)

/-- The disk bundle `G ×_H P` over a path-connected group is path-connected. -/
theorem pathConnectedSpace_attDisk {G : Type} [Group G] [TopologicalSpace G]
    [PathConnectedSpace G] (H : Subgroup G) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
    (hμ : IsDiskGauge μ) : PathConnectedSpace (AttDisk H ρ hρ) := by
  have : PathConnectedSpace (Disk μ) := pathConnectedSpace_disk hμ
  have : PathConnectedSpace (AttTot H ρ hρ) := inferInstanceAs (PathConnectedSpace (G × Disk μ))
  exact Function.Surjective.pathConnectedSpace (f := attMk H ρ hρ) Quotient.mk_surjective
    continuous_quotient_mk'

end Connected

section CircleConnected

variable {p : ℕ} [NeZero p]

/-- The balancing polytope of the regular `p`-gon, `p ≥ 5`, has positive dimension `p - 3`. -/
theorem exists_ne_zero_plane (hp : Odd p) (hp5 : 5 ≤ p) : ∃ v : plane (polyM p), v ≠ 0 := by
  obtain ⟨w, hw, -⟩ := hasIntPt_polyM hp (by omega)
  have hfin := finrank_depSub (noSmall_polyM hp (by omega)) hw
  rw [card_univ, ZMod.card] at hfin
  have hpos : 0 < Module.finrank ℝ (plane (polyM p)) := by
    change 0 < Module.finrank ℝ (depSub (polyM p) univ); rw [hfin]; omega
  exact Module.finrank_pos_iff_exists_ne_zero.mp hpos

/-- The boundary bundle `S°_p` is nonempty for `p ≥ 5`. -/
theorem nonempty_sStar (hp : Odd p) (hp5 : 5 ≤ p) :
    Nonempty (SStar (attData_polyM hp (by omega)).inj) := by
  set D := attData_polyM hp (by omega)
  have hμ := isDiskGauge_pGauge D.inj D.intPt
  obtain ⟨v, hv⟩ := exists_ne_zero_plane hp hp5
  have hpos := hμ.pos hv
  set w := (pGauge D.inj v)⁻¹ • v
  have hw : pGauge D.inj w = 1 := by
    rw [hμ.smul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  refine ⟨⟨attMk (attGrp (polyM p)) (pRep D.inj) (pGauge_pRep D.inj)
    ((1 : SOg 2), (⟨w, hw.le⟩ : Disk (pGauge D.inj))), ?_⟩⟩
  exact hw

/-- **`T_p = C_N(u_p)` is path-connected** for odd `p ≥ 3` and `N ≥ p` (degree zero of
Proposition `prop:circle`(3)). -/
theorem pathConnectedSpace_circ_aux (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) :
    ∀ N, p ≤ N → PathConnectedSpace (BLaw 2 N (-cos (uP p)) fun _ => True) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases (show p = 3 ∨ 5 ≤ p by obtain ⟨k, rfl⟩ := hp; omega) with rfl | hp5
  · intro N hN
    rw [uP_three]
    obtain ⟨e, -⟩ := triangle_hequiv_crit hN
    have : PathConnectedSpace (SphericalRips.ModelHom.K ⧸ SphericalRips.ModelHom.C3) :=
      SphericalRips.ModelHom.hasSphereHomology_quotC3.pathConnected
    exact e.pathConnectedSpace
  · intro N hN
    have : NeZero p := ⟨by omega⟩
    have hq := odd_sub_two hp hp3
    have : PathConnectedSpace (BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :=
      ih (p - 2) (by omega) hq (by omega) N (by omega)
    obtain ⟨e₁, -⟩ := circle_incl_hequiv hp hp5 (N := N) (by omega)
    have : PathConnectedSpace (BLaw 2 N (-cos (uP p)) (NoPairCov p)) := e₁.pathConnectedSpace
    have D := attData_polyM hp hp3
    have : PathConnectedSpace (DStar (attData_polyM hp hp3).inj) :=
      pathConnectedSpace_attDisk _ _ _ (isDiskGauge_pGauge _ (attData_polyM hp hp3).intPt)
    obtain ⟨s₀⟩ := nonempty_sStar hp hp5
    have : PathConnectedSpace (AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :=
      pathConnectedSpace_attSp_of _ _ s₀
    obtain ⟨e₂, -⟩ := circle_attach_hequiv hp hp3 hN
    exact e₂.pathConnectedSpace

theorem pathConnectedSpace_circ {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) :
    PathConnectedSpace (BLaw 2 N (-cos (uP p)) fun _ => True) :=
  pathConnectedSpace_circ_aux p hp hp3 N hN

end CircleConnected

/-- `T_p = C_N(u_p)` is compact. -/
theorem compactSpace_circ {p : ℕ} (hp3 : 3 ≤ p) (N : ℕ) :
    CompactSpace (BLaw 2 N (-cos (uP p)) fun _ => True) :=
  compactSpace_bLaw (bandParam_uP (by omega)) (cClosed_true _ (bandParam_uP (by omega)))

end SphericalRips.CircLaw
