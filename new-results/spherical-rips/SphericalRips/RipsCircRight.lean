import SphericalRips.RipsCircLawEquiv
import SphericalRips.RipsRightPlateau
import SphericalRips.RipsYdCWPush
import SphericalRips.RipsYdCWBundle
import SphericalRips.RipsCircleAA
import SphericalRips.RipsS2HomModels

/-!
# The circle law spaces `T_p = C_N(u_p)`: CW type, the right plateau, and their homology

Manuscript, Proposition `prop:circle`(3): *for odd `p ≥ 5` and `N ≥ p`, the space
`T_p = C_N(u_p)` has the integral homology of `S^{p-2}`.* The proof combines
Corollary `cor:rightplateau` for the circle at the rigid bound `u_p` (the regular `p`-gon) with the
continuous Adamaszek–Adams theorem for `VR(S¹; r)`, `u_p < r < u_{p+2}`.

* `cwType_circ`: `C_N(u_p)` has the homotopy type of a CW complex, for odd `p ≥ 3` and `N ≥ p`
  (induction along Proposition `prop:circle`(1): `C_N(u_3)` is the circle of triangle laws, and
  `C_N(u_p)` is the attachment `C^{(p)}_N(u_p) ∪_f D°_p` of a compact disk bundle along its
  boundary sphere bundle, a cofibration);
* `circle_right_gap`: Proposition `prop:right` at the rigid bound `u_p`: `C_N(u_p) ↪ C_N(b)` is a
  homotopy equivalence for `u_p < b < u_{p+2}` and every `N`;
* `rightPlateauHyp_circ`: the hypotheses of Corollary `cor:rightplateau` for `n = 1`, `t = u_p`,
  `ε = u_{p+2} - u_p` and `m = N`;
* `vr_circle_join`, `vr_circle_incl`: `|VR(S¹; r)| ≃ S¹ ∗ C_N(u_p)` for `u_p < r < u_{p+2}`, and
  the inclusions between such scales are homotopy equivalences;
* `hasSphereHomology_circ`: **`T_p` has the integral homology of `S^{p-2}`** and is
  path-connected;
* `wModelData_circ`: the data `(T_p, K-action, triangle law)` of the model `W_p` of
  Proposition `prop:Wpmodels`.
-/

noncomputable section

open Finset Topology Real CategoryTheory TauCeti
open TopComb TopComb.Rips AbstractSimplicialComplex
open TopComb.Rips.Plateau (SimplexSpace)
open scoped ContinuousMap

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach SphericalRips.ModelHom

/-! ## The circle law spaces have CW type -/

section CW

variable {p : ℕ} [NeZero p]

/-- The balancing polytope of the regular `p`-gon has dimension `p - 3` (`p ≥ 5`). -/
theorem finrank_plane_polyM (hp : Odd p) (hp5 : 5 ≤ p) :
    Module.finrank ℝ (plane (polyM p)) = p - 4 + 1 := by
  obtain ⟨w, hw, -⟩ := hasIntPt_polyM hp (by omega)
  have hfin := finrank_depSub (noSmall_polyM hp (by omega)) hw
  rw [card_univ, ZMod.card] at hfin
  change Module.finrank ℝ (depSub (polyM p) univ) = _
  rw [hfin]
  omega

/-- The orientation-preserving symmetry group `C_p` of the regular `p`-gon is finite. -/
theorem finite_attGrp_polyM (hp : Odd p) (hp3 : 3 ≤ p) : Finite (attGrp (polyM p)) :=
  finite_attGrp polyM_injective (span_polyM hp hp3)

/-- The attachment `C^{(p)}_N(u_p) ∪_f D°_p` has CW type when `C^{(p)}_N(u_p)` has. -/
theorem cwType_attSp_circ (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : p ≤ N)
    [CWType (BLaw 2 N (-cos (uP p)) (NoPairCov p))] :
    CWType (AttSp (SStar (attData_polyM hp (by omega)).inj)
      (circAttF hp (by omega) hN)) := by
  set D := attData_polyM hp (by omega)
  have : Finite (attGrp (polyM p)) := finite_attGrp_polyM hp (by omega)
  have : FiniteCWType (TopCat.of (SStar D.inj)) :=
    YdCW.finiteCWType_attSphere (attGrp (polyM p)) (pGauge_pRep D.inj)
      (isDiskGauge_pGauge D.inj D.intPt) (r := p - 4) (finrank_plane_polyM hp hp5)
  have : CWType (TopCat.of (DStar D.inj)) :=
    (YdCW.finiteCWType_attDisk (attGrp (polyM p)) (pRep D.inj) (pGauge_pRep D.inj)
      (isDiskGauge_pGauge D.inj D.intPt)).toCWType
  have : CWType (TopCat.of (BLaw 2 N (-cos (uP p)) (NoPairCov p))) := ‹_›
  refine YdCW.cwType_of_isPushout (isPushout_attSp (SStar D.inj) (circAttF hp (by omega) hN))
    IsEmbedding.subtypeVal ?_
  change HasHomotopyExtensionProperty (Set.range (Subtype.val : SStar D.inj → _))
  rw [Subtype.range_coe]
  exact hasHomotopyExtensionProperty_sStar D.inj D.intPt

omit [NeZero p] in
theorem cwType_circ_aux (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) :
    ∀ N, p ≤ N → CWType (BLaw 2 N (-cos (uP p)) fun _ => True) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases (show p = 3 ∨ 5 ≤ p by obtain ⟨k, rfl⟩ := hp; omega) with rfl | hp5
  · intro N hN
    rw [uP_three]
    obtain ⟨e, -⟩ := triangle_hequiv_crit hN
    have : FiniteCWType (SimplexSpace (0 + 1)) := finiteCWType_simplexSpace
    have : CWType (K ⧸ C3) := (triHomeo.finiteCWType).toCWType
    exact e.symm.cwType
  · intro N hN
    have : NeZero p := ⟨by omega⟩
    have hq := odd_sub_two hp hp3
    have : CWType (BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :=
      ih (p - 2) (by omega) hq (by omega) N (by omega)
    obtain ⟨e₁, -⟩ := circle_incl_hequiv hp hp5 (N := N) (by omega)
    have : CWType (BLaw 2 N (-cos (uP p)) (NoPairCov p)) := e₁.symm.cwType
    have := cwType_attSp_circ hp hp5 hN
    obtain ⟨e₂, -⟩ := circle_attach_hequiv hp (by omega) hN
    exact e₂.symm.cwType

omit [NeZero p] in
/-- **`T_p = C_N(u_p)` has the homotopy type of a CW complex** for odd `p ≥ 3` and `N ≥ p`. -/
theorem cwType_circ (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N) :
    CWType (BLaw 2 N (-cos (uP p)) fun _ => True) :=
  cwType_circ_aux p hp hp3 N hN

end CW

/-! ## Right of `u_p` -/

section Right

variable {p : ℕ}

/-- **Proposition `prop:right` at the rigid bound `u_p`**: for odd `p ≥ 5`, every `N` and
`u_p < b < u_{p+2}`, the inclusion `C_N(u_p) ↪ C_N(b)` is a law-preserving homotopy
equivalence. -/
theorem circle_right_gap (hp : Odd p) (hp5 : 5 ≤ p) (N : ℕ) {b : ℝ} (hb1 : uP p < b)
    (hb2 : b < uP (p + 2)) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 2 N (-cos (uP p)) fun _ => True)
      (BLaw 2 N (-cos b) fun _ => True), ∀ q, (e.toFun q).key = q.key := by
  have ht : zeta 1 < uP p := by rw [← uP_three]; exact uP_lt_uP (by norm_num) (by omega)
  have hpπ := uP_lt_pi (p := p + 2) (by omega)
  have htε : uP p + (uP (p + 2) - uP p) < zeta (1 - 1) := by rw [zeta_zero]; linarith
  have hb' : b < uP p + (uP (p + 2) - uP p) := by linarith
  obtain ⟨e, he⟩ := bLaw_right_rigid (n := 1) le_rfl ht htε (rigidModel_poly hp (by omega))
    (fun N' b' h1 h2 => cAdm_noPairCov (bandParam_of_uP_le
      ((uP_le_uP (by norm_num) (by omega)).trans h1) (by linarith)) p)
    (fun N' D h1 h2 => not_stationaryC_right hp (by omega) h1 (by linarith))
    (fun D h1 h2 => not_stationaryDiam_gap hp h1 (by linarith)) N hb1 hb'
  exact ⟨e, fun q => by rw [he, BLaw.key_mono]⟩

theorem key_padIter {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} (hα : BandParam m α) :
    ∀ (k : ℕ) (q : BLaw m N α C), (padIter hα k q).key = q.key
  | 0, _ => rfl
  | k + 1, q => by
    change (BLaw.pad hα (padIter hα k q)).key = q.key
    rw [BLaw.key_pad, key_padIter hα k q]

/-- **The hypotheses of Corollary `cor:rightplateau` for the circle** at `t = u_p`, with
`ε = u_{p+2} - u_p` and `m = N`, for odd `p ≥ 5` and `N ≥ p`. -/
theorem rightPlateauHyp_circ (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : p ≤ N) :
    RightPlateauHyp 1 (uP p) (uP (p + 2) - uP p) N where
  t_pos := by rw [← uP_three]; exact uP_lt_uP (by norm_num) (by omega)
  le_pi := by have := uP_lt_pi (p := p + 2) (by omega); linarith
  band b h1 h2 := bandParam_of_uP_le ((uP_le_uP (by norm_num) (by omega)).trans h1)
    (by have := uP_lt_pi (p := p + 2) (by omega); linarith)
  pad N' hN' := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN'
    obtain ⟨e, he⟩ := circle_padIter hp (by omega) hN (bandParam_circ (by omega)) k
    exact ⟨e, fun q => by rw [he]; exact key_padIter _ k q⟩
  right N' b h1 h2 := circle_right_gap hp hp5 N' h1 (by linarith)

/-- **Corollary `cor:rightplateau` for the circle**: `|VR(S¹; r)| ≃ S¹ ∗ C_N(u_p)` for odd
`p ≥ 5`, `N ≥ p` and `u_p < r < u_{p+2}`. -/
theorem vr_circle_join (hp : Odd p) (hp5 : 5 ≤ p) {N : ℕ} (hN : p ≤ N) {r : ℝ} (h0 : 0 < r)
    (h1 : uP p < r) (h2 : r < uP (p + 2)) :
    Nonempty (Realization (vietorisRipsComplex (GeoSphere 1) r h0) ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere 1) (BLaw 2 N (-cos (uP p)) fun _ => True)) := by
  have := cwType_circ hp (by omega) hN
  exact right_plateau (rightPlateauHyp_circ hp hp5 hN) h0 h1 (by linarith)

/-- **Corollary `cor:rightplateau` for the circle, inclusions**: for odd `p ≥ 5` and
`u_p < r ≤ r' < u_{p+2}`, the inclusion `|VR(S¹; r)| ↪ |VR(S¹; r')|` is a homotopy
equivalence. -/
theorem vr_circle_incl (hp : Odd p) (hp5 : 5 ≤ p) {r r' : ℝ} (h0 : 0 < r) (h0' : 0 < r')
    (h1 : uP p < r) (hrr : r ≤ r') (h2 : r' < uP (p + 2)) :
    ∃ e : Realization (vietorisRipsComplex (GeoSphere 1) r h0) ≃ₕ
        Realization (vietorisRipsComplex (GeoSphere 1) r' h0'),
      e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
        continuous_realizationMap _⟩ := by
  have := cwType_circ (N := p) hp (by omega) le_rfl
  exact right_plateau_incl (rightPlateauHyp_circ hp hp5 le_rfl) h0 h0' h1 hrr (by linarith)

end Right

/-! ## The homology of `T_p` -/

section Hom

theorem uP_odd_eq (m : ℕ) : uP (2 * m + 3) = 2 * π * (m + 1) / (2 * (m + 1) + 1) := by
  rw [uP]; push_cast; field_simp; ring

theorem uP_odd_succ_eq (m : ℕ) :
    uP (2 * m + 3 + 2) = 2 * π * (m + 1 + 1) / (2 * (m + 1) + 3) := by
  rw [uP]; push_cast; field_simp; ring

/-- The integral homology of `T_p` agrees with that of `S^{p-2}` in every degree. -/
theorem circ_homology_sphere (m N : ℕ) (hN : 2 * m + 3 ≤ N) (hm : 1 ≤ m) (k : ℕ) :
    Nonempty (RipsCircle.Hz k (TLaw 2 N (-cos (uP (2 * m + 3)))) ≃ₗ[ℤ]
      RipsCircle.Hz k (TopComb.Examples.Sphere (2 * m + 1))) := by
  have hp : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
  have hlt := uP_lt_uP (p := 2 * m + 3) (q := 2 * m + 3 + 2) (by omega) (by omega)
  set r := (uP (2 * m + 3) + uP (2 * m + 3 + 2)) / 2 with hr
  have h1 : uP (2 * m + 3) < r := by rw [hr]; linarith
  have h2 : r < uP (2 * m + 3 + 2) := by rw [hr]; linarith
  have h0 : 0 < r := (uP_pos (by omega)).trans h1
  obtain ⟨e⟩ := vr_circle_join hp (by omega) hN h0 h1 h2
  have := compactSpace_circ (p := 2 * m + 3) (by omega) N
  have := pathConnectedSpace_circ hp (by omega) hN
  exact RipsCircle.fibre_homology_of_join m h0 (by rw [← uP_odd_eq]; exact h1)
    (by rw [← uP_odd_succ_eq]; exact h2.le) e k

/-- **Proposition `prop:circle`(3)**: for odd `p ≥ 5` and `N ≥ p`, the circle law space
`T_p = C_N(u_p)` is path-connected and has the integral homology of `S^{p-2}`. -/
theorem hasSphereHomology_circ (p : ℕ) (hp : Odd p) (hp5 : 5 ≤ p) (N : ℕ) (hN : p ≤ N) :
    HasSphereHomology (TLaw 2 N (-cos (uP p))) (p - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 3 := by obtain ⟨k, rfl⟩ := hp; exact ⟨k - 1, by omega⟩
  have hp2 : 2 * m + 3 - 2 = 2 * m + 1 := by omega
  rw [hp2]
  refine ⟨pathConnectedSpace_circ hp (by omega) hN, fun k hk0 hkm => ?_, ?_⟩
  · obtain ⟨e⟩ := circ_homology_sphere m N hN (by omega) k
    have : Subsingleton (RipsCircle.Hz k (TopComb.Examples.Sphere (2 * m + 1))) :=
      RipsCircle.subsingleton_Hz_sphere hk0 hkm
    have : Subsingleton (RipsCircle.Hz k (TLaw 2 N (-cos (uP (2 * m + 3))))) :=
      e.toEquiv.subsingleton
    have : Subsingleton (HS (TopCat.of (TLaw 2 N (-cos (uP (2 * m + 3))))) k) := this
    exact ModuleCat.isZero_of_subsingleton _
  · obtain ⟨e⟩ := circ_homology_sphere m N hN (by omega) (2 * m + 1)
    obtain ⟨eS⟩ := RipsCircle.nonempty_Hz_sphere_top (2 * m)
    exact ⟨(e.trans eS).toModuleIso⟩

/-- The triangle laws lie in `C_N(u_p)`: `-cos u_p ≥ 1/2` for `p ≥ 3`. -/
theorem half_le_neg_cos_uP {p : ℕ} (hp3 : 3 ≤ p) : 1 / (((1 : ℕ) : ℝ) + 1) ≤ -cos (uP p) := by
  rw [neg_cos_uP]
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h0 : 0 ≤ π / p := div_nonneg pi_pos.le (by linarith)
  have h3 : π / p ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hp'
  have := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) h3
  rw [cos_pi_div_three] at this
  norm_num
  linarith

/-- **The fibre data of the model `W_p`** (Proposition `prop:Wpmodels`) for odd `p ≥ 5` and
`N ≥ p`: `T_p = C_N(u_p)` with the rotation action of `K = SO(2)`, the regular triangle law
(fixed by `C₃`), and the homology of `S^{p-2}`. -/
def wModelData_circ (p : ℕ) (hp : Odd p) (hp5 : 5 ≤ p) (N : ℕ) (hN : p ≤ N) :
    S2Hom.WModelData (p - 2) where
  T := TLaw 2 N (-cos (uP p))
  t₀ := triBase (by omega) (half_le_neg_cos_uP (by omega))
  fix _ hc := triBase_fixed _ _ hc
  sphere := hasSphereHomology_circ p hp hp5 N hN

theorem wModelData_circ_T (p : ℕ) (hp : Odd p) (hp5 : 5 ≤ p) (N : ℕ) (hN : p ≤ N) :
    (wModelData_circ p hp hp5 N hN).T = TLaw 2 N (-cos (uP p)) := rfl

end Hom

end SphericalRips.CircLaw
