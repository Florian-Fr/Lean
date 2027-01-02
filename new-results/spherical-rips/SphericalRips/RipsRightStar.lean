import SphericalRips.RipsRightPlateau
import SphericalRips.RipsAttachCrit
import SphericalRips.RipsSepRStar
import SphericalRips.RipsPentRot

/-!
# The homotopy type just right of `r*_n`

Manuscript, Theorem `thm:second`: *for every `n ≥ 2` there is `ε_n > 0` such that for
`r*_n < r < r*_n + ε_n`, `VR(S^n; r) ≃ S^n ∗ Y_d`, and all inclusions between scales in this
interval are homotopy equivalences.*

Ingredients, all without cited inputs:

* `rigidModel_rStar`: at the closed bound `r*_n` the labeled tuples with full positive span that
  are not pentagon-free are exactly the copies `L ∘ X^*_d ∘ c` of the critical configuration
  (`critCond`: Theorem `thm:pent` and Lemma `lem:rigid`);
* `bLaw_right_rStar`: **Proposition `prop:right` at `r*_n`** in the non-merging law spaces, with
  `ε_n` from `no_stationary_right_rStar` (no (MW3), no Hardt triviality);
* `rightPlateauHyp_rStar`: the hypotheses of Corollary `cor:rightplateau` with `m = d + 3`
  (padding equivalences from `exists_homotopyEquiv_pad_rStar`);
* `right_rStar_weq`: **unconditionally**, the comparison map `B'_{d+3}(r*_n) → Z_r` is a weak
  homotopy equivalence for `r ∈ (r*_n, r*_n + ε_n)`; together with `thm_join` and
  `exists_homotopyEquiv_Yd` this determines the weak homotopy type of the zero slice;
* `thm_second`: **Theorem `thm:second`** (homotopy equivalences), for `Y_d = Yd hk`, under the
  hypothesis that `Y_d` has the homotopy type of a CW complex (`TauCeti.CWType (Yd hk)`), which
  is used for Whitehead's theorem.
-/

noncomputable section

open Set Finset Topology Real TopComb TopComb.Rips AbstractSimplicialComplex
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.Law

open JoinDec Attach

variable {k : ℕ}

/-! ## The critical configuration as a rigid model -/

/-- `X^*_d` labeled by `Fin (d + 3)`. -/
def critFin (k : ℕ) : Fin (k + 5) → Eu (k + 2) :=
  fun a => critM k ((Fintype.equivFinOfCardEq (card_critIdx k)).symm a)

theorem range_critFin (k : ℕ) : Set.range (critFin k) = Set.range (critM k) :=
  (Fintype.equivFinOfCardEq (card_critIdx k)).symm.surjective.range_comp (critM k)

theorem spans_of_fullPosSpan {m : ℕ} {ι : Type*} {x : ι → Eu m} (h : FullPosSpan x) :
    Spans x := by
  intro u hu
  by_contra hu0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hsub : convexHull ℝ (Set.range x) ⊆ {v : Eu m | ⟪v, u⟫ = 0} := by
    refine convexHull_min (fun v ⟨i, hi⟩ => ?_) ?_
    · rw [← hi]; exact hu i
    · intro v hv w hw a b _ _ _
      change ⟪a • v + b • w, u⟫ = 0
      have hv' : ⟪v, u⟫ = 0 := hv
      have hw' : ⟪w, u⟫ = 0 := hw
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv', hw']; ring
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set v : Eu m := (ε / 2 / ‖u‖) • u
  have hv : v ∈ Metric.ball (0 : Eu m) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hnu.ne']
    linarith
  have h0 : ⟪v, u⟫ = 0 := hsub (hball hv)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  have : 0 < ε / 2 / ‖u‖ * ‖u‖ ^ 2 := by positivity
  linarith

theorem fullPosSpan_critM (k : ℕ) : FullPosSpan (critM k) := by
  obtain ⟨p, hp, -⟩ := critM_hasIntPt k
  exact (fullPosSpan_iff_exists_isBal ((bandParam_αs k).noSmall
    ⟨critM_unit k, critM_pairBound k⟩ univ)).mpr ⟨p, hp⟩

/-- **The critical bound `r*_n` is a rigid model level** for pentagon-freeness
(`n = k + 1 ≥ 2`, `d = k + 2`). -/
theorem rigidModel_rStar (hk : 1 ≤ k) :
    RigidModel (k + 2) (k + 5) (αs k) PentFreePts (critFin k) := by
  classical
  set eι := Fintype.equivFinOfCardEq (card_critIdx k)
  have hα := bandParam_αs k
  have hunit : ∀ a, ‖critFin k a‖ = 1 := fun a => critM_unit k _
  have hbound : ∀ a b, -αs k ≤ ⟪critFin k a, critFin k b⟫ := by
    intro a b
    by_cases hab : a = b
    · rw [hab, real_inner_self_eq_norm_sq, hunit, one_pow]; linarith [hα.1]
    · exact critM_pairBound k _ _ fun h => hab (eι.symm.injective h)
  refine ⟨?_, hunit, hbound, fun {N} y hy => ?_, fun {N} y hy hF hC => ?_⟩
  · have hF : FullPosSpan (critFin k) := by
      unfold FullPosSpan; rw [range_critFin]; exact fullPosSpan_critM k
    exact spans_of_fullPosSpan hF
  · -- a copy of the model is not pentagon-free
    obtain ⟨L, c, hc, hL⟩ := hy
    have hy0 : (fun i => critFin k (c i)) ∈ bandTup (k + 2) (Fin N) (αs k) :=
      ⟨fun i => hunit _, fun i j _ => hbound _ _⟩
    have hrange : Set.range (fun i => critFin k (c i)) = Set.range (critM k) := by
      rw [← range_critFin]; exact hc.range_comp (critFin k)
    have hF0 : FullPosSpan fun i => critFin k (c i) := by
      unfold FullPosSpan; rw [hrange]; exact fullPosSpan_critM k
    have hnp : ¬ PentFreePts (univ.image fun i => critFin k (c i)) := by
      refine ((critCond k hk).fail _ hy0 hF0).mpr ⟨1, fun e => ?_⟩
      rw [map_one, hrange]
      exact ⟨e, rfl⟩
    have hy' : y = fun i => L.toLinearIsometry (critFin k (c i)) := funext hL
    rw [hy', pentFree_iso L.toLinearIsometry hα hy0]
    exact hnp
  · -- a tuple that is not pentagon-free is a copy of the model
    obtain ⟨g, hg⟩ := ((critCond k hk).fail y hy hF).mp hC
    have hcompat : ∀ i, ∃ e, y i = rot (k + 2) g (critM k e) := by
      intro i
      have hc : ∀ e, -αs k ≤ ⟪(rot (k + 2) g).symm (y i), critM k e⟫ := by
        intro e
        obtain ⟨j, hj⟩ := hg e
        have h1 : ⟪(rot (k + 2) g).symm (y i), critM k e⟫ = ⟪y i, y j⟫ := by
          rw [hj, ← LinearIsometryEquiv.inner_map_map (rot (k + 2) g),
            LinearIsometryEquiv.apply_symm_apply]
        rw [h1]
        by_cases hij : i = j
        · rw [hij, real_inner_self_eq_norm_sq, hy.1 j, one_pow]; linarith [hα.1]
        · exact hy.2 i j hij
      obtain ⟨e, he⟩ := critM_rigid k ((rot (k + 2) g).symm (y i))
        (by rw [LinearIsometryEquiv.norm_map]; exact hy.1 i) hc
      exact ⟨e, by rw [← he, LinearIsometryEquiv.apply_symm_apply]⟩
    choose e he using hcompat
    refine ⟨rot (k + 2) g, fun i => eι (e i), fun a => ?_, fun i => ?_⟩
    · obtain ⟨j, hj⟩ := hg (eι.symm a)
      refine ⟨j, ?_⟩
      have : critM k (e j) = critM k (eι.symm a) :=
        (rot (k + 2) g).injective ((he j).symm.trans hj)
      show eι (e j) = a
      rw [critM_injective k this, Equiv.apply_symm_apply]
    · show y i = rot (k + 2) g (critM k (eι.symm (eι (e i))))
      rw [Equiv.symm_apply_apply]
      exact he i

/-! ## Proposition `prop:right` at `r*_n` -/

theorem cos_eq_αs : -cos (rStar (k + 1)) = αs k := rfl

/-- **Proposition `prop:right` at `r*_n`** (non-merging law spaces; `n = k + 1 ≥ 2`): there is
`ε > 0` with `r*_n + ε < ζ_{n-1}` such that `B'_N(r*_n) ↪ B'_N(b)` is a homotopy equivalence for
every `N` and every `b ∈ (r*_n, r*_n + ε)`. -/
theorem bLaw_right_rStar (hk : 1 ≤ k) :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧ ∀ N b, rStar (k + 1) < b →
      b < rStar (k + 1) + ε → ∀ h : -cos (rStar (k + 1)) ≤ -cos b,
      ∃ e : (BLaw (k + 2) N (-cos (rStar (k + 1))) fun _ => True) ≃ₕ
        (BLaw (k + 2) N (-cos b) fun _ => True), e.toFun = BLaw.mono h := by
  obtain ⟨ε, hε, hεz, hno⟩ := no_stationary_right_rStar (n := k + 1) (by omega)
  have hz := zeta_lt_rStar (n := k + 1) (by omega)
  refine ⟨ε, hε, hεz, fun N b hb hbε _ => ?_⟩
  have h := bLaw_right_rigid (n := k + 1) (q := k + 5) (by omega) hz hεz
    (C₀ := PentFreePts) (X := critFin k) (rigidModel_rStar hk)
    (fun N b h1 h2 => cAdm_pentFree (bandParam_of_mem (by omega) (hz.trans_le h1)
      (h2.trans hεz)))
    (fun N D h1 h2 => not_stationaryC_pentFree (by omega) (hz.trans_le h1) (h2.trans hεz))
    hno N hb hbε
  exact h

/-! ## Corollary `cor:rightplateau` at `r*_n` -/

/-- Padding `B'_{d+3}(r*_n) → B'_N(r*_n)` is a homotopy equivalence preserving laws. -/
theorem exists_pad_rStar (hk : 1 ≤ k) (N : ℕ) (hN : k + 5 ≤ N) :
    ∃ e : (BLaw (k + 2) (k + 5) (αs k) fun _ => True) ≃ₕ (BLaw (k + 2) N (αs k) fun _ => True),
      ∀ q, (e.toFun q).key = q.key := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨ContinuousMap.HomotopyEquiv.refl _, fun _ => rfl⟩
  | succ N hN ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨p, hp⟩ := exists_homotopyEquiv_pad_rStar hk hN
    refine ⟨e.trans p, fun q => ?_⟩
    change (p.toFun (e.toFun q)).key = q.key
    rw [hp, BLaw.key_pad, he]

/-- The hypotheses of Corollary `cor:rightplateau` at `r*_n` with `m = d + 3`. -/
theorem rightPlateauHyp_rStar (hk : 1 ≤ k) :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧
      RightPlateauHyp (k + 1) (rStar (k + 1)) ε (k + 5) := by
  obtain ⟨ε, hε, hεz, hR⟩ := bLaw_right_rStar hk
  have hz := zeta_lt_rStar (n := k + 1) (by omega)
  refine ⟨ε, hε, hεz, ⟨hz, (hεz.trans_le (arccos_le_pi _)).le,
    fun b h1 h2 => bandParam_of_mem (by omega) (hz.trans_le h1) (h2.trans hεz),
    fun N hN => exists_pad_rStar hk N hN, fun N b hb hbε => ?_⟩⟩
  obtain ⟨e, he⟩ := hR N b hb hbε (neg_cos_le' (rStar_pos _) hb.le
    (lt_pi_of_lt_zeta (n := k + 1) (hbε.trans hεz)))
  exact ⟨e, fun q => by rw [he, BLaw.key_mono]⟩

/-- **Right of `r*_n`, unconditionally**: for `r ∈ (r*_n, r*_n + ε)` and every dense `D` in
general position, the comparison map `B'_{d+3}(r*_n) → Z_r` is a weak homotopy equivalence
(Lemma `lem:compare` without Whitehead's theorem). With `thm_join` (`|VR(S^n; r)| ≃ S^n ∗ Z_r`)
and `exists_homotopyEquiv_Yd` (`B'_{d+3}(r*_n) ≃ Y_d`) this identifies the weak homotopy type of
`Z_r` with that of `Y_d`. -/
theorem right_rStar_weq (hk : 1 ≤ k) :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧
      ∀ (D : Set (GeoSphere (k + 1))), IsGenPos D → ∀ r (h0 : 0 < r), rStar (k + 1) < r →
        r < rStar (k + 1) + ε →
        ∃ J : C(BLaw (k + 2) (k + 5) (-cos (rStar (k + 1))) (fun _ => True), zSlice D r h0),
          J.IsWeakHomotopyEquivalence := by
  obtain ⟨ε, hε, hεz, H⟩ := rightPlateauHyp_rStar hk
  refine ⟨ε, hε, hεz, fun D hD r h0 htr hr => ?_⟩
  obtain ⟨J, -, hJ⟩ := bLaw_compare_weq (h0 := h0) hD H.t_nonneg htr (by linarith [H.le_pi])
    (fun b h1 h2 => H.band b h1 (h2.trans hr)) (H.exists_equiv hr.le)
  exact ⟨J, hJ⟩

/-- **Theorem `thm:second`** (`n = k + 1 ≥ 2`, `d = k + 2`): assume that
`Y_d = Q_d ∪_f D_*` has the homotopy type of a CW complex. There is `ε_n > 0` with
`r*_n + ε_n < ζ_{n-1}` such that for `r*_n < r < r*_n + ε_n`,
`|VR(S^n; r)| ≃ S^n ∗ Y_d`, and all inclusions between scales in this interval are homotopy
equivalences. -/
theorem thm_second (hk : 1 ≤ k) [TauCeti.CWType (Yd hk)] :
    ∃ ε > 0, rStar (k + 1) + ε < zeta (k + 1 - 1) ∧
      (∀ r (h0 : 0 < r), rStar (k + 1) < r → r < rStar (k + 1) + ε →
        Nonempty (Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere (k + 1)) (Yd hk))) ∧
      (∀ r r' (h0 : 0 < r) (h0' : 0 < r') (hrr : r ≤ r'), rStar (k + 1) < r →
        r' < rStar (k + 1) + ε →
        ∃ e : Realization (vietorisRipsComplex (GeoSphere (k + 1)) r h0) ≃ₕ
            Realization (vietorisRipsComplex (GeoSphere (k + 1)) r' h0'),
          e.toFun = ⟨realizationMap (vietorisRipsComplex_mono _ h0 h0' hrr),
            continuous_realizationMap _⟩) := by
  obtain ⟨ε, hε, hεz, H⟩ := rightPlateauHyp_rStar hk
  obtain ⟨eY, -⟩ := exists_homotopyEquiv_Yd hk (N := k + 5) le_rfl
  have : TauCeti.CWType (BLaw (k + 2) (k + 5) (-cos (rStar (k + 1))) fun _ => True) :=
    eY.cwType
  refine ⟨ε, hε, hεz, fun r h0 htr hr => ?_, fun r r' h0 h0' hrr htr hr' =>
    right_plateau_incl H h0 h0' htr hrr hr'⟩
  obtain ⟨e⟩ := right_plateau H h0 htr hr
  exact ⟨e.trans (joinHomotopyEquivRight _ eY)⟩

end SphericalRips.Law
