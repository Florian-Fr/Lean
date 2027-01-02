import SphericalRips.RipsFinal
import TopComb.EquivariantComparison.FreeWhitehead
import TopComb.GCW.SimplicialAction
import TopComb.Index.Relations
import TopComb.Rips.Critical.CriticalScale
import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering

/-!
# The antipodal action on the strict Vietoris–Rips complexes of the sphere

Write `V_r = VR_<(S^m; r)` (`vietorisRipsComplex (GeoSphere m) r hr`, weak realization) with the
antipodal involution, as an action of `ℤˣ`. This module proves:

* `isFreeAction_vietorisRips`: for `r ≤ π` no simplex of `V_r` contains an antipodal pair, so the
  action on `V_r` is free (part (a) of the coindex corollary);
* `inclusionEquivariant`: the inclusions `V_a ↪ V_b` are equivariant;
* `exists_equivariantHomotopyEquiv_inclusion`: on the first plateau `ζ_m < a ≤ b ≤ r*_m` these
  inclusions are `ℤ/2`-homotopy equivalences (part (b)), from the inclusion part of Theorem
  `thm:firstplateau` (`first_plateau_inclusion`, conditional on the cited `MWCriterion m`
  (proved: `mwCriterion`; hypothesis-free forms `_uncond`)) and the
  equivariant Whitehead theorem for free `G`-CW complexes of the library
  (`TopComb.RelGCWComplex.exists_equivariantHomotopyEquiv_of_free`, tom Dieck II (2.7)); the
  realization of an arbitrary (infinite) simplicial complex with a free simplicial action is a free
  `G`-CW complex (`TopComb.nonempty_gCWComplex_realization_of_free`);
* `coindexGE_of_cnk_lt`, `cnk_le_of_coindexGE`: comparison of the `ℤ/2`-coindex of `V_r` with the
  threshold `Rips.cnk m k` of the closed complexes (Definition 1.1 of arXiv:2301.00246, the number
  `c_{m,k}` of Lim–Mémoli–Wang, arXiv:2612.10355): if `c_{m,k} < r ≤ π` there is an odd map
  `S^k → V_r`, and if there is one with `r < π` then `c_{m,k} ≤ r`.
-/

noncomputable section

open Real Set TopComb TopComb.Rips AbstractSimplicialComplex
open PreAbstractSimplicialComplex

namespace SphericalRips

/-! ## The antipodal action -/

/-- The antipodal involution of the geodesic sphere, as an action of `ℤˣ`. -/
instance instMulActionUnitsGeoSphere (n : ℕ) : MulAction ℤˣ (GeoSphere n) :=
  Z2.ofInvolution (fun x => -x) neg_involutive

theorem neg_one_smul_geoSphere {n : ℕ} (x : GeoSphere n) : (-1 : ℤˣ) • x = -x :=
  Z2.ofInvolution_neg_one_smul neg_involutive x

theorem dist_neg_neg_geoSphere {n : ℕ} (x y : GeoSphere n) : dist (-x) (-y) = dist x y := by
  rw [GeoSphere.dist_neg_left, GeoSphere.dist_neg_right]; ring

theorem dist_units_smul {n : ℕ} (g : ℤˣ) (x y : GeoSphere n) : dist (g • x) (g • y) = dist x y := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [neg_one_smul_geoSphere, neg_one_smul_geoSphere, dist_neg_neg_geoSphere]

/-- The antipodal action is simplicial on `VR(S^n; r)`. -/
instance instIsSimplicialActionVR (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (vietorisRipsComplex (GeoSphere n) r hr).IsSimplicialAction ℤˣ where
  smul_mem g σ hσ := by
    rw [mem_vietorisRipsComplex_iff] at hσ ⊢
    refine ⟨hσ.1.map, fun x hx y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    change dist (g • u) (g • v) < r
    rw [dist_units_smul]
    exact hσ.2 u hu v hv

/-- The antipodal action on the weak realization of `VR(S^n; r)`. -/
instance instMulActionUnitsVR (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MulAction ℤˣ (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  realizationMulAction _ ℤˣ

instance instContinuousConstSMulVR (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ContinuousConstSMul ℤˣ (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  continuousConstSMul_realization _ ℤˣ

instance instContinuousSMulVR (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ContinuousSMul ℤˣ (vietorisRipsComplex (GeoSphere n) r hr).Realization :=
  ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩

theorem smul_val_vietorisRips {n : ℕ} {r : ℝ} {hr : 0 < r} (g : ℤˣ)
    (x : (vietorisRipsComplex (GeoSphere n) r hr).Realization) :
    (g • x).1 = Finsupp.mapDomain (g • ·) x.1 :=
  realizationMulAction_smul_val _ g x

/-! ## Part (a): the action is free for `r ≤ π` -/

/-- For `r ≤ π` no simplex of `VR_<(S^n; r)` contains a pair of antipodal points. -/
theorem neg_not_mem_of_mem_vietorisRips {n : ℕ} {r : ℝ} {hr : 0 < r} (hrπ : r ≤ π)
    {σ : Finset (GeoSphere n)} (hσ : σ ∈ vietorisRipsComplex (GeoSphere n) r hr)
    {x : GeoSphere n} (hx : x ∈ σ) : -x ∉ σ := fun hx' => by
  have h := (mem_vietorisRipsComplex_iff.mp hσ).2 x hx (-x) hx'
  rw [GeoSphere.dist_self_neg] at h
  linarith

/-- **Part (a).** For `0 < r ≤ π` the antipodal action on the weak realization of
`VR_<(S^n; r)` is free. -/
theorem isFreeAction_vietorisRips {n : ℕ} {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    IsFreeAction ℤˣ (vietorisRipsComplex (GeoSphere n) r hr).Realization := by
  refine (isFreeAction_realization_iff _ ℤˣ).2 fun g σ hσ hg => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · rfl
  · exfalso
    obtain ⟨x, hx⟩ := (mem_vietorisRipsComplex_iff.mp hσ).1
    refine neg_not_mem_of_mem_vietorisRips hrπ hσ hx ?_
    rw [← hg, ← neg_one_smul_geoSphere]
    exact Finset.mem_map_of_mem _ hx

/-! ## Part (b): the equivariant first plateau -/

/-- The inclusion `VR_<(S^n; a) ↪ VR_<(S^n; b)` of weak realizations, as an equivariant map. -/
def inclusionEquivariant (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    EquivariantMap ℤˣ (vietorisRipsComplex (GeoSphere n) a ha).Realization
      (vietorisRipsComplex (GeoSphere n) b (ha.trans_le hab)).Realization where
  toFun := realizationMap (vietorisRipsComplex_mono _ ha (ha.trans_le hab) hab)
  continuous_toFun := continuous_realizationMap _
  map_smul' g x := Subtype.ext <| by
    change ((realizationMap (vietorisRipsComplex_mono _ ha (ha.trans_le hab) hab) (g • x)).1 :
      GeoSphere n →₀ ℝ) = _
    rw [realizationMap_val, smul_val_vietorisRips, smul_val_vietorisRips]
    rfl

@[simp] theorem coe_inclusionEquivariant (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ⇑(inclusionEquivariant n ha hab) =
      realizationMap (vietorisRipsComplex_mono _ ha (ha.trans_le hab) hab) := rfl

/-- A free simplicial action makes `VR_<(S^n; r)` a `ℤ/2`-CW complex. -/
theorem nonempty_gCWComplex_vietorisRips {n : ℕ} {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    Nonempty (GCWComplex ℤˣ (univ : Set (vietorisRipsComplex (GeoSphere n) r hr).Realization)) :=
  nonempty_gCWComplex_realization_of_free _ ℤˣ
    ((isFreeAction_realization_iff _ ℤˣ).1 (isFreeAction_vietorisRips hr hrπ))

/-- **Equivariant Whitehead for the Rips complexes.** For `0 < a ≤ b ≤ π`, if the inclusion
`VR_<(S^n; a) ↪ VR_<(S^n; b)` is a homotopy equivalence, it is a `ℤ/2`-homotopy equivalence. -/
theorem exists_equivariantHomotopyEquiv_of_homotopyEquiv {n : ℕ} {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbπ : b ≤ π)
    (h : ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) a ha).Realization
        (vietorisRipsComplex (GeoSphere n) b (ha.trans_le hab)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ ha (ha.trans_le hab) hab)) :
    ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere n) a ha).Realization
        (vietorisRipsComplex (GeoSphere n) b (ha.trans_le hab)).Realization,
      e.toFun = inclusionEquivariant n ha hab := by
  obtain ⟨X⟩ := nonempty_gCWComplex_vietorisRips (n := n) ha (hab.trans hbπ)
  obtain ⟨Y⟩ := nonempty_gCWComplex_vietorisRips (n := n) (ha.trans_le hab) hbπ
  obtain ⟨e, he⟩ := h
  exact X.exists_equivariantHomotopyEquiv_of_free Y (isFreeAction_vietorisRips _ (hab.trans hbπ))
    (isFreeAction_vietorisRips _ hbπ) _ ⟨e, ContinuousMap.ext fun x => congrFun he x⟩

/-- **Part (b) of the coindex corollary.** For `n ≥ 2` and `ζ_n < a ≤ b ≤ r*_n`, conditional on
the cited gap criterion `MWCriterion n` (proved: `mwCriterion`; hypothesis-free forms `_uncond`), the inclusion `VR_<(S^n; a) ↪ VR_<(S^n; b)` is a
`ℤ/2`-homotopy equivalence for the antipodal actions. -/
theorem exists_equivariantHomotopyEquiv_inclusion {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n)
    {a b : ℝ} (ha : zeta n < a) (hab : a ≤ b) (hb : b ≤ rStar n) :
    ∃ (h0 : 0 < a),
      ∃ e : EquivariantHomotopyEquiv ℤˣ (vietorisRipsComplex (GeoSphere n) a h0).Realization
          (vietorisRipsComplex (GeoSphere n) b (h0.trans_le hab)).Realization,
        e.toFun = inclusionEquivariant n h0 hab := by
  obtain ⟨h0, h⟩ := first_plateau_inclusion hn hMW ha hab hb
  exact ⟨h0, exists_equivariantHomotopyEquiv_of_homotopyEquiv h0 hab
    (hb.trans (rStar_lt_pi (by omega)).le) ⟨h.choose, h.choose_spec⟩⟩

/-! ## Comparison with the closed complexes and the thresholds `c_{m,k}` -/

/-- The strict Rips graph of the geodesic sphere, as the data of a flag complex with the antipodal
involution. -/
def strictGraph (n : ℕ) {r : ℝ} (hr : r ≤ π) : FlagComplex.Data (GeoSphere n) where
  R i j := dist i j < r
  s := Equiv.neg _
  ss := neg_neg
  symm i j h := by rwa [dist_comm]
  swap i j := by
    change dist (-i) j < r ↔ dist i (-j) < r
    rw [GeoSphere.dist_neg_left, GeoSphere.dist_neg_right]
  noPair i := by
    change ¬ dist i (-i) < r
    rw [GeoSphere.dist_self_neg]
    exact hr.not_gt

theorem strictGraph_refl {n : ℕ} {r : ℝ} (hr : r ≤ π) (h : 0 < r) :
    FlagComplex.Refl (strictGraph n hr) := fun i => by
  change dist i i < r
  rwa [dist_self]

/-- The flag complex of `strictGraph` is `VR_<(S^n; r)`. -/
theorem complex_strictGraph {n : ℕ} {r : ℝ} (hr : r ≤ π) (h : 0 < r) :
    FlagComplex.complex (strictGraph n hr) (strictGraph_refl hr h) =
      vietorisRipsComplex (GeoSphere n) r h := rfl

/-- The involution of the flag complex is the action of `-1`. -/
theorem flagAction_strictGraph {n : ℕ} {r : ℝ} (hr : r ≤ π) (h : 0 < r)
    (x : (vietorisRipsComplex (GeoSphere n) r h).Realization) :
    FlagComplex.action (strictGraph_refl hr h) x = (-1 : ℤˣ) • x := by
  refine Subtype.ext ?_
  refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans ?_
  rw [smul_val_vietorisRips]
  exact congrArg (Finsupp.mapDomain · x.1) (funext fun v => (neg_one_smul_geoSphere v).symm)

theorem coindexGE_iff_flag {n k : ℕ} {r : ℝ} (hr : r ≤ π) (h : 0 < r) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r h).Realization k ↔
      CoindexGE (FlagComplex.action (strictGraph_refl (n := n) hr h)) k := by
  have he : (fun x : (vietorisRipsComplex (GeoSphere n) r h).Realization => (-1 : ℤˣ) • x) =
      ⇑(FlagComplex.action (strictGraph_refl (n := n) hr h)) :=
    (funext (flagAction_strictGraph hr h)).symm
  change CoindexGE _ k ↔ _
  rw [he]
  exact Iff.rfl

/-- An odd map from `S^k` to the closed complex at the scale `s` gives one to `VR_<(S^n; r)` for
`s < r ≤ π`. -/
theorem coindexGE_of_closed {n k : ℕ} {s r : ℝ} (h0 : 0 ≤ s) (hsr : s < r) (hr : r ≤ π)
    (hs : s < π) (hc : CoindexGE (Rips.action (Rips.whole n) hs h0) k) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r (h0.trans_lt hsr)).Realization k :=
  (coindexGE_iff_flag hr _).2 <| flag_coindex_map (Rips.refl _ hs h0)
    (strictGraph_refl hr (h0.trans_lt hsr)) GeoSphere.ofSphere
    (fun i j hij => by
      change dist (GeoSphere.ofSphere i) (GeoSphere.ofSphere j) < r
      rw [GeoSphere.dist_eq_theta]
      exact lt_of_le_of_lt hij hsr)
    (fun _ => rfl) hc

/-- An odd map from `S^k` to `VR_<(S^n; r)`, `r < π`, gives one to the closed complex at the same
scale. -/
theorem closed_of_coindexGE {n k : ℕ} {r : ℝ} (h0 : 0 < r) (hr : r < π)
    (hc : Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r h0).Realization k) :
    CoindexGE (Rips.action (Rips.whole n) hr h0.le) k :=
  flag_coindex_map (strictGraph_refl hr.le h0) (Rips.refl _ hr h0.le) GeoSphere.toSphere
    (fun i j hij => by
      change Rips.θ i.toSphere j.toSphere ≤ r
      rw [← GeoSphere.dist_eq_theta]
      exact le_of_lt hij)
    (fun _ => rfl) ((coindexGE_iff_flag hr.le h0).1 hc)

/-- If `c_{n,k} < r ≤ π`, there is an odd map `S^k → VR_<(S^n; r)`. -/
theorem coindexGE_of_cnk_lt {n k : ℕ} {r : ℝ} (hk : cnk n k < r) (hr : r ≤ π) :
    Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r ((cnk_nonneg n k).trans_lt hk)).Realization
      k := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hk
  have hsπ : s < π := hs2.trans_le hr
  exact coindexGE_of_closed ((cnk_nonneg n k).trans hs1.le) hs2 hr hsπ
    (coindex_of_cnk_lt hs1 hsπ)

/-- If there is an odd map `S^k → VR_<(S^n; r)` with `0 < r < π`, then `c_{n,k} ≤ r`. -/
theorem cnk_le_of_coindexGE {n k : ℕ} {r : ℝ} (h0 : 0 < r) (hr : r < π)
    (hc : Z2.CoindexGE (vietorisRipsComplex (GeoSphere n) r h0).Realization k) : cnk n k ≤ r :=
  cnk_le_of_coindex h0.le hr (closed_of_coindexGE h0 hr hc)

end SphericalRips
