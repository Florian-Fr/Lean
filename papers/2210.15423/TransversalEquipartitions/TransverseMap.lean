module

public import TransversalEquipartitions.TransverseMapSkeleton
public import TransversalEquipartitions.TransverseMapWalsh
public import TopComb.Index.Dihedral.SmoothApprox
public import TopComb.Index.Dihedral.TransversePerturb

@[expose] public section

/-!
# Proposition 6.6: a smooth transverse map

Start with the moment-curve reference map, which has no zeros on the lower skeleton. First take
a uniformly close smooth equivariant approximation. Use a finite family of equivariant bumps
near the possible zeros and choose a small parameter that makes both the product map and its
joined map transverse. The join is smooth on an open neighborhood of its zero set, since at a
zero both factors have nonzero and equal norm.
-/

noncomputable section

open Function MeasureTheory Metric Set TopComb TopComb.Dihedral TopComb.Products
open scoped ContDiff

namespace TransversalEquipartitions

variable {n m e : ℕ}

private theorem nonzero_factors_of_joinConstraints {z : Amb n} (hz : joinConstraints n z = 0) :
    z 0 ≠ 0 ∧ z 1 ≠ 0 := by
  have hsum : jn z - 1 = 0 := congrArg Prod.fst hz
  have hdiff : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.snd hz
  constructor <;> intro h <;>
    simp only [jn, h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsum hdiff <;> linarith

private theorem nonzero_factors_of_sphereConstraints {z : Amb n} (hz : sphereConstraints n z = 0) :
    z 0 ≠ 0 ∧ z 1 ≠ 0 := by
  obtain ⟨h₀, h₁⟩ := (sphereConstraints_eq_zero_iff z).mp hz
  exact ⟨fun h => by simp [h] at h₀, fun h => by simp [h] at h₁⟩

private theorem sphereConstraints_radialProduct {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0) :
    sphereConstraints n (radialProduct z) = 0 := by
  rw [radialProduct_eq_pointsAmbient hz₀ hz₁]
  exact sphereConstraints_pointsAmbient _

private theorem surjective_joinDerivative {f : Amb n → Crd m e} (hf : ContDiff ℝ ∞ f)
    {z : Amb n} (hz₀ : z 0 ≠ 0) (hz₁ : z 1 ≠ 0)
    (h : Surjective (fderiv ℝ (fun w => (joinConstraints n w, (smoothJoinMap f w).2)) z)) :
    Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) z) := by
  let L := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (Crd m e)
  have hs : DifferentiableAt ℝ (fun w => (joinConstraints n w, (smoothJoinMap f w).2)) z :=
    ((contDiff_joinConstraints n).contDiffAt.prodMk
      (contDiffAt_smoothJoinMap hf hz₀ hz₁).snd).differentiableAt (by simp)
  have hderiv := (L.toContinuousLinearMap.hasFDerivAt.comp z hs.hasFDerivAt).add_const (1, 0)
  have eq : (fun w => L (joinConstraints n w, (smoothJoinMap f w).2) + (1, 0)) =
      fun w => (jn w, smoothJoinMap f w) := by
    funext w
    exact Prod.ext (sub_add_cancel (jn w) 1) (add_zero _)
  change HasFDerivAt (fun w => L (joinConstraints n w, (smoothJoinMap f w).2) + (1, 0))
    _ z at hderiv
  rw [eq] at hderiv
  rw [hderiv.fderiv]
  exact L.surjective.comp h

/-- Approximate a continuous equivariant map by a smooth one whose zeros avoid the lower
skeleton and are regular on the product of spheres and on the join. -/
theorem exists_smooth_transverse_near {H : Amb n → Crd m e} (hH : Continuous H)
    (hHe : (dihedralCrdAct n m e).Equivariant (fun q : ℝ × Amb n => H q.2))
    (hskel : ∀ z ∈ productSkeleton n, H z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Amb n → Crd m e, ContDiff ℝ ∞ f ∧
      (dihedralCrdAct n m e).Equivariant (fun q : ℝ × Amb n => f q.2) ∧
      (∀ z, ‖f z - H z‖ < ε) ∧ (∀ z ∈ productSkeleton n, f z ≠ 0) ∧
      (∀ z, sphereConstraints n z = 0 → f z = 0 →
        Surjective (fderiv ℝ (fun w => (sphereConstraints n w, f w)) z)) ∧
      ∀ z, jn z = 1 → smoothJoinMap f z = 0 →
        Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) z) := by
  obtain ⟨μ, hμ, hmargin⟩ := exists_margin (isCompact_productSkeleton n) hH.continuousOn hskel
  let δ := min ε (μ / 2)
  have hδ : 0 < δ := lt_min hε (half_pos hμ)
  let D := dihedralCrdAct n m e
  obtain ⟨g₀, hg₀, hge₀, hnear₀⟩ := D.exists_contDiff_equivariant_near (⊤ : ℕ∞)
    (hH.comp continuous_snd) hHe (half_pos hδ)
  let g : Amb n → Crd m e := fun z => g₀ (0, z)
  have hg : ContDiff ℝ ∞ g := hg₀.comp (contDiff_const.prodMk contDiff_id)
  have hge : D.Equivariant (fun q : ℝ × Amb n => g q.2) :=
    ⟨fun _ z => hge₀.map_A₀ 0 z, fun _ z => hge₀.map_A₁ 0 z, fun _ z => hge₀.map_Aτ 0 z⟩
  let S : Set (Amb n) := {z | sphereConstraints n z = 0 ∧ ‖H z‖ ≤ μ / 2}
  have hS : IsCompact S := (isCompact_sphereConstraints n).inter_right
    (isClosed_le hH.norm continuous_const)
  have hSfree : ∀ z ∈ S, D.Free z := by
    intro z hz
    refine free_of_notMem_productSkeleton hz.1 fun h => ?_
    have hb : ‖H z‖ ≤ μ / 2 := hz.2
    linarith [hmargin z h]
  obtain ⟨k, A, C, hC, hA, hAe, hAonto, hAbound⟩ := D.exists_transversePerturbationFamily hS hSfree
  let P := Fin k → Crd m e
  borelize P
  let vol : Measure P := Measure.addHaar
  let U : Set (Amb n) := {z | z 0 ≠ 0 ∧ z 1 ≠ 0 ∧ radialProduct z ∈ S}
  let B (z : Amb n) : P →L[ℝ] Crd m e := (‖z 0‖ * ‖z 1‖) • A (radialProduct z)
  have hProd := ae_transverseParameter vol (U := S) (c := sphereConstraints n) (f := g) (B := A)
    (fun z _ => (contDiff_sphereConstraints n).contDiffAt) (fun z _ => hg.contDiffAt)
    (fun z _ p => hA.contDiffAt)
    (fun z hz =>
      let h := nonzero_factors_of_sphereConstraints hz.1
      surjective_fderiv_sphereConstraints_of_ne h.1 h.2) hAonto
  have hJoin := ae_transverseParameter vol (U := U) (c := joinConstraints n)
    (f := fun z => (smoothJoinMap g z).2) (B := B)
    (fun z _ => (contDiff_joinConstraints n).contDiffAt)
    (fun z hz => (contDiffAt_smoothJoinMap hg hz.1 hz.2.1).snd)
    (fun z hz p => by
      change ContDiffAt ℝ ∞ (fun q : Amb n × P =>
        (‖q.1 0‖ * ‖q.1 1‖) • A (radialProduct q.1) q.2) (z, p)
      have hradial : ContDiffAt ℝ ∞ (fun q : Amb n × P => radialProduct q.1) (z, p) :=
        (contDiffAt_radialProduct hz.1 hz.2.1).comp (z, p) contDiffAt_fst
      exact ((contDiffAt_joinWeight hz.1 hz.2.1).comp (z, p) contDiffAt_fst).smul
        (hA.contDiffAt.comp (z, p) (hradial.prodMk contDiffAt_snd)))
    (fun z hz => surjective_fderiv_joinConstraints hz.1 hz.2.1)
    (fun z hz y => by
      have hscale : ‖z 0‖ * ‖z 1‖ ≠ 0 := mul_ne_zero
        (norm_ne_zero_iff.mpr hz.1) (norm_ne_zero_iff.mpr hz.2.1)
      obtain ⟨p, hp⟩ := hAonto _ hz.2.2 ((‖z 0‖ * ‖z 1‖)⁻¹ • y)
      exact ⟨p, by change (‖z 0‖ * ‖z 1‖) • A (radialProduct z) p = y;
                   rw [hp, smul_inv_smul₀ hscale]⟩)
  have hboth := hProd.and hJoin
  have hρ : 0 < δ / (2 * C) := by positivity
  have hBall : (ball (0 : P) (δ / (2 * C))).Nonempty := nonempty_ball.2 hρ
  obtain ⟨p, hp, hpball⟩ := (Measure.dense_of_ae hboth).exists_mem_open isOpen_ball
    hBall
  have hpn : ‖p‖ < δ / (2 * C) := mem_ball_zero_iff.1 hpball
  let f : Amb n → Crd m e := fun z => g z + A z p
  have hf : ContDiff ℝ ∞ f := hg.add (hA.comp (contDiff_id.prodMk contDiff_const))
  have hfe : D.Equivariant (fun q : ℝ × Amb n => f q.2) := D.equivariant_add hge (hAe p)
  have hclose (z : Amb n) : ‖f z - H z‖ < δ := by
    have hsmall : C * ‖p‖ < δ / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hpn
      nlinarith
    calc
      ‖f z - H z‖ = ‖(g z - H z) + A z p‖ := by congr 1; dsimp [f]; abel
      _ ≤ ‖g z - H z‖ + ‖A z p‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hnear₀ (0, z)) ((hAbound z p).trans_lt hsmall)
      _ = δ := add_halves δ
  have hloc {z : Amb n} (hz : sphereConstraints n z = 0) (hfz : f z = 0) : z ∈ S := by
    have hc := hclose z
    rw [hfz, zero_sub, norm_neg] at hc
    exact ⟨hz, hc.le.trans (min_le_right _ _)⟩
  refine ⟨f, hf, hfe, fun z => (hclose z).trans_le (min_le_left _ _), ?_, ?_, ?_⟩
  · intro z hz hfz
    have hh := (hloc hz.1 hfz).2
    linarith [hmargin z hz]
  · exact fun z hz hfz => hp.1 z (hloc hz hfz) hz hfz
  · intro z hz hfz
    have hzc : joinConstraints n z = 0 := Prod.ext (sub_eq_zero.mpr hz) (congrArg Prod.fst hfz)
    obtain ⟨hz₀, hz₁⟩ := nonzero_factors_of_joinConstraints hzc
    have hscale : ‖z 0‖ * ‖z 1‖ ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.mpr hz₀) (norm_ne_zero_iff.mpr hz₁)
    have hfz' : f (radialProduct z) = 0 :=
      (smul_eq_zero.mp (congrArg Prod.snd hfz)).resolve_left hscale
    have hzU : z ∈ U := ⟨hz₀, hz₁, hloc (sphereConstraints_radialProduct hz₀ hz₁) hfz'⟩
    have heq (w : Amb n) : (smoothJoinMap g w).2 + B w p = (smoothJoinMap f w).2 := by
      simp [smoothJoinMap, f, B, smul_add]
    exact surjective_joinDerivative hf hz₀ hz₁
      (by simpa only [heq] using hp.2 z hzU hzc (by rw [heq]; exact congrArg Prod.snd hfz))

open TopComb.MassPartition in
private theorem walsh11_refF_of_diag_no_extra {c : ℕ} (a b : Fin m → ℝ)
    {x : Pt c} (hx : x 1 = x 0) (l : Fin m) (hab : a l < b l) :
    walsh11 (refF c 0 a b x l) = 1 := by
  have hu := uNorm_eq_one (c := c) (e := 0) (x := (x 0 : EuclideanSpace ℝ (Fin (c + 1))))
    (by simp) (fun k => k.elim0)
  have hp := refPoly_ne_zero (c := c) (e := 0) (x := (x 0 : EuclideanSpace ℝ (Fin (c + 1))))
    (by rw [hu]; norm_num)
  have hsum := sum_measureReal_refRegion a b hp hp l hab
  rw [sum_pattern, refRegion_self_eq_empty a b _ l (β := ![0, 1]) (by decide),
    refRegion_self_eq_empty a b _ l (β := ![1, 0]) (by decide)] at hsum
  simp only [measureReal_empty, add_zero] at hsum
  rw [walsh11_refF_of_diag a b hx l, hu, one_pow, one_mul,
    show volume.real _ + volume.real _ = b l - a l by linarith, div_self (sub_pos.mpr hab).ne']

open TopComb.MassPartition in
/-- The smooth map of Proposition 6.6 in Walsh coordinates. It is equivariant, transverse to
zero on the product of spheres and on the join, and has no joined zeros on the lower skeleton.
The positive diagonal of the reference map also gives the sign condition on the smooth map. -/
theorem exists_proposition_6_6_smooth_coordinates {s c : ℕ} (hs : 1 ≤ s)
    (hm : m = 2 ^ s) (hc : c = 3 * 2 ^ (s - 1)) :
    ∃ f : Amb c → Crd m 0, ContDiff ℝ ∞ f ∧
      (dihedralCrdAct c m 0).Equivariant (fun q : ℝ × Amb c => f q.2) ∧
      IsShielded (productMapF f) ∧
      (∀ z ∈ joinSkeleton c, smoothJoinMap f z ≠ 0) ∧
      (∀ z, sphereConstraints c z = 0 → f z = 0 →
        Surjective (fderiv ℝ (fun w => (sphereConstraints c w, f w)) z)) ∧
      ∀ z, jn z = 1 → smoothJoinMap f z = 0 →
        Surjective (fderiv ℝ (fun w => (jn w, smoothJoinMap f w)) z) := by
  have hcm : 2 * c = 3 * m := by
    have hs' : s = s - 1 + 1 := by omega
    conv_lhs => rw [hc]
    conv_rhs => rw [hm, hs', pow_succ]
    ring
  have hm0 : 0 < m := by rw [hm]; positivity
  have hI₀ := intervals_unit m
  have ha₀ : ∀ l, 0 ≤ unitIntervalsLo m l := fun l => by simp [unitIntervalsLo]; positivity
  obtain ⟨κ, hκ, hwall⟩ := exists_scale_cutVal_ne hI₀ ha₀ hcm hm0
  let a : Fin m → ℝ := fun l => κ * unitIntervalsLo m l
  let b : Fin m → ℝ := fun l => κ * unitIntervalsHi m l
  have hI : Intervals a b := hI₀.mul hκ
  have ha : ∀ l, 0 ≤ a l := fun l => mul_nonneg hκ.le (ha₀ l)
  let F := refF c 0 a b
  let G := refG c 0
  let H := ambientCrdMap F G
  have hFG : IsD4Map F G := isD4Map_ref a b hI.lt
  have hHe := equivariant_ambientCrdMap hFG
  have hskel : ∀ z ∈ productSkeleton c, H z ≠ 0 := by
    apply not_zero_on_productSkeleton hHe
    intro z hz h₀ _ hwallz hzero
    have hz0 := (ambientCrdMap_eq_of_sphereConstraints (F := F) (G := G) hz).symm.trans hzero
    have hz' : ptOf z ∈ zeroSet F G := (coordMap_eq_zero_iff hFG.sum_eq_zero _).mp hz0
    have hpoints (i : Fin 2) : ((ptOf z i : EuclideanSpace ℝ (Fin (c + 1)))) 0 = z i 0 :=
      congrArg (fun w : Amb c => w i 0) (pointsAmbient_ptOf hz)
    exact ref_not_mem_zeroSet_wall hI ha hcm hwall (ptOf z) (by rw [hpoints]; exact h₀)
      (by simp only [hpoints]; exact hwallz) hz'
  obtain ⟨f, hf, hfe, hclose, hfskel, hfProd, hfJoin⟩ := exists_smooth_transverse_near
    (continuous_ambientCrdMap hFG) hHe hskel (ε := 1) zero_lt_one
  refine ⟨f, hf, hfe, ?_, ?_, hfProd, hfJoin⟩
  · intro x hx l
    have hRef : (H (pointsAmbient x)).1 l 2 = 1 := by
      dsimp only [H]
      rw [ambientCrdMap_eq_of_sphereConstraints (sphereConstraints_pointsAmbient x),
        ptOf_pointsAmbient]
      exact walsh11_refF_of_diag_no_extra a b hx l (hI.lt l)
    let v := f (pointsAmbient x) - H (pointsAmbient x)
    have hnorm : |v.1 l 2| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (v.1 l) 2).trans
        ((norm_le_pi_norm v.1 l).trans (norm_fst_le v))
    have hpos := (hnorm.trans_lt (hclose (pointsAmbient x)))
    have h1 : (f (pointsAmbient x)).1 l 2 - 1 = v.1 l 2 := by simp [v, hRef]
    rw [← h1, abs_lt] at hpos
    change 0 ≤ walsh (invW ((f (pointsAmbient x)).1 l)) (walshSet 2)
    rw [walsh_invW]
    linarith [hpos.1]
  · intro z hz hz0
    have hd : ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 = 0 := congrArg Prod.fst hz0
    have heq := (sq_eq_sq₀ (norm_nonneg (z 0)) (norm_nonneg (z 1))).mp (sub_eq_zero.mp hd)
    obtain ⟨hz₀, hz₁⟩ := nonzero_factors_of_joinConstraints (z := z)
      (Prod.ext (sub_eq_zero.mpr hz.1) hd)
    have hscale : ‖z 0‖ * ‖z 1‖ ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.mpr hz₀) (norm_ne_zero_iff.mpr hz₁)
    exact hfskel _ (radialProduct_mem_productSkeleton hz heq)
      ((smul_eq_zero.mp (congrArg Prod.snd hz0)).resolve_left hscale)

end TransversalEquipartitions
