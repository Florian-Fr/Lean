import SphericalRips.RipsAttachRetract

/-!
# The boundary of the split-weight disk bundle is a cofibration

Manuscript, Lemma `lem:attach`: "The inclusion `S_j ↪ D_j` is a cofibration, so the pushout is a
homotopy pushout." For the split-weight disk bundle `D_N` of the non-merging law spaces, the
collar is the radial push of the merged weights `W ∈ P(X)` about the centre `ctr`,
`W ↦ ctr + k (W - ctr)` with `k = pushFactor t (gauge (W - ctr))`, distributed over the labels of
each point in proportion to their weights:

`p_i ↦ k p_i - (k - 1) ctr_{e(i)} (p_i / W_{e(i)})`.

Where a point carries no weight the formula gives zero; there the gauge is one, so `k = 1`
(`pushFactor_of_one`), and continuity follows from a squeeze (`continuous_mul_div_of_le`).
The merged weights move by the radial push (`wt_scaleFib`), the formula only sees the key of the
rotated law, the merged law and the copy (`dKey_scale`), so it descends to `D_N`.

* `snNDR hN D : TauCeti.NDRPair (SN D N)`, control `2 (1 - gauge)` of the merged law, deformation
  the proportional radial push;
* `hasHomotopyExtensionProperty_SN`: `S_N ⊂ D_N` is a cofibration.
-/

noncomputable section

open Finset Topology unitInterval Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

/-! ## A squeeze -/

/-- `a · (b / c)` is continuous when `0 ≤ b ≤ c` and `a` vanishes where `c` does. -/
theorem continuous_mul_div_of_le {Y : Type*} [TopologicalSpace Y] {a b c : Y → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hb0 : ∀ y, 0 ≤ b y)
    (hbc : ∀ y, b y ≤ c y) (hac : ∀ y, c y = 0 → a y = 0) :
    Continuous fun y => a y * (b y / c y) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases h0 : c y₀ = 0
  · have hval : a y₀ * (b y₀ / c y₀) = 0 := by rw [h0, div_zero, mul_zero]
    rw [ContinuousAt, hval]
    have hbound : ∀ y, ‖a y * (b y / c y)‖ ≤ |a y| := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      have : |b y / c y| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (hb0 y)]
        by_cases hcy : c y = 0
        · rw [hcy, abs_zero, div_zero]; exact zero_le_one
        · rw [abs_of_nonneg ((hb0 y).trans (hbc y))]
          exact div_le_one_of_le₀ (hbc y) ((hb0 y).trans (hbc y))
      nlinarith [abs_nonneg (a y)]
    refine squeeze_zero_norm hbound ?_
    have := (continuous_abs.comp ha).tendsto y₀
    simp only [Function.comp_apply, hac y₀ h0, abs_zero] at this
    exact this
  · exact (ha.continuousAt).mul ((hb.continuousAt).div hc.continuousAt h0)

/-- Sums over labels of a function vanishing at weight zero only see the key. -/
theorem sum_eq_of_lawKey_eq' {m N : ℕ} {M : Type*} [AddCommMonoid M]
    {z z' : (Fin N → Eu m) × (Fin N → ℝ)} (h : lawKey z = lawKey z') (F : Eu m × ℝ → M)
    (hF : ∀ x, F (x, 0) = 0) : ∑ i, F (z.1 i, z.2 i) = ∑ i, F (z'.1 i, z'.2 i) := by
  have key : ∀ y : (Fin N → Eu m) × (Fin N → ℝ),
      ∑ i, F (y.1 i, y.2 i) = ((lawKey y).map F).sum := by
    intro y
    set M0 := Finset.univ.val.map fun i => (y.1 i, y.2 i)
    have h1 : ∑ i, F (y.1 i, y.2 i) = (M0.map F).sum := by rw [Multiset.map_map]; rfl
    have h2 : (M0.map F).sum = ((M0.filter fun a => a.2 ≠ 0).map F).sum +
        ((M0.filter fun a => ¬ a.2 ≠ 0).map F).sum := by
      rw [← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]
    have h3 : ((M0.filter fun a => ¬ a.2 ≠ 0).map F).sum = 0 := by
      refine Multiset.sum_eq_zero fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      have h := not_not.mp (Multiset.mem_filter.mp ha).2
      obtain ⟨x, p⟩ := a
      simp only at h
      subst h
      exact hF x
    rw [h1, h2, h3, add_zero]; rfl
  rw [key z, key z', h]

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-! ## The proportional radial push -/

section Scale

variable (D : AttData m α X)

/-- The centre weight at the point of a label, `ctr (e(i))`, via bump functions. -/
def cctr (g : SOg m) (v : Eu m) : ℝ := ∑ e, ctr D.inj e * bump D.inj (rot m g (X e)) v

theorem cctr_rot (g : SOg m) (e : ι) : cctr D g (rot m g (X e)) = ctr D.inj e := by
  classical
  unfold cctr
  rw [sum_eq_single e]
  · have : bump D.inj (rot m g (X e)) (rot m g (X e)) = 1 := by
      simp [bump]
    rw [this, mul_one]
  · intro e' _ he'
    have hb : bump D.inj (rot m g (X e')) (rot m g (X e)) = 0 := by
      unfold bump
      rw [(rot m g).dist_map]
      have := bump_range D.inj e' e
      unfold bump at this
      rw [this]
      have hne : X e ≠ X e' := fun h => he' (D.inj h).symm
      simp [hne]
    rw [hb, mul_zero]
  · simp

/-- The push factor of a point of `D_N`. -/
def kFac (t : I) (d : DN X N α) : ℝ := pushFactor t (dGauge D.inj (merge D d))

/-- The proportionally pushed weights of a label. -/
def scaleW (k cc Mv a : ℝ) : ℝ := k * a - (k - 1) * (cc * (a / Mv))

theorem scaleW_zero (k cc Mv : ℝ) : scaleW k cc Mv 0 = 0 := by simp [scaleW]

theorem scaleW_one (cc Mv a : ℝ) : scaleW 1 cc Mv a = a := by simp [scaleW]

/-- The pushed weights of a fibre point `w` (rotated by `g`) with factor `k`. -/
def scaleP (g : SOg m) (k : ℝ) (w : Fib X N α) (i : Fin N) : ℝ :=
  scaleW k (cctr D g (rot m g (fx w i))) (lmass w i) (fp w i)

theorem scaleP_eq (g : SOg m) (k : ℝ) (w : Fib X N α) (i : Fin N) :
    scaleP D g k w i = scaleW k (ctr D.inj (idxX X w i)) (lmass w i) (fp w i) := by
  rw [scaleP, ← X_idxX w i, cctr_rot]

omit [Fintype ι] [DecidableEq ι] in
theorem fp_le_lmass (w : Fib X N α) (i : Fin N) : fp w i ≤ lmass w i := by
  classical
  unfold lmass mass
  have := single_le_sum (f := fun j => if fx w j = fx w i then fp w j else 0)
    (fun j _ => by split_ifs <;> simp [fp_nonneg w j]) (mem_univ i)
  simpa using this

/-- The merged weights after the push: `wt' = ctr + k (wt - ctr)` (where the old merged weight
vanishes, provided `k = 1` there). -/
theorem mass_scaleP (g : SOg m) (k : ℝ) (w : Fib X N α) (e : ι)
    (hk : wt w e = 0 → k = 1) :
    mass (fx w) (scaleP D g k w) (X e) = k * wt w e - (k - 1) * ctr D.inj e := by
  classical
  have hsum : ∑ i, (if fx w i = X e then fp w i else 0) = wt w e := rfl
  unfold mass
  have h1 : ∀ i, (if fx w i = X e then scaleP D g k w i else 0) =
      k * (if fx w i = X e then fp w i else 0) -
        (k - 1) * (ctr D.inj e * ((if fx w i = X e then fp w i else 0) / wt w e)) := by
    intro i
    split_ifs with h
    · rw [scaleP_eq, scaleW]
      have hid : idxX X w i = e := D.inj ((X_idxX w i).trans h)
      rw [hid, lmass_eq_wt, hid]
    · simp
  simp only [h1, sum_sub_distrib, ← mul_sum, ← sum_div, hsum]
  by_cases h0 : wt w e = 0
  · rw [hk h0, h0]; ring
  · rw [div_self h0]; ring

end Scale


section Deform

variable (D : AttData m α X)

omit [DecidableEq ι] in
include D in
/-- Regrouping a weighted tuple with points in `X` by the points of `X`. -/
theorem sum_regroup' {M : Type*} [AddCommMonoid M] [Module ℝ M] {x : Fin N → Eu m}
    (hx : ∀ i, x i ∈ Set.range X) (q : Fin N → ℝ) (f : Eu m → M) :
    ∑ i, q i • f (x i) = ∑ e, mass x q (X e) • f (X e) := by
  classical
  simp only [mass, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨e₀, he₀⟩ := hx i
  rw [← he₀, sum_eq_single e₀]
  · simp
  · intro e _ he
    have hne : ¬ X e₀ = X e := fun h => he (D.inj h.symm)
    simp [hne]
  · simp

/-- The pushed disk vector of a fibre point. -/
def pushV (t : I) (w : Fib X N α) : Disk (pGauge D.inj) :=
  diskPush (isDiskGauge_pGauge D.inj D.intPt) (t, mergeDisk D w)

theorem kFac_dMk (t : I) (q : SOg m × Fib X N α) :
    kFac D t (dMk q) = pushFactor t (pGauge D.inj (mergeDisk D q.2).1) := rfl

theorem kFac_eq_one_of (t : I) (q : SOg m × Fib X N α) (e : ι) (he : wt q.2 e = 0) :
    kFac D t (dMk q) = 1 := by
  have hS : dMk q ∈ SN D N := (dMk_mem_SN_iff D q).mpr ⟨e, he⟩
  change pushFactor t (dGauge D.inj (merge D (dMk q))) = 1
  have h1 : dGauge D.inj (merge D (dMk q)) = 1 := hS
  rw [h1, pushFactor_of_one]

theorem scaleP_isBal (t : I) (q : SOg m × Fib X N α) :
    IsBal (fx q.2) univ (scaleP D q.1 (kFac D t (dMk q)) q.2) := by
  set k := kFac D t (dMk q)
  have hk : ∀ e, wt q.2 e = 0 → k = 1 := fun e he => kFac_eq_one_of D t q e he
  have hW : IsBal X univ (ctr D.inj + ((pushV D t q.2 : plane X) : ι → ℝ)) :=
    (mem_diskSet_pGauge_iff D.inj D.intPt _).mp (pushV D t q.2).2
  have hWe : ∀ e, (ctr D.inj + ((pushV D t q.2 : plane X) : ι → ℝ)) e =
      k * wt q.2 e - (k - 1) * ctr D.inj e := by
    intro e
    change ctr D.inj e + (k • (wt q.2 - ctr D.inj)) e = _
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hm : ∀ e, mass (fx q.2) (scaleP D q.1 k q.2) (X e) =
      (ctr D.inj + ((pushV D t q.2 : plane X) : ι → ℝ)) e := by
    intro e; rw [mass_scaleP D q.1 k q.2 e (hk e), hWe]
  refine ⟨fun i => ?_, fun i hi => absurd (mem_univ i) hi, ?_, ?_⟩
  · rw [scaleP_eq, scaleW]
    set e := idxX X q.2 i
    have hle := fp_le_lmass q.2 i
    have h0 := fp_nonneg q.2 i
    rw [lmass_eq_wt] at hle ⊢
    by_cases hz : wt q.2 e = 0
    · have : fp q.2 i = 0 := le_antisymm (hz ▸ hle) h0
      simp [this]
    · have hpos : 0 < wt q.2 e := lt_of_le_of_ne (h0.trans hle) (Ne.symm hz)
      have hW' := hW.1 e
      rw [hWe] at hW'
      have : k * fp q.2 i - (k - 1) * (ctr D.inj e * (fp q.2 i / wt q.2 e)) =
          fp q.2 i / wt q.2 e * (k * wt q.2 e - (k - 1) * ctr D.inj e) := by
        field_simp
      rw [this]
      exact mul_nonneg (div_nonneg h0 hpos.le) hW'
  · have := sum_regroup' D (x := fx q.2) q.2.2 (scaleP D q.1 k q.2) (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
    simp only [hm]
    exact hW.2.2.1
  · have := sum_regroup' D (x := fx q.2) q.2.2 (scaleP D q.1 k q.2) id
    simp only [id] at this
    rw [this]
    simp only [hm]
    exact hW.2.2.2

/-- The proportionally pushed fibre point. -/
def scaleFib (t : I) (q : SOg m × Fib X N α) : Fib X N α :=
  ⟨⟨(fx q.2, scaleP D q.1 (kFac D t (dMk q)) q.2), q.2.1.2.1, trivial, scaleP_isBal D t q⟩,
    q.2.2⟩

theorem wt_scaleFib (t : I) (q : SOg m × Fib X N α) :
    wt (scaleFib D t q) = ctr D.inj + ((pushV D t q.2 : plane X) : ι → ℝ) := by
  funext e
  change mass (fx q.2) (scaleP D q.1 (kFac D t (dMk q)) q.2) (X e) = _
  rw [mass_scaleP D _ _ _ e (kFac_eq_one_of D t q e)]
  change _ = ctr D.inj e + (kFac D t (dMk q) • (wt q.2 - ctr D.inj)) e
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem continuous_kFac : Continuous fun p : I × DN X N α => kFac D p.1 p.2 := by
  have hg : Continuous fun d : DN X N α => dGauge D.inj (merge D d) :=
    (continuous_attGauge _ _ _ (isDiskGauge_pGauge D.inj D.intPt)).comp (merge D).continuous
  have h2 : Continuous fun p : I × DN X N α => (p.1, dGauge D.inj (merge D p.2)) :=
    continuous_fst.prodMk (hg.comp continuous_snd)
  exact continuous_pushFactor.comp
    (f := fun p : I × DN X N α => (p.1, dGauge D.inj (merge D p.2))) h2

theorem continuous_cctr : Continuous fun p : SOg m × Eu m => cctr D p.1 p.2 := by
  unfold cctr
  refine continuous_finsetSum _ fun e _ => continuous_const.mul ?_
  have h1 : Continuous fun p : SOg m × Eu m => (rot m p.1 (X e), p.2) :=
    (continuous_rot_apply.comp (f := fun p : SOg m × Eu m => (p.1, X e))
      (continuous_fst.prodMk continuous_const)).prodMk continuous_snd
  exact (continuous_bump D.inj).comp (f := fun p : SOg m × Eu m => (rot m p.1 (X e), p.2)) h1

theorem continuous_scaleFib :
    Continuous fun p : I × (SOg m × Fib X N α) => scaleFib D p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine (continuous_fx.comp (continuous_snd.comp continuous_snd)).prodMk
    (continuous_pi fun i => ?_)
  have hk : Continuous fun p : I × (SOg m × Fib X N α) => kFac D p.1 (dMk p.2) := by
    have h0 : Continuous fun p : I × (SOg m × Fib X N α) => (p.1, dMk p.2) :=
      continuous_fst.prodMk (continuous_dMk.comp continuous_snd)
    exact (continuous_kFac D).comp
      (f := fun p : I × (SOg m × Fib X N α) => (p.1, (dMk p.2 : DN X N α))) h0
  have hw : Continuous fun p : I × (SOg m × Fib X N α) => p.2.2 :=
    continuous_snd.comp continuous_snd
  have hcc : Continuous fun p : I × (SOg m × Fib X N α) =>
      cctr D p.2.1 (rot m p.2.1 (fx p.2.2 i)) := by
    have h1 : Continuous fun p : I × (SOg m × Fib X N α) => (p.2.1, fx p.2.2 i) :=
      (continuous_fst.comp continuous_snd).prodMk ((continuous_apply i).comp
        (continuous_fx.comp hw))
    have h2 : Continuous fun p : I × (SOg m × Fib X N α) => (p.2.1, rot m p.2.1 (fx p.2.2 i)) :=
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_rot_apply.comp (f := fun p : I × (SOg m × Fib X N α) => (p.2.1, fx p.2.2 i))
          h1)
    exact (continuous_cctr D).comp
      (f := fun p : I × (SOg m × Fib X N α) => (p.2.1, rot m p.2.1 (fx p.2.2 i))) h2
  have hp : Continuous fun p : I × (SOg m × Fib X N α) => fp p.2.2 i :=
    (continuous_apply i).comp (continuous_fp.comp hw)
  have hM : Continuous fun p : I × (SOg m × Fib X N α) => lmass p.2.2 i :=
    (continuous_lmass D.inj i).comp hw
  change Continuous fun p : I × (SOg m × Fib X N α) =>
    kFac D p.1 (dMk p.2) * fp p.2.2 i - (kFac D p.1 (dMk p.2) - 1) *
      (cctr D p.2.1 (rot m p.2.1 (fx p.2.2 i)) * (fp p.2.2 i / lmass p.2.2 i))
  have hmd : Continuous fun p : I × (SOg m × Fib X N α) =>
      ((kFac D p.1 (dMk p.2) - 1) * cctr D p.2.1 (rot m p.2.1 (fx p.2.2 i))) *
        (fp p.2.2 i / lmass p.2.2 i) := by
    refine continuous_mul_div_of_le ((hk.sub continuous_const).mul hcc) hp hM
      (fun p => fp_nonneg _ i) (fun p => fp_le_lmass _ i) fun p h0 => ?_
    rw [lmass_eq_wt] at h0
    rw [kFac_eq_one_of D p.1 p.2 _ h0, sub_self, zero_mul]
  refine (hk.mul hp).sub ?_
  convert hmd using 2 with p
  ring

theorem cctr_mul (g : SOg m) (h : attGrp X) (v : Eu m) : cctr D (g * h) v = cctr D g v := by
  unfold cctr
  have hc := fun e => congrFun (permL_ctr D.inj h) e
  simp only [permL_apply] at hc
  rw [← Equiv.sum_comp (attPerm D.inj h).symm]
  refine sum_congr rfl fun e _ => ?_
  rw [hc, map_mul, orthEu_mul_apply, rot_attPerm_symm]

theorem dKey_scale (t : I) {q q' : SOg m × Fib X N α} (h : dKey X q = dKey X q') :
    dKey X (q.1, scaleFib D t q) = dKey X (q'.1, scaleFib D t q') := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hd : dMk q = dMk q' := dMk_eq_iff.mpr h
  refine Prod.ext h1 ?_
  obtain ⟨k, hk1, -⟩ := wt_of_dKey_eq D.inj h
  change lawKey (fun i => rot m q.1 (fx q.2 i), scaleP D q.1 (kFac D t (dMk q)) q.2) =
    lawKey (fun i => rot m q'.1 (fx q'.2 i), scaleP D q'.1 (kFac D t (dMk q')) q'.2)
  rw [hd]
  set kk := kFac D t (dMk q')
  let Ψ : Eu m → ℝ → ℝ := fun v a =>
    scaleW kk (cctr D q.1 v) (mass (fun i => rot m q.1 (fx q.2 i)) (fp q.2) v) a
  have hΨ : ∀ (y : SOg m × Fib X N α), dKey X y = dKey X q → ∀ i,
      scaleP D y.1 kk y.2 i = Ψ (rot m y.1 (fx y.2 i)) (fp y.2 i) := by
    intro y hy i
    obtain ⟨-, hy2⟩ := Prod.mk.inj hy
    obtain ⟨k', hk', -⟩ := wt_of_dKey_eq D.inj hy.symm
    have hc : cctr D y.1 (rot m y.1 (fx y.2 i)) = cctr D q.1 (rot m y.1 (fx y.2 i)) := by
      rw [hk', cctr_mul]
    have hM : lmass y.2 i = mass (fun i => rot m q.1 (fx q.2 i)) (fp q.2)
        (rot m y.1 (fx y.2 i)) := by
      rw [lmass, ← mass_rot y.1, mass_eq_of_lawKey_eq hy2]
    show scaleW kk (cctr D y.1 (rot m y.1 (fx y.2 i))) (lmass y.2 i) (fp y.2 i) = _
    rw [hc, hM]
  refine lawKey_eq_of_lawFun_eq fun f => ?_
  have e1 : ∀ y : SOg m × Fib X N α, dKey X y = dKey X q →
      ∑ i, scaleP D y.1 kk y.2 i * f (rot m y.1 (fx y.2 i), scaleP D y.1 kk y.2 i) =
        ∑ i, (fun a : Eu m × ℝ => Ψ a.1 a.2 * f (a.1, Ψ a.1 a.2))
          (rot m y.1 (fx y.2 i), fp y.2 i) :=
    fun y hy => sum_congr rfl fun i _ => by simp only; rw [hΨ y hy i]
  change ∑ i, scaleP D q.1 kk q.2 i * f (rot m q.1 (fx q.2 i), scaleP D q.1 kk q.2 i) =
    ∑ i, scaleP D q'.1 kk q'.2 i * f (rot m q'.1 (fx q'.2 i), scaleP D q'.1 kk q'.2 i)
  rw [e1 q rfl, e1 q' h.symm]
  exact sum_eq_of_lawKey_eq' h2 (fun a => Ψ a.1 a.2 * f (a.1, Ψ a.1 a.2))
    fun x => by simp [Ψ, scaleW_zero]

/-- The proportional radial push on `I × D_N`. -/
def collarFun (p : I × DN X N α) : DN X N α :=
  Quotient.liftOn p.2 (fun q => dMk (q.1, scaleFib D p.1 q)) fun _ _ h =>
    dMk_eq_iff.mpr (dKey_scale D p.1 h)

theorem continuous_collarFun : Continuous (collarFun D : I × DN X N α → DN X N α) :=
  isQuotientMap_dMk.continuous_lift_prod_right (continuous_dMk.comp
    ((continuous_fst.comp continuous_snd).prodMk (continuous_scaleFib D)))

theorem collarFun_dMk (t : I) (q : SOg m × Fib X N α) :
    collarFun D (t, dMk q) = dMk (q.1, scaleFib D t q) := rfl

theorem scaleFib_of_one (t : I) (q : SOg m × Fib X N α) (h : kFac D t (dMk q) = 1) :
    scaleFib D t q = q.2 := by
  apply Subtype.ext; apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change scaleP D q.1 (kFac D t (dMk q)) q.2 i = fp q.2 i
  rw [h, scaleP, scaleW_one]

/-- **NDR data for `S_N ⊂ D_N`.** -/
def snNDR : TauCeti.NDRPair (SN D N) where
  control := (sStarControl D.inj D.intPt).comp (merge D)
  control_eq_zero_iff d := (sStarNDR D.inj D.intPt).control_eq_zero_iff (merge D d)
  deformation := ⟨collarFun D, continuous_collarFun D⟩
  deformation_zero d := by
    induction d using DN.ind with
    | h q =>
      change dMk (q.1, scaleFib D 0 q) = dMk q
      rw [scaleFib_of_one D 0 q (by rw [kFac_dMk, pushFactor_zero])]
  deformation_of_mem t d hd := by
    induction d using DN.ind with
    | h q =>
      change dMk (q.1, scaleFib D t q) = dMk q
      have h1 : dGauge D.inj (merge D (dMk q)) = 1 := hd
      rw [scaleFib_of_one D t q (by
        change pushFactor t (dGauge D.inj (merge D (dMk q))) = 1
        rw [h1, pushFactor_of_one])]
  deformation_one_mem {d} hd := by
    induction d using DN.ind with
    | h q =>
      have hd' : (sStarControl D.inj D.intPt (merge D (dMk q)) : ℝ) < 1 := hd
      have hg : 1 / 2 < pGauge D.inj (mergeDisk D q.2).1 := by
        change (Set.projIcc 0 1 zero_le_one (2 * (1 - dGauge D.inj (merge D (dMk q)))) : ℝ) < 1
          at hd'
        rw [Set.coe_projIcc] at hd'
        have h3 : min 1 (2 * (1 - dGauge D.inj (merge D (dMk q)))) < 1 :=
          lt_of_le_of_lt (le_max_right _ _) hd'
        rcases min_lt_iff.mp h3 with h' | h'
        · norm_num at h'
        · change 2 * (1 - pGauge D.inj (mergeDisk D q.2).1) < 1 at h'
          linarith
      change pGauge D.inj (mergeDisk D (scaleFib D 1 q)).1 = 1
      have hv : (mergeDisk D (scaleFib D 1 q)).1 = (pushV D 1 q.2).1 := by
        apply Subtype.ext
        change wt (scaleFib D 1 q) - ctr D.inj = _
        rw [wt_scaleFib]
        abel
      rw [hv]
      have key := μ_diskPush (isDiskGauge_pGauge D.inj D.intPt) 1 (mergeDisk D q.2)
      rw [pushFactor_one_mul hg] at key
      exact key

/-- **`S_N ⊂ D_N` is a cofibration.** -/
theorem hasHomotopyExtensionProperty_SN :
    TauCeti.HasHomotopyExtensionProperty (SN D N) :=
  (snNDR D).hasHomotopyExtensionProperty

end Deform

end SphericalRips.Attach
