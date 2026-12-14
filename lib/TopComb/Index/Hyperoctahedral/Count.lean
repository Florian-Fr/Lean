module

public import TopComb.Index.Hyperoctahedral.Reference
public import TopComb.Index.Hyperoctahedral.Collar
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# Counting zeros on the cell `θ_{k,ℓ}`

In the chart `chartL ℓ` of the slice, the cell `θ_{k,ℓ}` of the join is the open set
`cellDomK ℓ = (0, 3)^{k+1} × {w ∈ K | jnK w < 9}` (`BK ℓ`). The joined map
`joinMapY φ z = (λ − 1/(k+1), projU ((∏ λᵢ) · φ(ẑ)))` with values in `ℝ^{k+1} × U_{k+1}^{⊕j}` is
read in the chart through a linear identification `ι` of the target with the chart domain.

The zeros of the joined map on the cell correspond bijectively to the zeros of `φ` in
`θ_{k,ℓ}` (`z ↦ ẑ`, inverse `x ↦ x / √(k + 1)`); near each of them the joined map is injective
when `φ` is injective on the slice near `ẑ`, so it is a local homeomorphism there by invariance
of domain. Hence the joined map of a reference map (`IsReferenceK`) has odd degree on the cell
(`odd_brouwerDegree_joinMapY`; the evaluation on the cell in the proof of arXiv:1509.02959,
Theorem 1.4).
-/

noncomputable section

open Set Topology Module TauCeti TopComb.MassPartition

namespace TopComb.Hyperoctahedral

variable {d j k : ℕ}

/-- The ball `{w ∈ K | jnK w < 9}` of the chart. -/
def BK (ℓ : Fin d) : Set ↥(KSub (k := k) ℓ) := {w | jnK (w : Amb d (k + 1)) < 9}

/-- The cell in the chart: `(0, 3)^{k+1} × BK ℓ`. -/
def cellDomK (ℓ : Fin d) : Set (EK d k ℓ) := cellBox (k + 1) 3 ×ˢ BK ℓ

/-- The joined map with values in `ℝ^k × U_k^{⊕j}`. -/
def joinMapY (φ : (Fin k → Examples.Sphere d) → WkTarget j k) (z : Amb d k) : YK j k :=
  ((joinMapK φ z).1, projU (joinMapK φ z).2)

theorem joinHomY_zero (φ F : (Fin k → Examples.Sphere d) → WkTarget j k) (z : Amb d k) :
    joinHomY φ F (0, z) = joinMapY φ z := by
  simp only [joinHomY, joinMapY, joinHom_zero]

theorem joinMapK_snd_mem {φ : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : IsWkMapOn univ φ) (z : Amb d k) : (joinMapK φ z).2 ∈ ukSub j k := fun l => by
  simp [joinMapK, ← Finset.mul_sum, hφ.sum_eq_zero _ (mem_univ _)]

theorem joinMapY_eq_zero_iff {φ : (Fin k → Examples.Sphere d) → WkTarget j k}
    (hφ : IsWkMapOn univ φ) (z : Amb d k) : joinMapY φ z = 0 ↔ joinMapK φ z = 0 := by
  constructor
  · intro h
    refine Prod.ext (by have := congrArg Prod.fst h; exact this) ?_
    rw [← projU_of_mem (joinMapK_snd_mem hφ z)]
    exact congrArg (fun v : YK j k => (v.2 : WkTarget j k)) h
  · intro h
    simp [joinMapY, h]

theorem continuous_jnK_K (ℓ : Fin d) :
    Continuous fun w : ↥(KSub (k := k) ℓ) => jnK (w : Amb d (k + 1)) :=
  continuous_jnK.comp continuous_subtype_val

theorem isOpen_BK (ℓ : Fin d) : IsOpen (BK (k := k) ℓ) :=
  isOpen_lt (continuous_jnK_K ℓ) continuous_const

theorem closure_BK_subset (ℓ : Fin d) :
    closure (BK (k := k) ℓ) ⊆ {w | jnK (w : Amb d (k + 1)) ≤ 9} :=
  closure_minimal (fun w (hw : jnK (w : Amb d (k + 1)) < 9) =>
    (le_of_lt hw : jnK (w : Amb d (k + 1)) ≤ 9)) (isClosed_le (continuous_jnK_K ℓ) continuous_const)

theorem frontier_BK_subset (ℓ : Fin d) :
    frontier (BK (k := k) ℓ) ⊆ {w | jnK (w : Amb d (k + 1)) = 9} := by
  rw [(isOpen_BK ℓ).frontier_eq]
  rintro w ⟨h1, h2⟩
  exact le_antisymm (closure_BK_subset ℓ h1) (not_lt.1 h2)

theorem norm_le_of_jnK_le {z : Amb d k} (h : jnK z ≤ 9) : ‖z‖ ≤ 3 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun c => ?_
  have := (sq_norm_le_jnK z c).trans h
  nlinarith [norm_nonneg (z c)]

theorem isBounded_BK (ℓ : Fin d) : Bornology.IsBounded (BK (k := k) ℓ) :=
  (Metric.isBounded_iff_subset_closedBall 0).2 ⟨3, fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_jnK_le (z := (w : Amb d (k + 1))) (le_of_lt hw)⟩

theorem isOpen_cellDomK (ℓ : Fin d) : IsOpen (cellDomK (k := k) ℓ) :=
  (isOpen_cellBox 3).prod (isOpen_BK ℓ)

theorem isBounded_cellDomK (ℓ : Fin d) : Bornology.IsBounded (cellDomK (k := k) ℓ) :=
  (isBounded_cellBox 3).prod (isBounded_BK ℓ)

theorem continuous_chartL (ℓ : Fin d) : Continuous (chartL (k := k) ℓ) :=
  LinearMap.continuous_of_finiteDimensional _

/-! ### Zeros of the joined map -/

theorem norm_eq_of_joinMapK_eq_zero {φ : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)}
    {z : Amb d (k + 1)} (h : joinMapK φ z = 0) :
    (∀ c, ‖z c‖ = ‖z 0‖) ∧ 0 < ‖z 0‖ ∧ φ (ptOfK z) = 0 := by
  obtain ⟨h1, h2⟩ := (joinMapK_eq_zero_iff (Nat.succ_ne_zero k)).1 h
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
  refine ⟨fun c => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h1]), ?_, h2⟩
  have := h1 0
  exact lt_of_le_of_ne (norm_nonneg _) fun e => by rw [← e] at this; linarith

theorem ptOfK_apply_of_norm {z : Amb d k} {ρ : ℝ} (hz : ∀ c, ‖z c‖ = ρ) (hρ : 0 < ρ)
    (c : Fin k) (i : Fin (d + 1)) :
    (ptOfK z c : EuclideanSpace ℝ (Fin (d + 1))) i = ρ⁻¹ * z c i := by
  have hc : z c ≠ 0 := fun e => by rw [← hz c, e, norm_zero] at hρ; exact lt_irrefl _ hρ
  simp only [ptOfK, Dihedral.normalize_coe hc, hz c, PiLp.smul_apply, smul_eq_mul]

theorem eq_of_ptOfK_eq {z z' : Amb d k} (hz : ∀ c, z c ≠ 0) (hz' : ∀ c, z' c ≠ 0)
    (hn : ∀ c, ‖z c‖ = ‖z' c‖) (h : ptOfK z = ptOfK z') : z = z' := by
  funext c
  rw [Dihedral.eq_norm_smul_normalize (hz c), Dihedral.eq_norm_smul_normalize (hz' c), hn c]
  exact congrArg (fun x : Fin k → Examples.Sphere d =>
    ‖z' c‖ • (x c : EuclideanSpace ℝ (Fin (d + 1)))) h

/-- The radial projection of a point of the chart with all `|z_c| = ρ`: it lies in the slice, and
its defining coordinates are the gap coordinates divided by `ρ`. -/
theorem ptOfK_chartL {ℓ : Fin d} {u : EK d k ℓ} {ρ : ℝ} (hz : ∀ c, ‖chartL ℓ u c‖ = ρ)
    (hρ : 0 < ρ) :
    ptOfK (chartL ℓ u) ∈ sliceK ℓ ∧
      (ptOfK (chartL ℓ u) 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc = ρ⁻¹ * u.1 0 ∧
      ∀ r : Fin k, (ptOfK (chartL ℓ u) r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0 -
        (ptOfK (chartL ℓ u) r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 = ρ⁻¹ * u.1 r.succ := by
  have hg := gapK_chartL ℓ u
  refine ⟨fun i hi => ?_, ?_, fun r => ?_⟩
  · rw [ptOfK_apply_of_norm hz hρ, chartL_mem_ambSlice ℓ u i hi, mul_zero]
  · rw [ptOfK_apply_of_norm hz hρ, ← hg, gapK_zero]
  · rw [ptOfK_apply_of_norm hz hρ, ptOfK_apply_of_norm hz hρ, ← hg, gapK_succ]; ring

theorem mem_thetaK_of_zero {ℓ : Fin d} {φ : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)}
    {u : EK d k ℓ} (hu : u ∈ cellDomK ℓ) (h0 : joinMapK φ (chartL ℓ u) = 0) :
    ptOfK (chartL ℓ u) ∈ thetaK ℓ ∧ φ (ptOfK (chartL ℓ u)) = 0 := by
  obtain ⟨hn, hρ, hφ⟩ := norm_eq_of_joinMapK_eq_zero h0
  obtain ⟨h1, h2, h3⟩ := ptOfK_chartL hn hρ
  have hg : ∀ q, 0 < u.1 q := fun q => (hu.1 q (mem_univ q)).1
  refine ⟨⟨h1, by rw [h2]; exact mul_pos (inv_pos.2 hρ) (hg 0), fun r => ?_⟩, hφ⟩
  have := h3 r
  have : 0 < ‖chartL ℓ u 0‖⁻¹ * u.1 r.succ := mul_pos (inv_pos.2 hρ) (hg _)
  linarith

theorem abs_coord_le_one (x : Examples.Sphere d) (i : Fin (d + 1)) :
    (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ 2 ≤ 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq] at h
  exact (Finset.single_le_sum (f := fun i => (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h.le

theorem exists_cellDomK_of_mem {ℓ : Fin d}
    {φ : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)}
    {x : Fin (k + 1) → Examples.Sphere d}
    (hx : x ∈ thetaK ℓ) (h0 : φ x = 0) :
    ∃ u ∈ cellDomK ℓ, joinMapK φ (chartL ℓ u) = 0 ∧ ptOfK (chartL ℓ u) = x := by
  set z := joinPt (k + 1) x
  set s : ℝ := (√((k + 1 : ℕ) : ℝ))⁻¹
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
  have hzc : ∀ c i, z c i = s * (x c : EuclideanSpace ℝ (Fin (d + 1))) i := fun c i => rfl
  have hzs : z ∈ ambSlice ℓ := fun i hi => by rw [hzc, hx.1 i hi, mul_zero]
  set u : EK d k ℓ := (gapK ℓ z, ⟨z - cellSec ℓ (gapK ℓ z), sub_cellSec_mem hzs⟩)
  have hu : chartL ℓ u = z := chartL_gap hzs
  have hJ : jnK z = 1 := joinPt_mem_joinSphere (Nat.succ_ne_zero k) x
  refine ⟨u, ⟨fun q _ => ?_, ?_⟩, ?_, by rw [hu]; exact ptOfK_joinPt (Nat.succ_ne_zero k) x⟩
  · induction q using Fin.cases with
    | zero =>
      show gapK ℓ z 0 ∈ Ioo 0 3
      rw [gapK_zero, hzc]
      have h1 := abs_coord_le_one (x 0) ℓ.castSucc
      have h2 : (x 0 : EuclideanSpace ℝ (Fin (d + 1))) ℓ.castSucc ≤ 1 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hs.le
      exact ⟨mul_pos hs hx.2.1, by linarith⟩
    | succ r =>
      show gapK ℓ z r.succ ∈ Ioo 0 3
      rw [gapK_succ, hzc, hzc]
      have h1 := abs_coord_le_one (x r.succ) 0
      have h2 := abs_coord_le_one (x r.castSucc) 0
      have h3 := hx.2.2 r
      have h4 : (x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0 -
          (x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 ≤ 2 := by
        have : (x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0 ≤ 1 := by nlinarith
        have : -1 ≤ (x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0 := by nlinarith
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hs.le
      have h6 := mul_pos hs (sub_pos.2 h3)
      constructor
      · linarith [mul_sub s ((x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0)
          ((x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0)]
      · linarith [mul_sub s ((x r.succ : EuclideanSpace ℝ (Fin (d + 1))) 0)
          ((x r.castSucc : EuclideanSpace ℝ (Fin (d + 1))) 0)]
  · show jnK (u.2 : Amb d (k + 1)) < 9
    have := jnK_chartL ℓ u
    rw [hu, hJ] at this
    linarith [jnK_nonneg (cellSec ℓ u.1)]
  · rw [hu]
    exact (joinMapK_eq_zero_iff (Nat.succ_ne_zero k)).2
      ⟨sq_norm_joinPt x, by rw [ptOfK_joinPt (Nat.succ_ne_zero k), h0]⟩

theorem chartL_ne_zero_of_norm {ℓ : Fin d} {u : EK d k ℓ} {ρ : ℝ}
    (hz : ∀ c, ‖chartL ℓ u c‖ = ρ) (hρ : 0 < ρ) (c : Fin (k + 1)) : chartL ℓ u c ≠ 0 :=
  fun e => by rw [← hz c, e, norm_zero] at hρ; exact lt_irrefl _ hρ

/-- **Odd degree on `θ_{k,ℓ}` from an odd count.** The joined map of a reference map, read in the
chart through any linear identification `ι` of `ℝ^{k+1} × U_{k+1}^{⊕j}` with the chart domain,
has odd degree on the cell. -/
theorem odd_brouwerDegree_joinMapY {ℓ : Fin d}
    {φ : (Fin (k + 1) → Examples.Sphere d) → WkTarget j (k + 1)} (href : IsReferenceK ℓ φ)
    (ι : YK j (k + 1) ≃L[ℝ] EK d k ℓ) :
    Odd (brouwerDegree (fun u => ι (joinMapY φ (chartL ℓ u))) (cellDomK ℓ) 0) := by
  have hφc : Continuous φ := continuousOn_univ.mp href.isWkMap.continuousOn
  set f : EK d k ℓ → EK d k ℓ := fun u => ι (joinMapY φ (chartL ℓ u))
  have hfc : Continuous f := ι.continuous.comp ((continuous_joinMapK hφc).fst.prodMk
    ((LinearMap.continuous_of_finiteDimensional projU).comp (continuous_joinMapK hφc).snd) |>.comp
    (continuous_chartL ℓ))
  have hf0 : ∀ u, f u = 0 ↔ joinMapK φ (chartL ℓ u) = 0 := fun u => by
    simp only [f, ι.map_eq_zero_iff, joinMapY_eq_zero_iff href.isWkMap]
  set Zu := {u | u ∈ cellDomK ℓ ∧ f u = 0}
  set P : EK d k ℓ → Fin (k + 1) → Examples.Sphere d := fun u => ptOfK (chartL ℓ u)
  have himg : P '' Zu = {x | x ∈ thetaK ℓ ∧ φ x = 0} := by
    ext x
    constructor
    · rintro ⟨u, ⟨hu, hfu⟩, rfl⟩
      exact mem_thetaK_of_zero hu ((hf0 u).1 hfu)
    · rintro ⟨hx, h0⟩
      obtain ⟨u, hu, h0', rfl⟩ := exists_cellDomK_of_mem hx h0
      exact ⟨u, ⟨hu, (hf0 u).2 h0'⟩, rfl⟩
  -- two points of the cell with the same `|z_c|` and radial projection agree
  have key : ∀ v v' : EK d k ℓ, (∀ c, chartL ℓ v c ≠ 0) → (∀ c, chartL ℓ v' c ≠ 0) →
      (∀ c, ‖chartL ℓ v c‖ = ‖chartL ℓ v' c‖) → P v = P v' → v = v' :=
    fun v v' h h' hn hp => chartL_injective ℓ (eq_of_ptOfK_eq h h' hn hp)
  have hinjZ : InjOn P Zu := by
    intro u hu u' hu' h
    obtain ⟨hn, hρ, -⟩ := norm_eq_of_joinMapK_eq_zero ((hf0 u).1 hu.2)
    obtain ⟨hn', hρ', -⟩ := norm_eq_of_joinMapK_eq_zero ((hf0 u').1 hu'.2)
    have e : ‖chartL ℓ u 0‖ = ‖chartL ℓ u' 0‖ := by
      obtain ⟨h1, -⟩ := (joinMapK_eq_zero_iff (Nat.succ_ne_zero k)).1 ((hf0 u).1 hu.2)
      obtain ⟨h1', -⟩ := (joinMapK_eq_zero_iff (Nat.succ_ne_zero k)).1 ((hf0 u').1 hu'.2)
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h1'])
    exact key u u' (chartL_ne_zero_of_norm hn hρ) (chartL_ne_zero_of_norm hn' hρ')
      (fun c => by rw [hn, hn', e]) h
  have hfinZ : Zu.Finite := Set.Finite.of_finite_image (himg ▸ href.finite) hinjZ
  have hcard : Zu.ncard = {x | x ∈ thetaK ℓ ∧ φ x = 0}.ncard := by
    rw [← himg, hinjZ.ncard_image]
  -- local homeomorphism at the zeros
  set O : Set (EK d k ℓ) := {u | ∀ c, chartL ℓ u c ≠ 0}
  have hO : IsOpen O := by
    have : O = ⋂ c, (fun u => chartL ℓ u c) ⁻¹' {0}ᶜ := by ext u; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun c =>
      isOpen_compl_singleton.preimage ((continuous_apply c).comp (continuous_chartL ℓ))
  have hPc : ContinuousOn P O := fun u hu =>
    ((continuousAt_ptOfK hu).comp (continuous_chartL ℓ).continuousAt).continuousWithinAt
  have hlocZ : IsLocalHomeomorphOn f Zu := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro u hu
    have h0 := (hf0 u).1 hu.2
    obtain ⟨hn, hρ, -⟩ := norm_eq_of_joinMapK_eq_zero h0
    obtain ⟨hx, hx0⟩ := mem_thetaK_of_zero hu.1 h0
    obtain ⟨U, hU, hinjU⟩ := href.locInj _ hx hx0
    set V := (cellDomK ℓ ∩ O) ∩ P ⁻¹' interior U
    have hV : IsOpen V := (hPc.mono inter_subset_right).isOpen_inter_preimage
      ((isOpen_cellDomK ℓ).inter hO) isOpen_interior
    have hinjV : InjOn f V := by
      intro v hv v' hv' h
      have hY : joinMapY φ (chartL ℓ v) = joinMapY φ (chartL ℓ v') := ι.injective h
      have h1 : ∀ c, ‖chartL ℓ v c‖ = ‖chartL ℓ v' c‖ := fun c => by
        have := congrFun (congrArg Prod.fst hY) c
        simp only [joinMapY, joinMapK, sub_left_inj] at this
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
      have h2 : (joinMapK φ (chartL ℓ v)).2 = (joinMapK φ (chartL ℓ v')).2 := by
        rw [← projU_of_mem (joinMapK_snd_mem href.isWkMap _),
          ← projU_of_mem (joinMapK_snd_mem href.isWkMap (chartL ℓ v'))]
        exact congrArg (fun y : YK j (k + 1) => (y.2 : WkTarget j (k + 1))) hY
      simp only [joinMapK, h1] at h2
      have hne : (∏ c, ‖chartL ℓ v' c‖ ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hv'.1.2 c))
      have hφeq := smul_right_injective _ hne h2
      have hsl : ∀ w ∈ V, P w ∈ interior U ∩ sliceK ℓ := fun w hw => by
        refine ⟨hw.2, fun i hi => ?_⟩
        have hw0 : chartL ℓ w 0 ≠ 0 := hw.1.2 0
        rw [show P w 0 = Dihedral.normalize (chartL ℓ w 0) from rfl,
          Dihedral.normalize_coe hw0, PiLp.smul_apply, chartL_mem_ambSlice ℓ w i hi,
          smul_zero]
      have hp := hinjU ⟨interior_subset (hsl v hv).1, (hsl v hv).2⟩
        ⟨interior_subset (hsl v' hv').1, (hsl v' hv').2⟩ hφeq
      exact key v v' hv.1.2 hv'.1.2 h1 hp
    refine ⟨V, hV.mem_nhds ⟨⟨hu.1, chartL_ne_zero_of_norm hn hρ⟩, ?_⟩, ?_⟩
    · exact mem_interior_iff_mem_nhds.2 hU
    · exact hV.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn hfc.continuousOn hinjV
        (rfl : finrank ℝ (EK d k ℓ) = finrank ℝ (EK d k ℓ))
  rw [odd_brouwerDegree_iff (isOpen_cellDomK ℓ) hfc.continuousOn hfinZ hlocZ, hcard]
  exact href.odd_ncard

end TopComb.Hyperoctahedral
