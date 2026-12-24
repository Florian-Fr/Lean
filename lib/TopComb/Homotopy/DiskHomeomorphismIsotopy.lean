module

public import TopComb.Homotopy.DiskHomeomorphismCircle
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

/-!
# Homeomorphisms of the disk `D²`

Let `D² = {z ∈ ℂ | |z| ≤ 1}`. A homeomorphism `h` of `D²` maps `S¹` onto itself (invariance of
domain, `TopComb.norm_diskHomeomorph_eq_one_iff`); `TopComb.diskBoundary h` is its restriction to
`S¹`, of degree `1` or `-1`.

* `TopComb.disk_homotopicWith_id`: if the restriction to `S¹` has degree `1`, then `h` is isotopic
  to the identity. This is the statement "any homeomorphism of `D²` to itself which preserves
  orientation is known to be isotopic to the identity" of G. E. Bredon, *Introduction to Compact
  Transformation Groups* (Academic Press, 1972), Example V.7.5 (p. 266).
* `TopComb.diskBoundary_conj`: composition with complex conjugation changes the sign of the degree.

The isotopy has two parts. Let `g` be the restriction of `h` to `S¹` and let
`c(g)(z) = |z| g(z/|z|)` be the radial extension. The Alexander isotopy `z ↦ t h(z/t)`
for `|z| ≤ t`, `z ↦ c(g)(z)` for `|z| ≥ t` (`TopComb.alexanderFun`) goes from `h` (`t = 1`) to
`c(g)` (`t = 0`), and an isotopy of `g` to the identity (`TopComb.exists_circle_isotopy`)
extends radially.
-/

noncomputable section

open Set Topology unitInterval TauCeti Metric

namespace TopComb

/-! ### The restriction to the circle -/

/-- **A homeomorphism of `D²` maps interior points to interior points.** -/
theorem norm_diskHomeomorph_lt_one (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) : ‖(h z : ℂ)‖ < 1 := by
  let f : ball (0 : ℂ) 1 → ℂ := fun w => h ⟨w, ball_subset_closedBall w.2⟩
  have hf : Continuous f := continuous_subtype_val.comp
    (h.continuous.comp (continuous_subtype_val.subtype_mk _))
  classical
  let F : ℂ → ℂ := fun w => if hw : w ∈ ball (0 : ℂ) 1 then f ⟨w, hw⟩ else 0
  have hFf : ∀ w (hw : w ∈ ball (0 : ℂ) 1), F w = f ⟨w, hw⟩ := fun w hw => dite_eq_left hw
  have hFc : ContinuousOn F (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.congr fun w => (hFf w w.2).symm
  have hFi : InjOn F (ball 0 1) := fun w hw w' hw' hww => by
    rw [hFf w hw, hFf w' hw'] at hww
    exact congrArg Subtype.val (h.injective (Subtype.ext hww))
  have ho : IsOpen (F '' ball 0 1) :=
    IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball hFc hFi rfl
  have hsub : F '' ball 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hFf w hw]
    exact (h _).2
  have := interior_maximal hsub ho ⟨z, mem_ball_zero_iff.2 hz, hFf z (mem_ball_zero_iff.2 hz)⟩
  rw [interior_closedBall _ one_ne_zero] at this
  exact mem_ball_zero_iff.1 this

/-- **A homeomorphism of `D²` maps `S¹` onto itself.** -/
theorem norm_diskHomeomorph_eq_one_iff (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : ‖(h z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  have h2 := mem_closedBall_zero_iff.1 (h z).2
  constructor
  · intro hh
    refine h1.eq_of_not_lt fun hlt => ?_
    exact (norm_diskHomeomorph_lt_one h hlt).ne hh
  · intro hz
    refine h2.eq_of_not_lt fun hlt => ?_
    have := norm_diskHomeomorph_lt_one h.symm hlt
    rw [h.symm_apply_apply] at this
    exact this.ne hz

theorem continuous_circleInclusion : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtype_val

/-- The point of `S¹` given by a complex number of absolute value one. -/
def circleMk (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  ⟨z, by simpa [Submonoid.unitSphere] using hz⟩

theorem coe_circleMk (z : ℂ) (hz : ‖z‖ = 1) : (circleMk z hz : ℂ) = z := rfl

theorem continuous_circleMk {Z : Type*} [TopologicalSpace Z] {f : Z → ℂ} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ = 1) : Continuous fun x => circleMk (f x) (h x) :=
  hf.subtype_mk _

/-- The inclusion `S¹ ⊆ D²`. -/
def circleInDisk (w : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨w, mem_closedBall_zero_iff.2 w.norm_coe.le⟩

theorem coe_circleInDisk (w : Circle) : (circleInDisk w : ℂ) = w := rfl

theorem continuous_circleInDisk : Continuous circleInDisk :=
  continuous_circleInclusion.subtype_mk _

/-- The map of `S¹` induced by a homeomorphism of `D²`. -/
def diskBoundaryFun (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) (w : Circle) : Circle :=
  circleMk (h (circleInDisk w)) ((norm_diskHomeomorph_eq_one_iff h _).2 w.norm_coe)

theorem circleInDisk_diskBoundaryFun (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (w : Circle) : circleInDisk (diskBoundaryFun h w) = h (circleInDisk w) :=
  Subtype.ext rfl

theorem circleInDisk_injective : Function.Injective circleInDisk := fun _ _ h =>
  Circle.ext (congrArg (Subtype.val (p := fun z : ℂ => z ∈ closedBall (0 : ℂ) 1)) h)

/-- **The restriction of a homeomorphism of `D²` to `S¹`.** -/
def diskBoundary (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) : Circle ≃ₜ Circle where
  toFun := diskBoundaryFun h
  invFun := diskBoundaryFun h.symm
  left_inv w := circleInDisk_injective (by
    rw [circleInDisk_diskBoundaryFun, circleInDisk_diskBoundaryFun, h.symm_apply_apply])
  right_inv w := circleInDisk_injective (by
    rw [circleInDisk_diskBoundaryFun, circleInDisk_diskBoundaryFun, h.apply_symm_apply])
  continuous_toFun := continuous_circleMk (continuous_subtype_val.comp
    (h.continuous.comp continuous_circleInDisk)) _
  continuous_invFun := continuous_circleMk (continuous_subtype_val.comp
    (h.symm.continuous.comp continuous_circleInDisk)) _

theorem coe_diskBoundary (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) (w : Circle) :
    (diskBoundary h w : ℂ) = h (circleInDisk w) := rfl

theorem diskBoundary_trans (h h' : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) :
    diskBoundary (h.trans h') = (diskBoundary h).trans (diskBoundary h') :=
  Homeomorph.ext fun w => circleInDisk_injective (Subtype.ext (by
    rw [coe_circleInDisk, coe_diskBoundary, Homeomorph.trans_apply, Homeomorph.trans_apply,
      coe_circleInDisk, coe_diskBoundary]
    exact congrArg (fun z => (h' z : ℂ)) (Subtype.ext rfl)))

/-! ### Complex conjugation -/

/-- **Complex conjugation on `D²`**, the reflection in the real axis. -/
def diskConj : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun z := ⟨starRingEnd ℂ z, mem_closedBall_zero_iff.2
    ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  invFun z := ⟨starRingEnd ℂ z, mem_closedBall_zero_iff.2
    ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  left_inv _ := Subtype.ext (Complex.conj_conj _)
  right_inv _ := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

theorem coe_diskConj (z : closedBall (0 : ℂ) 1) : (diskConj z : ℂ) = starRingEnd ℂ z := rfl

/-- Conjugation has degree `-1` on `S¹`. -/
theorem circleDegree_diskConj :
    (diskBoundary diskConj : C(Circle, Circle)).circleDegree = -1 := by
  rw [← ContinuousMap.circleDegree_zpow (-1)]
  refine congrArg _ (ContinuousMap.ext fun w => Circle.ext ?_)
  change starRingEnd ℂ (w : ℂ) = ((w ^ (-1 : ℤ) : Circle) : ℂ)
  rw [zpow_neg_one, Circle.coe_inv_eq_conj]

/-- **Composition with conjugation changes the sign of the degree.** -/
theorem diskBoundary_conj (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) :
    (diskBoundary (h.trans diskConj) : C(Circle, Circle)).circleDegree =
      -(diskBoundary h : C(Circle, Circle)).circleDegree := by
  have : (diskBoundary (h.trans diskConj) : C(Circle, Circle)) =
      (diskBoundary diskConj : C(Circle, Circle)).comp (diskBoundary h : C(Circle, Circle)) := by
    rw [diskBoundary_trans]
    rfl
  rw [this, circleDegree_comp, circleDegree_diskConj, neg_one_mul]

/-! ### Radial extension -/

/-- The direction `z/|z|` of `z ∈ ℂ` (`1` for `z = 0`). -/
def circleDir (z : ℂ) : Circle :=
  if h : z = 0 then 1 else circleMk (z / ‖z‖) (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)])

theorem coe_circleDir {z : ℂ} (h : z ≠ 0) : (circleDir z : ℂ) = z / ‖z‖ := by
  rw [circleDir, dite_eq_right h, coe_circleMk]

theorem norm_mul_circleDir (z : ℂ) : (‖z‖ : ℂ) * circleDir z = z := by
  by_cases h : z = 0
  · rw [h, norm_zero, Complex.ofReal_zero, zero_mul]
  · rw [coe_circleDir h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]

theorem norm_real_mul_circle {r : ℝ} (hr : 0 ≤ r) (w : Circle) : ‖(r : ℂ) * w‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem circleDir_real_mul {r : ℝ} (hr : 0 < r) (w : Circle) : circleDir ((r : ℂ) * w) = w := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine Circle.ext ?_
  rw [coe_circleDir (mul_ne_zero h0 (Circle.coe_ne_zero w)), norm_real_mul_circle hr.le,
    mul_div_cancel_left₀ _ h0]

theorem continuousOn_circleDir : ContinuousOn circleDir {0}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hn : ∀ z : ({0}ᶜ : Set ℂ), (‖(z : ℂ)‖ : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)
  have hc : Continuous fun z : ({0}ᶜ : Set ℂ) => (z : ℂ) / ‖(z : ℂ)‖ :=
    continuous_subtype_val.div (Complex.continuous_ofReal.comp
      (continuous_norm.comp continuous_subtype_val)) hn
  refine (continuous_circleMk hc fun z => ?_).congr fun z => Circle.ext ?_
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)]
  · rw [coe_circleMk, domRestrict_apply, coe_circleDir z.2]

/-- **The radial extension** `z ↦ |z| g(z/|z|)` of a map `g` of the circle. -/
def radialFun (g : Circle → Circle) (z : ℂ) : ℂ := (‖z‖ : ℂ) * g (circleDir z)

theorem norm_radialFun (g : Circle → Circle) (z : ℂ) : ‖radialFun g z‖ = ‖z‖ :=
  norm_real_mul_circle (norm_nonneg z) _

theorem radialFun_radialFun {g g' : Circle → Circle} (h : ∀ w, g' (g w) = w) (z : ℂ) :
    radialFun g' (radialFun g z) = z := by
  by_cases hz : z = 0
  · rw [hz]
    exact norm_eq_zero.1 (by rw [norm_radialFun, norm_radialFun, norm_zero])
  · rw [radialFun, norm_radialFun, radialFun, circleDir_real_mul (norm_pos_iff.2 hz), h,
      norm_mul_circleDir]

theorem radialFun_id (z : ℂ) : radialFun id z = z := norm_mul_circleDir z

/-- Radial extension of a family of maps is continuous. -/
theorem continuous_radialFun {T : Type*} [TopologicalSpace T] {G : T → Circle → Circle}
    (hG : Continuous fun p : T × Circle => G p.1 p.2) :
    Continuous fun p : T × ℂ => radialFun (G p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h0 : p₀.2 = 0
  · have h1 : radialFun (G p₀.1) p₀.2 = 0 := norm_eq_zero.1 (by rw [norm_radialFun, h0, norm_zero])
    rw [ContinuousAt, h1]
    refine squeeze_zero_norm (a := fun p : T × ℂ => ‖p.2‖) (fun p => (norm_radialFun _ _).le) ?_
    have : Filter.Tendsto (fun p : T × ℂ => ‖p.2‖) (𝓝 p₀) (𝓝 ‖p₀.2‖) :=
      (continuous_norm.comp continuous_snd).tendsto p₀
    rwa [h0, norm_zero] at this
  · have hd : ContinuousAt (fun p : T × ℂ => circleDir p.2) p₀ :=
      ((continuousOn_circleDir.continuousAt (isOpen_compl_singleton.mem_nhds h0))).comp
        continuousAt_snd
    exact ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).continuousAt).mul
      (continuous_circleInclusion.continuousAt.comp
        (hG.continuousAt.comp (continuousAt_fst.prodMk hd)))

/-! ### The Alexander isotopy -/

variable (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)

/-- The homeomorphism `h` of `D²` as a function on `ℂ`, zero outside `D²`. -/
def diskExtend (z : ℂ) : ℂ :=
  open Classical in if hz : z ∈ closedBall (0 : ℂ) 1 then h ⟨z, hz⟩ else 0

theorem diskExtend_of_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtend h z = h ⟨z, hz⟩ := dite_eq_left hz

theorem norm_diskExtend_le (z : ℂ) : ‖diskExtend h z‖ ≤ 1 := by
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · rw [diskExtend_of_mem h hz]
    exact mem_closedBall_zero_iff.1 (h _).2
  · rw [diskExtend, dite_eq_right hz, norm_zero]
    exact zero_le_one

theorem continuousOn_diskExtend : ContinuousOn (diskExtend h) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp h.continuous).congr fun z => (diskExtend_of_mem h z.2).symm

theorem diskExtend_circle (w : Circle) : diskExtend h w = diskBoundary h w :=
  diskExtend_of_mem h (circleInDisk w).2

/-- **The Alexander isotopy** at the parameter `t`: `z ↦ t h(z/t)` for `|z| ≤ t` and the radial
extension of the restriction of `h` to `S¹` for `|z| ≥ t`. -/
def alexanderFun (t : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ t then (t : ℂ) * diskExtend h (z / t) else radialFun (diskBoundary h) z

theorem alexanderFun_of_le {t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ t) :
    alexanderFun h t z = (t : ℂ) * diskExtend h (z / t) := ite_eq_left hz

theorem alexanderFun_of_ge {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : t ≤ ‖z‖) :
    alexanderFun h t z = radialFun (diskBoundary h) z := by
  rcases hz.eq_or_lt with hz | hz
  · rw [alexanderFun_of_le h hz.ge]
    rcases ht.eq_or_lt with ht | ht
    · rw [← ht, Complex.ofReal_zero, zero_mul, eq_comm, ← norm_eq_zero, norm_radialFun, ← hz, ← ht]
    · rw [radialFun, ← hz, ← diskExtend_circle, coe_circleDir (fun h0 => by
        rw [h0, norm_zero] at hz
        exact ht.ne' hz), ← hz]
  · rw [alexanderFun, ite_eq_right hz.not_ge]

theorem norm_alexanderFun_le {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : ‖alexanderFun h t z‖ ≤ max t ‖z‖ := by
  rcases le_total ‖z‖ t with hz | hz
  · rw [alexanderFun_of_le h hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_right ht (norm_diskExtend_le h _)).trans (le_max_left _ _)
  · rw [alexanderFun_of_ge h ht hz, norm_radialFun]
    exact le_max_right _ _

theorem div_mem_closedBall {t : ℝ} {z : ℂ} (hz : ‖z‖ ≤ t) :
    z / t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg
    ((norm_nonneg z).trans hz)]
  exact div_le_one_of_le₀ hz ((norm_nonneg z).trans hz)

/-- The isotopies of `h` and `h⁻¹` are mutually inverse. -/
theorem alexanderFun_symm_alexanderFun {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    alexanderFun h.symm t (alexanderFun h t z) = z := by
  rcases le_total ‖z‖ t with hz | hz
  · rcases ht.eq_or_lt with ht0 | ht0
    · have hz0 : z = 0 := norm_eq_zero.1 (le_antisymm (hz.trans ht0.ge) (norm_nonneg z))
      rw [hz0, ← ht0]
      have h1 : ∀ h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, alexanderFun h 0 0 = 0 :=
        fun h => by rw [alexanderFun_of_le h norm_zero.le, Complex.ofReal_zero, zero_mul]
      rw [h1, h1]
    · have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      have h1 : ‖alexanderFun h t z‖ ≤ t := by
        have := norm_alexanderFun_le h ht z
        rwa [max_eq_left hz] at this
      rw [alexanderFun_of_le _ h1, alexanderFun_of_le _ hz, mul_div_cancel_left₀ _ ht',
        diskExtend_of_mem h (div_mem_closedBall hz), diskExtend_of_mem _ (Subtype.prop _),
        Subtype.coe_eta, h.symm_apply_apply, mul_div_cancel₀ _ ht']
  · rw [alexanderFun_of_ge h ht hz, alexanderFun_of_ge h.symm ht (by rwa [norm_radialFun]),
      radialFun_radialFun]
    exact (diskBoundary h).symm_apply_apply

/-- **The Alexander isotopy is continuous.** -/
theorem continuous_alexanderFun : Continuous fun p : I × ℂ => alexanderFun h p.1 p.2 := by
  have hcover : {p : I × ℂ | ‖p.2‖ ≤ (p.1 : ℝ)} ∪ {p | (p.1 : ℝ) ≤ ‖p.2‖} = univ :=
    eq_univ_of_forall fun p => le_total ‖p.2‖ (p.1 : ℝ)
  have cn : Continuous fun p : I × ℂ => ‖p.2‖ := continuous_norm.comp continuous_snd
  have ct : Continuous fun p : I × ℂ => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le cn ct) (isClosed_le ct cn)
  · refine ContinuousOn.congr
      (f := fun p : I × ℂ => ((p.1 : ℝ) : ℂ) * diskExtend h (p.2 / (p.1 : ℝ)))
      (fun p₀ hp₀ => ?_) fun p hp => alexanderFun_of_le h hp
    have ctc : Continuous fun p : I × ℂ => ((p.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp ct
    by_cases h0 : (p₀.1 : ℝ) = 0
    · have h1 : ((p₀.1 : ℝ) : ℂ) * diskExtend h (p₀.2 / (p₀.1 : ℝ)) = 0 := by
        rw [h0, Complex.ofReal_zero, zero_mul]
      rw [ContinuousWithinAt, h1]
      refine squeeze_zero_norm (a := fun p : I × ℂ => (p.1 : ℝ)) (fun p => ?_) ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
        exact mul_le_of_le_one_right p.1.2.1 (norm_diskExtend_le h _)
      · have := (ct.tendsto p₀).mono_left (nhdsWithin_le_nhds (s := {p | ‖p.2‖ ≤ (p.1 : ℝ)}))
        rwa [h0] at this
    · have hdiv : ContinuousAt (fun p : I × ℂ => p.2 / ((p.1 : ℝ) : ℂ)) p₀ :=
        continuousAt_snd.div ctc.continuousAt (Complex.ofReal_ne_zero.2 h0)
      exact ctc.continuousWithinAt.mul (ContinuousWithinAt.comp
        (f := fun p : I × ℂ => p.2 / ((p.1 : ℝ) : ℂ))
        (continuousOn_diskExtend h _ (div_mem_closedBall hp₀)) hdiv.continuousWithinAt
          fun p hp => div_mem_closedBall hp)
  · exact (continuous_radialFun (T := I) (G := fun _ => diskBoundary h)
      ((diskBoundary h).continuous.comp continuous_snd)).continuousOn.congr
        fun p hp => alexanderFun_of_ge h p.1.2.1 hp

/-! ### Isotopies of homeomorphisms of `D²` -/

/-- A map `D² → D²` that is a homeomorphism. -/
def IsDiskHomeomorph (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : Prop :=
  ∃ e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, ⇑e = ⇑f

theorem isDiskHomeomorph_of_bijective {f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hf : Function.Bijective f) : IsDiskHomeomorph f :=
  ⟨(Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap,
    rfl⟩

/-- `h` is isotopic to the radial extension of its restriction to `S¹`. -/
theorem disk_homotopicWith_radial :
    ∃ r : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      (∀ z, (r z : ℂ) = radialFun (diskBoundary h) z) ∧
      ContinuousMap.HomotopicWith (h : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) r
        IsDiskHomeomorph := by
  have hmem : ∀ (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) (t : I)
      (z : closedBall (0 : ℂ) 1), alexanderFun h t z ∈ closedBall (0 : ℂ) 1 := fun h t z =>
    mem_closedBall_zero_iff.2 ((norm_alexanderFun_le h t.2.1 _).trans
      (max_le t.2.2 (mem_closedBall_zero_iff.1 z.2)))
  let r : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨radialFun (diskBoundary h) z, mem_closedBall_zero_iff.2
      ((norm_radialFun _ _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩,
      ((continuous_radialFun (T := I) (G := fun _ => diskBoundary h)
        ((diskBoundary h).continuous.comp continuous_snd)).comp
          ((continuous_const (y := (0 : I))).prodMk continuous_subtype_val)).subtype_mk _⟩
  refine ⟨r, fun z => rfl, ⟨
    { toFun := fun p => ⟨alexanderFun h (σ p.1) p.2, hmem h _ _⟩
      continuous_toFun := ((continuous_alexanderFun h).comp
        ((continuous_symm.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => Subtype.ext ?_
      prop' := fun t => isDiskHomeomorph_of_bijective ?_ }⟩⟩
  · change alexanderFun h (σ 0 : I) z = h z
    rw [symm_zero, Icc.coe_one, alexanderFun_of_le h (mem_closedBall_zero_iff.1 z.2),
      Complex.ofReal_one, one_mul, div_one, diskExtend_of_mem h z.2]
  · change alexanderFun h (σ 1 : I) z = radialFun (diskBoundary h) z
    rw [symm_one, Icc.coe_zero, alexanderFun_of_ge h le_rfl (norm_nonneg _)]
  · refine Function.bijective_iff_has_inverse.2
      ⟨fun z => ⟨alexanderFun h.symm (σ t) z, hmem h.symm _ _⟩, fun z => Subtype.ext ?_,
        fun z => Subtype.ext ?_⟩
    · exact alexanderFun_symm_alexanderFun h (σ t).2.1 z
    · have := alexanderFun_symm_alexanderFun h.symm (σ t).2.1 z
      rwa [h.symm_symm] at this

/-- **Homeomorphisms of `D²` that preserve orientation are isotopic to the identity**: this is the
case when the restriction to `S¹` has degree `1` (Bredon, *Introduction to Compact Transformation
Groups*, Example V.7.5 (p. 266)). -/
theorem disk_homotopicWith_id
    (hdeg : (diskBoundary h : C(Circle, Circle)).circleDegree = 1) :
    ContinuousMap.HomotopicWith (h : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
      (ContinuousMap.id _) IsDiskHomeomorph := by
  obtain ⟨r, hr, hhr⟩ := disk_homotopicWith_radial h
  refine hhr.trans ?_
  obtain ⟨F, hFb, hF0, hF1⟩ := exists_circle_isotopy (diskBoundary h) hdeg
  refine ⟨
    { toFun := fun p => ⟨radialFun (fun w => F (p.1, w)) p.2, mem_closedBall_zero_iff.2
        ((norm_radialFun _ _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩
      continuous_toFun := ((continuous_radialFun (T := I) (G := fun t w => F (t, w))
        F.continuous).comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => Subtype.ext ?_
      prop' := fun t => isDiskHomeomorph_of_bijective ?_ }⟩
  · rw [hr]
    exact congrArg (radialFun · (z : ℂ)) (funext hF0)
  · exact (congrArg (radialFun · (z : ℂ)) (funext hF1)).trans (radialFun_id z)
  · obtain ⟨g, hg1, hg2⟩ := Function.bijective_iff_has_inverse.1 (hFb t)
    exact Function.bijective_iff_has_inverse.2
      ⟨fun z => ⟨radialFun g z, mem_closedBall_zero_iff.2
        ((norm_radialFun _ _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩,
        fun z => Subtype.ext (radialFun_radialFun (g := fun w => F (t, w)) (g' := g) hg1 z),
        fun z => Subtype.ext (radialFun_radialFun (g := g) (g' := fun w => F (t, w)) hg2 z)⟩

/-- **A homeomorphism of `D²` is isotopic to the identity, or its composite with complex
conjugation is.** -/
theorem disk_homotopicWith_id_or :
    ContinuousMap.HomotopicWith (h : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
        (ContinuousMap.id _) IsDiskHomeomorph ∨
      ContinuousMap.HomotopicWith
        (h.trans diskConj : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
        (ContinuousMap.id _) IsDiskHomeomorph := by
  rcases circleDegree_homeomorph (diskBoundary h) with hd | hd
  · exact .inl (disk_homotopicWith_id h hd)
  · exact .inr (disk_homotopicWith_id _ (by rw [diskBoundary_conj, hd, neg_neg]))

end TopComb
