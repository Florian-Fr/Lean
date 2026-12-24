module

public import TopComb.TransformationGroups.UnitaryOverDiskClutching

/-!
# Directions, winding numbers and star-shaped regions of the plane

* `TopComb.direction`: the direction `z/|z|` of a nonzero complex number, as a point of the circle;
* `TopComb.circleDegree_eq_of_homotopy`: the winding number about the origin is invariant under
  homotopies of closed curves in `ℂ - 0`;
* `TopComb.exists_radial_parametrization`: a compact region `{N ≤ c}` of the plane which contains
  with a point `z` all points `s z`, `0 ≤ s < 1`, in its open part `{N < c}`, is the image of the
  unit disk under an injective map which is a dilatation on every ray;
* `TopComb.exists_injOn_of_strictDeriv`: a function `(z - a) g(z)` with `g(a) ≠ 0` is injective near
  `a`.
-/

@[expose] public section

noncomputable section

open Set Function Topology Metric ComplexConjugate unitInterval

namespace TopComb

/-! ### Directions -/

/-- **The direction `z/|z|`** of a complex number `z ≠ 0`. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

theorem norm_mul_direction (z : ℂ) : (‖z‖ : ℂ) * direction z = z := by
  rw [direction, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem direction_ofReal_mul {c : ℝ} (hc : 0 < c) (z : ℂ) : direction (c * z) = direction z := by
  rw [direction, Complex.arg_real_mul z hc, direction]

theorem direction_coe (z : Circle) : direction z = z := by
  refine Circle.ext ?_
  have h := norm_mul_direction z
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h

theorem direction_eq {c : ℝ} (hc : 0 < c) (z : Circle) : direction (c * z) = z := by
  rw [direction_ofReal_mul hc, direction_coe]

theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  refine (IsInducing.subtypeVal (t := (Submonoid.unitSphere ℂ : Set ℂ))).continuousOn_iff.2 ?_
  refine ContinuousOn.congr (f := fun z : ℂ => z / (‖z‖ : ℂ)) ?_ fun z hz => ?_
  · exact continuousOn_id.div (by fun_prop) fun z hz =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  · rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm]
    exact norm_mul_direction z

/-- **Homotopy invariance of the winding number.** -/
theorem circleDegree_eq_of_homotopy (G : C(I × Circle, ℂ)) (hG : ∀ p, G p ≠ 0)
    {ω ω' : C(Circle, Circle)} (h₀ : ∀ z, ∃ c : ℝ, 0 < c ∧ G (0, z) = c * ω z)
    (h₁ : ∀ z, ∃ c : ℝ, 0 < c ∧ G (1, z) = c * ω' z) : ω.circleDegree = ω'.circleDegree :=
  ContinuousMap.Homotopic.circleDegree_eq ⟨
    { toFun := fun p => direction (G p)
      continuous_toFun := continuousOn_direction.comp_continuous G.continuous hG
      map_zero_left := fun z => by
        obtain ⟨c, hc, h⟩ := h₀ z
        rw [h, direction_eq hc]
      map_one_left := fun z => by
        obtain ⟨c, hc, h⟩ := h₁ z
        rw [h, direction_eq hc] }⟩

/-! ### Star-shaped regions -/

/-- **Radial parametrization of a star-shaped region.** Let `{N ≤ c}` be a bounded region of the
plane with `N(0) < c`, and suppose that `N(s z) < c` whenever `N(z) ≤ c` and `0 ≤ s < 1`. Then
there is an injective map `ψ : D² → ℂ` with image `{N ≤ c}`, carrying the circle to `{N = c}` and
every ray to itself. -/
theorem exists_radial_parametrization (N : C(ℂ, ℝ)) (c : ℝ) {B : ℝ} (hB : ∀ z, N z ≤ c → ‖z‖ ≤ B)
    (h₀ : N 0 < c) (hs : ∀ z, N z ≤ c → ∀ s : ℝ, 0 ≤ s → s < 1 → N (s * z) < c) :
    ∃ ψ : C(closedBall (0 : ℂ) 1, ℂ), Injective ψ ∧ range ψ = {z | N z ≤ c} ∧
      (∀ y, N (ψ y) = c ↔ ‖(y : ℂ)‖ = 1) ∧
      ∀ z : Circle, ∃ r : ℝ, 0 < r ∧ ψ ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩ = r * z := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 h₀.le)
  -- the radius of the region in the direction `u`
  have hR (u : Circle) : ∃ r : Icc (0 : ℝ) B, N (r * u) = c := by
    have h₁ : ContinuousOn (fun r : ℝ => N (r * u)) (Icc 0 (B + 1)) := by fun_prop
    have h₂ : c ≤ N ((B + 1 : ℝ) * u) := by
      by_contra! h
      have := hB _ h.le
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at this
      linarith
    obtain ⟨r, hr, h⟩ := intermediate_value_Icc (by linarith) h₁
      (show c ∈ Icc _ _ from ⟨by simpa using h₀.le, h₂⟩)
    refine ⟨⟨r, hr.1, ?_⟩, h⟩
    have := hB _ (le_of_eq h)
    rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1] at this
  choose R hR using hR
  have hRp (u) : 0 < (R u : ℝ) := by
    refine lt_of_le_of_ne (R u).2.1 fun h => ?_
    have := hR u
    rw [← h, Complex.ofReal_zero, zero_mul] at this
    exact h₀.ne this
  have hlt (u : Circle) {s : ℝ} (h₁ : 0 ≤ s) (h₂ : s < R u) : N (s * u) < c := by
    have := hs _ (hR u).le (s / R u) (div_nonneg h₁ (hRp u).le) ((div_lt_one (hRp u)).2 h₂)
    rwa [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hRp u).ne'] at this
  have hgt (u : Circle) {s : ℝ} (h₂ : R u < s) : c < N (s * u) := by
    by_contra! h
    have h₁ : 0 < s := (hRp u).trans h₂
    have := hs _ h (R u / s) (div_nonneg (hRp u).le h₁.le) ((div_lt_one h₁).2 h₂)
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h₁.ne', hR] at this
    exact lt_irrefl _ this
  have hle (u : Circle) {s : ℝ} (h₁ : 0 ≤ s) : N (s * u) ≤ c ↔ s ≤ R u := by
    refine ⟨fun h => le_of_not_gt fun h' => absurd h (not_le.2 (hgt u h')), fun h => ?_⟩
    exact h.eq_or_lt.elim (fun h => h ▸ (hR u).le) fun h => (hlt u h₁ h).le
  have heq (u : Circle) {s : ℝ} (h₁ : 0 ≤ s) : N (s * u) = c ↔ s = R u := by
    refine ⟨fun h => ((hle u h₁).1 h.le).eq_of_not_lt fun h' => (hlt u h₁ h').ne h, ?_⟩
    rintro rfl
    exact hR u
  have hRc : Continuous R := by
    refine continuous_of_isClosed_graph ?_
    have : R.graph = {p : Circle × Icc (0 : ℝ) B | N ((p.2 : ℝ) * (p.1 : ℂ)) = c} := by
      ext ⟨u, r⟩
      change R u = r ↔ N ((r : ℝ) * u) = c
      rw [heq u r.2.1, eq_comm, Subtype.ext_iff]
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  let F : ℂ → ℂ := fun y => ((R (direction y) : ℝ) : ℂ) * y
  have hF (y) : F y = ((R (direction y) * ‖y‖ : ℝ) : ℂ) * direction y := by
    rw [Complex.ofReal_mul, mul_assoc, norm_mul_direction]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      have : F 0 = 0 := mul_zero _
      rw [ContinuousAt, this]
      refine squeeze_zero_norm (a := fun y => B * ‖y‖) (fun y => ?_)
        ((continuous_const.mul continuous_norm).tendsto' _ _ (by simp))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hRp _).le]
      exact mul_le_mul_of_nonneg_right (R _).2.2 (norm_nonneg _)
    · have h₁ : ContinuousAt direction y :=
        continuousOn_direction.continuousAt (isOpen_compl_singleton.mem_nhds hy)
      exact (Complex.continuous_ofReal.continuousAt.comp (continuous_subtype_val.continuousAt.comp
        (hRc.continuousAt.comp h₁))).mul continuousAt_id
  have hn (y) : 0 ≤ R (direction y) * ‖y‖ := mul_nonneg (hRp _).le (norm_nonneg _)
  refine ⟨⟨fun y => F y, hFc.comp continuous_subtype_val⟩, ?_, ?_, ?_, ?_⟩
  · intro y y' h
    have h : F y = F y' := h
    refine Subtype.ext ?_
    have h₁ : direction (F y) = direction y := direction_ofReal_mul (hRp _) _
    have h₂ : direction (F y') = direction y' := direction_ofReal_mul (hRp _) _
    have h₃ : direction (y : ℂ) = direction (y' : ℂ) := by rw [← h₁, h, h₂]
    change ((R (direction y) : ℝ) : ℂ) * y = (R (direction y') : ℝ) * y' at h
    rw [h₃] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hRp _).ne') h
  · ext z
    constructor
    · rintro ⟨y, rfl⟩
      change N (F y) ≤ c
      rw [hF, hle _ (hn _)]
      exact mul_le_of_le_one_right (hRp _).le (mem_closedBall_zero_iff.1 y.2)
    · intro hz
      have h₁ : ‖z‖ ≤ R (direction z) := by
        rw [← hle _ (norm_nonneg z), norm_mul_direction]
        exact hz
      have h₂ : ‖(((R (direction z) : ℝ)⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hRp _).le),
          inv_mul_le_one₀ (hRp _)]
        exact h₁
      refine ⟨⟨_, mem_closedBall_zero_iff.2 h₂⟩, ?_⟩
      change ((R (direction _) : ℝ) : ℂ) * _ = z
      rw [direction_ofReal_mul (inv_pos.2 (hRp _)), ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (hRp _).ne', Complex.ofReal_one, one_mul]
  · intro y
    change N (F y) = c ↔ _
    rw [hF, heq _ (hn _)]
    exact ⟨fun h => mul_left_cancel₀ (hRp (direction y)).ne' (h.trans (mul_one _).symm),
      fun h => by rw [h, mul_one]⟩
  · intro z
    exact ⟨R (direction z), hRp _, rfl⟩

/-! ### Functions which are injective near a zero -/

/-- **A function with a nonzero complex-linear strict derivative is injective near the point**. -/
theorem exists_injOn_of_strictDeriv {f : ℂ → ℂ} {a w : ℂ} (hw : w ≠ 0) {f' : ℂ →L[ℝ] ℂ}
    (hf : HasStrictFDerivAt f f' a) (hf' : ∀ z, f' z = w * z) : ∃ U ∈ 𝓝 a, InjOn f U := by
  let e : ℂ ≃L[ℝ] ℂ := (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 w hw)).restrictScalars ℝ
  have he : (e : ℂ →L[ℝ] ℂ) = f' := by
    ext z; simp [e, hf', mul_comm]
  rw [← he] at hf
  exact ⟨_, (hf.toOpenPartialHomeomorph f).open_source.mem_nhds
    hf.mem_toOpenPartialHomeomorph_source, (hf.toOpenPartialHomeomorph f).injOn⟩

/-- **A product `(z - a) g(z)` with `g(a) ≠ 0` is injective near `a`.** -/
theorem exists_injOn_sub_mul {g : ℂ → ℂ} {a : ℂ} (hg : ContDiff ℝ 1 g) (h : g a ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn (fun z => (z - a) * g z) U := by
  refine exists_injOn_of_strictDeriv h
    (((hasStrictFDerivAt_id (𝕜 := ℝ) a).sub_const a).mul
      (ContDiffAt.hasStrictFDerivAt_fderiv (𝕂 := ℝ) hg.contDiffAt one_ne_zero)) fun z => ?_
  simp

/-- **A product `conj(z - a) g(z)` with `g(a) ≠ 0` is injective near `a`.** -/
theorem exists_injOn_conj_sub_mul {g : ℂ → ℂ} {a : ℂ} (hg : ContDiff ℝ 1 g) (h : g a ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn (fun z => conj (z - a) * g z) U := by
  obtain ⟨U, hU, hi⟩ := exists_injOn_sub_mul (g := fun z => conj (g z)) (a := a)
    (Complex.conjCLE.contDiff.comp hg) (by simpa using h)
  refine ⟨U, hU, fun z hz z' hz' h => hi hz hz' ?_⟩
  have := congrArg conj h
  simpa using this

end TopComb
