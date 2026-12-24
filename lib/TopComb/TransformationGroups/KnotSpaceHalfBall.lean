module

public import TopComb.TransformationGroups.KnotSpaceTransitive

/-!
# The half ball and the maps of a punctured disk to the circle

Let `D³₊ = {(x, z) ∈ ℂ × ℝ | |x|² + z² ≤ 1, z ≥ 0}` (`TopComb.HalfBall`), let
`B = D³₊ ∩ S²` (`TopComb.HalfBall.cap`), and let `A` be a finite set of points of `B` with `z > 0`.
Let `s = (0, -1)` and `A₊ = A ∪ {s} ⊆ S²`. The map `ρ : S² - s → B` which carries `(x, z)` to the
normalization of `(x, max(z, 0))` is homotopic to the identity in `S² - A₊`
(`TopComb.HalfBall.homotopic_capMap`). So the homotopy classes of maps `B - A → S¹` are the
homotopy classes of maps `S² - A₊ → S¹`, and are given by the values on the meridians at the points
of `A₊`. The space `D³₊` has a collar of `B`, and is contractible.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, pp. 285–286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace TauCeti Module Metric

open scoped unitInterval

namespace TopComb

open AlexanderDuality

/-- The square `|x|² + z²` of the Euclidean norm on `ℂ × ℝ`. -/
def sqNorm (p : ℂ × ℝ) : ℝ := ‖p.1‖ ^ 2 + p.2 ^ 2

@[fun_prop]
theorem continuous_sqNorm : Continuous sqNorm := by unfold sqNorm; fun_prop

theorem sqNorm_smul (r : ℝ) (p : ℂ × ℝ) : sqNorm (r • p) = r ^ 2 * sqNorm p := by
  rw [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, smul_eq_mul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← mul_add, sqNorm]

theorem sqNorm_nonneg (p : ℂ × ℝ) : 0 ≤ sqNorm p := by unfold sqNorm; positivity

theorem convexOn_sqNorm : ConvexOn ℝ univ sqNorm :=
  ((convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).comp_linearMap
    (LinearMap.fst ℝ ℂ ℝ)).add ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
      (LinearMap.snd ℝ ℂ ℝ))

/-- **The half ball** `D³₊ = {(x, z) ∈ ℂ × ℝ | |x|² + z² ≤ 1, z ≥ 0}`. -/
def HalfBall : Set (ℂ × ℝ) := {p | sqNorm p ≤ 1 ∧ 0 ≤ p.2}

namespace HalfBall

/-- **The spherical part** `B = D³₊ ∩ S²` of the boundary of the half ball, a disk. -/
def cap : Set HalfBall := {p | sqNorm p = 1}

/-- **The flat part** `{z = 0}` of the boundary of the half ball, the disk `D²`. -/
def flat : Set HalfBall := {p | p.1.2 = 0}

theorem isClosed_cap : IsClosed cap := isClosed_eq (by fun_prop) (by fun_prop)

theorem convex_halfBall : Convex ℝ HalfBall := by
  have h := convexOn_sqNorm.convex_le 1
  simp only [mem_univ, true_and] at h
  exact h.inter (convex_halfSpace_ge (LinearMap.snd ℝ ℂ ℝ).isLinear 0)

theorem isCompact_halfBall : IsCompact HalfBall := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_sqNorm continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  · refine (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1)).subset fun p hp => ?_
    have h : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨by nlinarith [sq_nonneg p.2, norm_nonneg p.1],
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg ‖p.1‖])⟩

instance : CompactSpace HalfBall := isCompact_iff_compactSpace.1 isCompact_halfBall

instance : CompactSpace cap := isCompact_iff_compactSpace.1 isClosed_cap.isCompact

instance : ContractibleSpace HalfBall :=
  convex_halfBall.contractibleSpace ⟨0, by simp [HalfBall, sqNorm]⟩

/-- The complement `D³₊ - B` is connected. -/
theorem isPreconnected_compl_cap : IsPreconnected capᶜ := by
  have h := convexOn_sqNorm.convex_lt 1
  simp only [mem_univ, true_and] at h
  have h₄ := (h.inter (convex_halfSpace_ge (LinearMap.snd ℝ ℂ ℝ).isLinear 0)).isPreconnected
  refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
  convert h₄ using 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨lt_of_le_of_ne q.2.1 hq, q.2.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨p, le_of_lt h, h'⟩, ne_of_lt h, rfl⟩

/-- **The collar of `B` in `D³₊`**: `(b, t) ↦ (1 - t/4) b`. -/
def collar : BoundaryCollar cap HalfBall :=
  have h₁ (t : Icc (0 : ℝ) 2) : 0 < 1 - (t : ℝ) / 4 := by linarith [t.2.2]
  have hn (p : cap × Icc (0 : ℝ) 2) :
      sqNorm ((1 - (p.2 : ℝ) / 4) • p.1.1.1) = (1 - (p.2 : ℝ) / 4) ^ 2 := by
    rw [sqNorm_smul, show sqNorm p.1.1.1 = 1 from p.1.2, mul_one]
  { toFun := ⟨fun p => ⟨(1 - (p.2 : ℝ) / 4) • p.1.1.1, by
        rw [hn]
        exact pow_le_one₀ (h₁ _).le (by linarith [p.2.2.1]), mul_nonneg (h₁ _).le p.1.1.2.2⟩, by
        fun_prop⟩
    isClosedEmbedding := by
      refine Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => ?_
      have h₂ : (1 - (p.2 : ℝ) / 4) • p.1.1.1 = (1 - (q.2 : ℝ) / 4) • q.1.1.1 :=
        congrArg Subtype.val hpq
      have h₃ := congrArg sqNorm h₂
      rw [hn, hn, pow_left_inj₀ (h₁ _).le (h₁ _).le two_ne_zero] at h₃
      have h₄ : p.2 = q.2 := Subtype.ext (by linarith)
      refine Prod.ext (Subtype.ext (Subtype.ext ?_)) h₄
      rw [h₄] at h₂
      exact smul_right_injective _ (h₁ q.2).ne' h₂
    isOpen_image_lt := by
      convert isOpen_lt (continuous_const (y := (1 / 4 : ℝ)))
        (continuous_sqNorm.comp continuous_subtype_val : Continuous fun x : HalfBall =>
          sqNorm x) using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        change 1 / 4 < sqNorm ((1 - (p.2 : ℝ) / 4) • p.1.1.1)
        rw [hn]
        have : (p.2 : ℝ) < 2 := hp
        nlinarith
      · intro hx
        have hx₀ : 1 / 4 < sqNorm x := hx
        have hr : √(sqNorm x) ^ 2 = sqNorm x := Real.sq_sqrt (sqNorm_nonneg _)
        have hr₁ : √(sqNorm x) ≤ 1 := Real.sqrt_le_one.2 x.2.1
        have hr₀ : 1 / 2 < √(sqNorm x) := Real.lt_sqrt_of_sq_lt (by linarith)
        have hr₂ : √(sqNorm x) ≠ 0 := by linarith
        have hx₁ : sqNorm ((√(sqNorm x))⁻¹ • x.1) = 1 := by
          rw [sqNorm_smul, inv_pow, hr]
          exact inv_mul_cancel₀ (by linarith)
        refine ⟨(⟨⟨(√(sqNorm x))⁻¹ • x.1, hx₁.le, mul_nonneg (by positivity) x.2.2⟩, hx₁⟩,
          ⟨4 * (1 - √(sqNorm x)), by linarith, by linarith⟩), ?_, Subtype.ext ?_⟩
        · change 4 * (1 - √(sqNorm x)) < 2
          linarith
        · change (1 - 4 * (1 - √(sqNorm x)) / 4) • (√(sqNorm x))⁻¹ • x.1 = x.1
          rw [smul_smul, show 1 - 4 * (1 - √(sqNorm x)) / 4 = √(sqNorm x) by ring,
            mul_inv_cancel₀ hr₂, one_smul] }

theorem collar_bottom : collar.bottom = ⟨Subtype.val, continuous_subtype_val⟩ := by
  refine ContinuousMap.ext fun b => Subtype.ext ?_
  change (1 - (0 : ℝ) / 4) • b.1.1 = b.1.1
  rw [zero_div, sub_zero, one_smul]

/-! ### The sphere -/

/-- The coordinates `ℝ³ ≅ ℂ × ℝ`. -/
def coord : EuclideanSpace ℝ (Fin (0 + 2 + 1)) ≃ₜ ℂ × ℝ where
  toFun p := (⟨p 0, p 1⟩, p 2)
  invFun v := !₂[v.1.re, v.1.im, v.2]
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv v := rfl
  continuous_toFun := by
    refine Continuous.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk ?_ ?_)) ?_ <;> fun_prop
  continuous_invFun := by fun_prop

theorem norm_sq_eq_sqNorm (p : EuclideanSpace ℝ (Fin (0 + 2 + 1))) :
    ‖p‖ ^ 2 = sqNorm (coord p) := by
  rw [EuclideanSpace.norm_sq_eq, sqNorm, Complex.sq_norm, Complex.normSq_apply]
  change ∑ i : Fin 3, ‖p i‖ ^ 2 = p 0 * p 0 + p 1 * p 1 + p 2 ^ 2
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The sphere `S² ⊆ ℝ³`. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin (0 + 2 + 1))) 1

/-- The coordinates `(x, z)` on `S²`. -/
def pr : C(S2, ℂ × ℝ) := ⟨fun q => coord q, coord.continuous.comp continuous_subtype_val⟩

theorem sqNorm_pr (q : S2) : sqNorm (pr q) = 1 := by
  rw [show pr q = coord q from rfl, ← norm_sq_eq_sqNorm, mem_sphere_zero_iff_norm.1 q.2, one_pow]

theorem pr_injective : Injective pr := fun _ _ h => Subtype.ext (coord.injective h)

/-- The point of `S²` with given coordinates. -/
def ofCoord (v : ℂ × ℝ) (hv : sqNorm v = 1) : S2 := ⟨coord.symm v, mem_sphere_zero_iff_norm.2 (by
  have h := norm_sq_eq_sqNorm (coord.symm v)
  rw [coord.apply_symm_apply, hv] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h)⟩

theorem pr_ofCoord (v : ℂ × ℝ) (hv : sqNorm v = 1) : pr (ofCoord v hv) = v :=
  coord.apply_symm_apply v

theorem continuous_ofCoord {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ × ℝ} (hf : Continuous f)
    (h : ∀ y, sqNorm (f y) = 1) : Continuous fun y => ofCoord (f y) (h y) :=
  (coord.symm.continuous.comp hf).subtype_mk _

/-- The normalization of a nonzero vector of `ℂ × ℝ`. -/
def unit (v : ℂ × ℝ) : ℂ × ℝ := (√(sqNorm v))⁻¹ • v

theorem sqNorm_unit {v : ℂ × ℝ} (hv : sqNorm v ≠ 0) : sqNorm (unit v) = 1 := by
  rw [unit, sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ hv]

theorem unit_smul {c : ℝ} (hc : 0 < c) (v : ℂ × ℝ) : unit (c • v) = unit v := by
  rw [unit, sqNorm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul, unit]

theorem unit_of_sqNorm_eq_one {v : ℂ × ℝ} (hv : sqNorm v = 1) : unit v = v := by
  rw [unit, hv, Real.sqrt_one, inv_one, one_smul]

theorem continuousOn_unit : ContinuousOn unit {v | sqNorm v ≠ 0} :=
  ((continuous_sqNorm.sqrt.continuousOn).inv₀ fun _ hv =>
    (Real.sqrt_ne_zero (sqNorm_nonneg _)).2 hv).smul continuousOn_id

/-- The point `s = (0, -1)` of `S²`. -/
def south : S2 := ofCoord (0, -1) (by simp [sqNorm])

theorem pr_south : pr south = (0, -1) := pr_ofCoord _ _

theorem eq_south {q : S2} (h : (pr q).1 = 0) (h' : (pr q).2 < 0) : q = south := by
  have h₁ : ‖(pr q).1‖ ^ 2 + (pr q).2 ^ 2 = 1 := sqNorm_pr q
  refine pr_injective (Prod.ext (h.trans (by rw [pr_south])) ?_)
  rw [h, norm_zero] at h₁
  rw [pr_south]
  change (pr q).2 = -1
  nlinarith

variable (A : Set HalfBall)

/-- The set `A ⊆ B` as a subset of `S²`. -/
def lift : Set S2 := {q | ∃ a ∈ A, pr q = (a : HalfBall).1}

/-- The set `A₊ = A ∪ {s}` of points of `S²`. -/
def plus : Set S2 := insert south (lift A)

variable {A}

theorem finite_lift (hA : A.Finite) : (lift A).Finite :=
  ((hA.image Subtype.val).preimage pr_injective.injOn).subset
    fun _ ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩

theorem finite_plus (hA : A.Finite) : (plus A).Finite := (finite_lift hA).insert _

/-- The vector `(x, z + t max(0, -z))`. -/
def raise (t : I) (v : ℂ × ℝ) : ℂ × ℝ := (v.1, v.2 + t * max 0 (-v.2))

theorem continuous_raise : Continuous fun p : I × (ℂ × ℝ) => raise p.1 p.2 := by
  unfold raise
  fun_prop

theorem sqNorm_raise_ne_zero (t : I) {q : S2} (hq : q ≠ south) : sqNorm (raise t (pr q)) ≠ 0 := by
  intro h
  have h₀ : ‖(pr q).1‖ ^ 2 + ((pr q).2 + t * max 0 (-(pr q).2)) ^ 2 = 0 := h
  have h₁ : (pr q).1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by
    nlinarith [sq_nonneg ‖(pr q).1‖, sq_nonneg ((pr q).2 + t * max 0 (-(pr q).2))]))
  have h₂ : 0 ≤ (pr q).2 := not_lt.1 fun h₂ => hq (eq_south h₁ h₂)
  have h₃ : ‖(pr q).1‖ ^ 2 + (pr q).2 ^ 2 = 1 := sqNorm_pr q
  rw [max_eq_left (neg_nonpos.2 h₂), mul_zero, add_zero, h₃] at h₀
  exact one_ne_zero h₀

theorem raise_of_nonneg (t : I) {v : ℂ × ℝ} (h : 0 ≤ v.2) : raise t v = v := by
  rw [raise, max_eq_left (neg_nonpos.2 h), mul_zero, add_zero]

theorem raise_one (v : ℂ × ℝ) : 0 ≤ (raise 1 v).2 := by
  change 0 ≤ v.2 + ((1 : I) : ℝ) * max 0 (-v.2)
  rw [Icc.coe_one, one_mul]
  linarith [le_max_right 0 (-v.2)]

theorem unit_snd_nonneg_iff {v : ℂ × ℝ} (hv : sqNorm v ≠ 0) : 0 < (unit v).2 ↔ 0 < v.2 := by
  have : 0 < (√(sqNorm v))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (sqNorm_nonneg _) hv.symm))
  exact mul_pos_iff_of_pos_left this

/-- A point of `S²` other than `s` which is moved over a point with `z > 0` is not moved. -/
theorem unit_raise_eq {t : I} {q : S2} (hq : q ≠ south) (h : 0 < (unit (raise t (pr q))).2) :
    unit (raise t (pr q)) = pr q := by
  rw [unit_snd_nonneg_iff (sqNorm_raise_ne_zero t hq)] at h
  have h₁ : 0 ≤ (pr q).2 := by
    by_contra! h₂
    have h₃ : 0 < (pr q).2 + t * max 0 (-(pr q).2) := h
    rw [max_eq_right (by linarith)] at h₃
    nlinarith [t.2.2]
  rw [raise_of_nonneg t h₁, unit_of_sqNorm_eq_one (sqNorm_pr q)]

variable (hA : IsClosed (plus A)) (hz : ∀ a ∈ A, 0 < (a : HalfBall).1.2)

theorem ne_south (q : complOpens hA) : (q : S2) ≠ south := fun h => q.2 (.inl h)

include hz in
theorem ofCoord_raise_notMem (t : I) (q : complOpens hA) :
    ofCoord _ (sqNorm_unit (sqNorm_raise_ne_zero t (ne_south hA q))) ∉ plus A := by
  rintro (h | ⟨a, ha, h⟩)
  · have h₁ := congrArg pr h
    rw [pr_ofCoord, pr_south, unit] at h₁
    have h₂ : (√(sqNorm (raise t (pr q))))⁻¹ ≠ 0 :=
      inv_ne_zero ((Real.sqrt_ne_zero (sqNorm_nonneg _)).2
        (sqNorm_raise_ne_zero t (ne_south hA q)))
    have h₃ : (pr q).1 = 0 := (smul_eq_zero.1 (Prod.ext_iff.1 h₁).1).resolve_left h₂
    have h₄ : 0 ≤ (pr q).2 := not_lt.1 fun h₄ => ne_south hA q (eq_south h₃ h₄)
    have h₅ := (Prod.ext_iff.1 h₁).2
    rw [raise_of_nonneg t h₄] at h₅
    have h₆ : 0 ≤ (√(sqNorm (pr q)))⁻¹ * (pr q).2 := by positivity
    have h₇ : (√(sqNorm (pr q)))⁻¹ * (pr q).2 = -1 := h₅
    linarith
  · rw [pr_ofCoord] at h
    refine q.2 (.inr ⟨a, ha, ?_⟩)
    rw [← h]
    exact (unit_raise_eq (ne_south hA q) (by rw [h]; exact hz a ha)).symm

/-- The homotopy `(t, q) ↦` normalization of `(x, z + t max(0, -z))` of `S² - A₊`. -/
def capHom : C(I × complOpens hA, complOpens hA) where
  toFun p := ⟨ofCoord _ (sqNorm_unit (sqNorm_raise_ne_zero p.1 (ne_south hA p.2))),
    ofCoord_raise_notMem hA hz p.1 p.2⟩
  continuous_toFun := (continuous_ofCoord (continuousOn_unit.comp_continuous
    (continuous_raise.comp (continuous_fst.prodMk
      (pr.continuous.comp (continuous_subtype_val.comp continuous_snd))))
    fun p : I × complOpens hA => sqNorm_raise_ne_zero p.1 (ne_south hA p.2)) _).subtype_mk _

theorem pr_capHom (t : I) (q : complOpens hA) :
    pr (capHom hA hz (t, q)) = unit (raise t (pr q)) :=
  pr_ofCoord _ (sqNorm_unit (sqNorm_raise_ne_zero t (ne_south hA q)))

/-- **The map `ρ : S² - A₊ → B - A`**: the normalization of `(x, max(z, 0))`. -/
def capMap : C(complOpens hA, ↥(cap \ A)) where
  toFun q := ⟨⟨pr (capHom hA hz (1, q)), by
      rw [pr_capHom]
      exact ⟨(sqNorm_unit (sqNorm_raise_ne_zero 1 (ne_south hA q))).le,
        mul_nonneg (by positivity) (raise_one _)⟩⟩,
    sqNorm_pr _, fun h => (capHom hA hz (1, q)).2 (.inr ⟨_, h, rfl⟩)⟩
  continuous_toFun := by fun_prop

theorem sqNorm_cap (b : ↥(cap \ A)) : sqNorm b.1.1 = 1 := b.2.1

theorem ofCoord_notMem (b : ↥(cap \ A)) : ofCoord b.1.1 (sqNorm_cap b) ∉ plus A := by
  rintro (h | ⟨a, ha, h⟩)
  · have h₁ := congrArg pr h
    rw [pr_ofCoord, pr_south] at h₁
    have h₂ : (b.1.1.2 : ℝ) = -1 := congrArg Prod.snd h₁
    have := b.1.2.2
    linarith
  · rw [pr_ofCoord] at h
    exact b.2.2 (Subtype.ext h ▸ ha)

/-- The inclusion `B - A → S² - A₊`. -/
def capIncl : C(↥(cap \ A), complOpens hA) where
  toFun b := ⟨ofCoord b.1.1 (sqNorm_cap b), ofCoord_notMem b⟩
  continuous_toFun := (continuous_ofCoord
    (continuous_subtype_val.comp continuous_subtype_val) _).subtype_mk _

theorem capMap_capIncl : (capMap hA hz).comp (capIncl hA) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun b => Subtype.ext (Subtype.ext ?_)
  change pr (capHom hA hz (1, capIncl hA b)) = b.1.1
  rw [pr_capHom, show pr (capIncl hA b : complOpens hA) = b.1.1 from
      pr_ofCoord _ (sqNorm_cap b),
    raise_of_nonneg _ b.1.2.2, unit_of_sqNorm_eq_one (sqNorm_cap b)]

/-- **`ρ` is homotopic to the identity** in `S² - A₊`. -/
theorem homotopic_capMap :
    ((capIncl hA).comp (capMap hA hz)).Homotopic (ContinuousMap.id (complOpens hA)) := by
  refine ContinuousMap.Homotopic.symm ⟨⟨capHom hA hz, fun q => ?_, fun q => ?_⟩⟩
  · refine Subtype.ext (pr_injective ?_)
    change pr (capHom hA hz (0, q)) = pr q
    rw [pr_capHom, show raise 0 (pr q) = pr q by simp [raise],
      unit_of_sqNorm_eq_one (sqNorm_pr _)]
  · refine Subtype.ext (pr_injective ?_)
    exact (pr_ofCoord _ (sqNorm_pr _)).symm

end HalfBall

end TopComb
