module

public import TopComb.TransformationGroups.SmoothKnots.PairTurn
public import TopComb.TransformationGroups.SecondClassificationTheoremCircle
public import TopComb.TransformationGroups.KnotSpaceClass

/-!
# Equivariant self-maps of `ℂⁿ × N` over the orbit space

Let `V_y : ℂⁿ → ℂⁿ`, `y ∈ N`, be a continuous family of equivariant maps over the orbit map
`θ : ℂⁿ → ℝ₊ × ℂ` that fix the pairs `z = u + iv` with dependent `u` and `v`. Then `V_y` is a
rotation in the plane of `u` and `v`, by an angle that depends continuously on `(θ(z), y)`,
`θ(z) ≠ 0`, and is zero over `0 × ℂ`. So `V` can be changed near `0 × N`, by means of a function of
`θ(z)`, to the identity (compare G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, pp. 283-284 and p. 336).

* `TopComb.IsPairGauge`: these families;
* `TopComb.IsPairGauge.exists_angle`: the angle;
* `TopComb.IsPairGauge.exists_eq_near_zero`: the change to the identity near `0 × N`.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Topology Filter Complex unitInterval

open scoped ComplexConjugate

namespace TopComb

variable {n : ℕ} {N : Type*} [TopologicalSpace N]

/-- **Families of equivariant self-maps of `ℂⁿ` over the orbit space** that fix the dependent
pairs. -/
structure IsPairGauge (V : FramePair n × N → FramePair n) : Prop where
  continuous : Continuous V
  map_smul : ∀ (g : orthogonalGroup (Fin n) ℝ) z y, V (g • z, y) = g • V (z, y)
  gramTheta_eq : ∀ z y, gramTheta (V (z, y)) = gramTheta z
  eq_self : ∀ z y, (gramTheta z).1 = 0 → V (z, y) = z

variable (N) in
/-- The points `(p, y)` of `(ℝ₊ × ℂ) × N` with `p ≠ 0`. -/
def PuncturedBase : Type _ := {q : (ℝ × ℂ) × N // 0 ≤ q.1.1 ∧ q.1 ≠ 0}

namespace PuncturedBase

instance : TopologicalSpace (PuncturedBase N) := inferInstanceAs (TopologicalSpace (Subtype _))

theorem isInducing_val : IsInducing (Subtype.val : PuncturedBase N → (ℝ × ℂ) × N) :=
  ⟨rfl⟩

/-- The point `(p, y)`. -/
def mk (p : ℝ × ℂ) (y : N) (h : 0 ≤ p.1) (h0 : p ≠ 0) : PuncturedBase N := ⟨(p, y), h, h0⟩

theorem continuous_val : Continuous (Subtype.val : PuncturedBase N → (ℝ × ℂ) × N) :=
  continuous_subtype_val

theorem continuous_mk {Y : Type*} [TopologicalSpace Y] {p : Y → ℝ × ℂ} {y : Y → N}
    (hp : Continuous p) (hy : Continuous y) (h : ∀ t, 0 ≤ (p t).1) (h0 : ∀ t, p t ≠ 0) :
    Continuous fun t ↦ mk (p t) (y t) (h t) (h0 t) :=
  (hp.prodMk hy).subtype_mk _

/-- The retraction of the punctured half-space to the point `(1, 0)`. -/
def toInterior : C(PuncturedBase N, PuncturedBase N) :=
  ⟨fun q ↦ mk (1, 0) q.1.2 zero_le_one fun h ↦ one_ne_zero (congrArg Prod.fst h),
    continuous_mk continuous_const (continuous_snd.comp continuous_val) _ _⟩

/-- The retraction of the punctured half-space to the point `(0, 1)`. -/
def toBoundary : C(PuncturedBase N, PuncturedBase N) :=
  ⟨fun q ↦ mk (0, 1) q.1.2 le_rfl fun h ↦ one_ne_zero (congrArg Prod.snd h),
    continuous_mk continuous_const (continuous_snd.comp continuous_val) _ _⟩

theorem homotopic_toInterior :
    (ContinuousMap.id (PuncturedBase N)).Homotopic toInterior := by
  let p : I × PuncturedBase N → ℝ × ℂ := fun q ↦
    ((1 - (q.1 : ℝ)) * q.2.1.1.1 + q.1, (1 - (q.1 : ℝ)) • q.2.1.1.2)
  have h1 : Continuous fun q : I × PuncturedBase N ↦ q.2.1.1 :=
    continuous_fst.comp (continuous_val.comp continuous_snd)
  have h2 : Continuous fun q : I × PuncturedBase N ↦ (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous p := (((continuous_const.sub h2).mul (continuous_fst.comp h1)).add h2).prodMk
    ((continuous_const.sub h2).smul (continuous_snd.comp h1))
  have h3 : ∀ q, 0 ≤ (p q).1 := fun q ↦
    add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) q.2.2.1) q.1.2.1
  have h4 : ∀ q, p q ≠ 0 := by
    intro q h
    have h5 : (1 - (q.1 : ℝ)) * q.2.1.1.1 + q.1 = 0 := congrArg Prod.fst h
    have h6 : (1 - (q.1 : ℝ)) • q.2.1.1.2 = 0 := congrArg Prod.snd h
    have h7 := mul_nonneg (sub_nonneg.2 q.1.2.2) q.2.2.1
    have h8 : (q.1 : ℝ) = 0 := by linarith [q.1.2.1]
    rw [h8, sub_zero, one_mul, add_zero] at h5
    rw [h8, sub_zero, one_smul] at h6
    exact q.2.2.2 (Prod.ext h5 h6)
  refine ⟨⟨⟨fun q ↦ mk (p q) q.2.1.2 (h3 q) (h4 q), continuous_mk hp
    (continuous_snd.comp (continuous_val.comp continuous_snd)) _ _⟩, fun q ↦ ?_, fun q ↦ ?_⟩⟩
  · refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) rfl)
    · change (1 - ((0 : I) : ℝ)) * q.1.1.1 + ((0 : I) : ℝ) = _
      simp
    · change (1 - ((0 : I) : ℝ)) • q.1.1.2 = _
      simp
  · refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) rfl)
    · change (1 - ((1 : I) : ℝ)) * q.1.1.1 + ((1 : I) : ℝ) = 1
      simp
    · change (1 - ((1 : I) : ℝ)) • q.1.1.2 = 0
      simp

theorem homotopic_toBoundary :
    (toInterior : C(PuncturedBase N, PuncturedBase N)).Homotopic toBoundary := by
  let p : I × PuncturedBase N → ℝ × ℂ := fun q ↦ (1 - (q.1 : ℝ), ((q.1 : ℝ) : ℂ))
  have h2 : Continuous fun q : I × PuncturedBase N ↦ (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous p := (continuous_const.sub h2).prodMk (continuous_ofReal.comp h2)
  have h4 : ∀ q, p q ≠ 0 := by
    intro q h
    have h5 : 1 - (q.1 : ℝ) = 0 := congrArg Prod.fst h
    have h6 : ((q.1 : ℝ) : ℂ) = 0 := congrArg Prod.snd h
    rw [ofReal_eq_zero.1 h6] at h5
    norm_num at h5
  refine ⟨⟨⟨fun q ↦ mk (p q) q.2.1.2 (sub_nonneg.2 q.1.2.2) (h4 q), continuous_mk hp
    (continuous_snd.comp (continuous_val.comp continuous_snd)) _ _⟩, fun q ↦ ?_, fun q ↦ ?_⟩⟩
  · refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) rfl)
    · change 1 - ((0 : I) : ℝ) = 1
      simp
    · change (((0 : I) : ℝ) : ℂ) = 0
      simp
  · refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) rfl)
    · change 1 - ((1 : I) : ℝ) = 0
      simp
    · change (((1 : I) : ℝ) : ℂ) = 1
      simp

/-- The points over the interior of `ℝ₊ × ℂ` form a preconnected set. -/
theorem isPreconnected_interior [PreconnectedSpace N] :
    IsPreconnected {q : PuncturedBase N | 0 < q.1.1.1} := by
  have h1 : IsPreconnected ({p : ℝ × ℂ | 0 < p.1} ×ˢ (univ : Set N)) :=
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℂ).isLinear 0).isPreconnected.prod
      isPreconnected_univ
  refine isInducing_val.isPreconnected_image.1 ?_
  convert h1 using 1
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, mem_univ _⟩
  · rintro ⟨hq, -⟩
    refine ⟨⟨q, le_of_lt (show 0 < q.1.1 from hq), fun h ↦ ?_⟩, hq, rfl⟩
    have h2 : (0 : ℝ) < q.1.1 := hq
    rw [h] at h2
    exact lt_irrefl _ h2

/-- The points over the boundary of `ℝ₊ × ℂ` form a preconnected set. -/
theorem isPreconnected_boundary [PreconnectedSpace N] :
    IsPreconnected {q : PuncturedBase N | q.1.1.1 = 0} := by
  have h1 : IsPreconnected ({w : ℂ | w ≠ 0} ×ˢ (univ : Set N)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (0 : ℂ)).isPreconnected.prod
      isPreconnected_univ
  have h2 : Continuous fun q : ℂ × N ↦ (((0 : ℝ), q.1), q.2) := by fun_prop
  refine isInducing_val.isPreconnected_image.1 ?_
  convert h1.image _ h2.continuousOn using 1
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1.1.2, q.1.2), ⟨fun h ↦ q.2.2 (Prod.ext hq h), mem_univ _⟩, ?_⟩
    exact Prod.ext (Prod.ext (Eq.symm hq) rfl) rfl
  · rintro ⟨⟨w, y⟩, ⟨hw, -⟩, rfl⟩
    exact ⟨⟨((0, w), y), le_refl (0 : ℝ), fun h ↦ hw (congrArg Prod.snd h)⟩, rfl, rfl⟩

/-! ### The section of the orbit map -/

/-- The Gram matrix `(r, w)` with `r² - |w|² = p₀`, for `p = (p₀, w)`. -/
def gram (q : PuncturedBase N) : ℝ × ℂ := (√(q.1.1.1 + normSq q.1.1.2), q.1.1.2)

omit [TopologicalSpace N] in
theorem add_normSq_pos (q : PuncturedBase N) : 0 < q.1.1.1 + normSq q.1.1.2 := by
  rcases q.2.1.eq_or_lt with h | h
  · rw [← h, zero_add]
    exact normSq_pos.2 fun h1 ↦ q.2.2 (Prod.ext h.symm h1)
  · exact add_pos_of_pos_of_nonneg h (normSq_nonneg _)

omit [TopologicalSpace N] in
theorem gram_mem (q : PuncturedBase N) : gram q ∈ gramCone := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← normSq_eq_norm_sq]
  exact le_add_of_nonneg_left q.2.1

omit [TopologicalSpace N] in
theorem gram_fst_pos (q : PuncturedBase N) : 0 < (gram q).1 := Real.sqrt_pos.2 (add_normSq_pos q)

theorem continuous_gram : Continuous (gram : PuncturedBase N → ℝ × ℂ) := by
  have h1 : Continuous fun q : PuncturedBase N ↦ q.1.1 := continuous_fst.comp continuous_val
  exact (Real.continuous_sqrt.comp ((continuous_fst.comp h1).add
    (continuous_normSq.comp (continuous_snd.comp h1)))).prodMk (continuous_snd.comp h1)

/-- **The section of `θ`** over the punctured half-space. -/
def sect (hn : 2 ≤ n) (q : PuncturedBase N) : FramePair n := gramSection hn (gram q)

theorem continuous_sect (hn : 2 ≤ n) : Continuous (sect hn : PuncturedBase N → FramePair n) :=
  (continuousOn_gramSection hn).comp_continuous continuous_gram gram_fst_pos

omit [TopologicalSpace N] in
theorem pairGram_sect (hn : 2 ≤ n) (q : PuncturedBase N) : pairGram (sect hn q) = gram q :=
  pairGram_gramSection hn (gram_mem q)

omit [TopologicalSpace N] in
theorem gramTheta_sect (hn : 2 ≤ n) (q : PuncturedBase N) : gramTheta (sect hn q) = q.1.1 := by
  rw [gramTheta, pairGram_sect]
  exact Prod.ext (by rw [gram, Real.sq_sqrt (add_normSq_pos q).le, add_sub_cancel_right]) rfl

end PuncturedBase

/-! ### The angle -/

/-- **Uniqueness of the coefficients** of a pair with given Gram matrix, up to multiplication by a
number of absolute value one. -/
theorem coeff_eq_of_pairGram_eq (hn : 2 ≤ n) {a b a' b' : ℂ}
    (h : pairGram (frameRight a b (basePair hn)) = pairGram (frameRight a' b' (basePair hn)))
    (hab : normSq b ≤ normSq a) (hab' : normSq b' ≤ normSq a') (ha : a ≠ 0) :
    normSq a = normSq a' ∧ ∀ u : ℂ, normSq u = 1 → a = u * a' → b = u * b' := by
  have hθ : (gramTheta (frameRight a b (basePair hn))).1 =
      (gramTheta (frameRight a' b' (basePair hn))).1 := by rw [gramTheta_eq_iff_pairGram.2 h]
  rw [gramTheta_frameRight_fst, gramTheta_frameRight_fst] at hθ
  rw [pairGram_frameRight_basePair, pairGram_frameRight_basePair] at h
  have h1 : 2 * (normSq a + normSq b) = 2 * (normSq a' + normSq b') := congrArg Prod.fst h
  have h2 : 4 * conj a * b = 4 * conj a' * b' := congrArg Prod.snd h
  have h3 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hθ
  refine ⟨by linarith, fun u hu hau ↦ ?_⟩
  have hu1 : conj u * u = 1 := by rw [mul_comm, mul_conj, hu, ofReal_one]
  have ha' : conj a' ≠ 0 := fun h4 ↦ ha (by rw [hau, (map_eq_zero _).1 h4, mul_zero])
  have hu0 : conj u ≠ 0 := left_ne_zero_of_mul_eq_one hu1
  rw [hau, map_mul] at h2
  refine mul_left_cancel₀ (mul_ne_zero hu0 ha') ?_
  linear_combination h2 / 4 - conj a' * b' * hu1

/-- `z ↦ z/|z|`, for a map without zeros. -/
def unitMap {Y : Type*} [TopologicalSpace Y] (a : C(Y, ℂ)) (ha : ∀ y, a y ≠ 0) : C(Y, Circle) :=
  ⟨fun y ↦ ⟨a y / ‖a y‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ha y))])⟩,
    Continuous.subtype_mk (a.continuous.div (continuous_ofReal.comp a.continuous.norm)
      fun y ↦ ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha y))) _⟩

theorem coe_unitMap_mul {Y : Type*} [TopologicalSpace Y] (a : C(Y, ℂ)) (ha : ∀ y, a y ≠ 0) (y : Y) :
    a y = unitMap a ha y * (‖a y‖ : ℂ) :=
  (div_mul_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha y)))).symm

namespace IsPairGauge

open PuncturedBase

variable {V : FramePair n × N → FramePair n}

/-- **The coefficients of a gauge.** -/
theorem exists_coeff (hV : IsPairGauge V) (hn : 2 ≤ n) :
    ∃ a b : C(PuncturedBase N, ℂ),
      (∀ q, V (sect hn q, q.1.2) = frameRight (a q) (b q) (basePair hn)) ∧
      ∀ q, q.1.1.1 = 0 → a q = rootA (gram q) ∧ b q = rootB (gram q) := by
  let M : PuncturedBase N → FramePair n := fun q ↦ V (sect hn q, q.1.2)
  have hM : Continuous M :=
    hV.continuous.comp ((continuous_sect hn).prodMk (continuous_snd.comp continuous_val))
  have hc := (continuous_planeCoeff hn).comp hM
  refine ⟨⟨fun q ↦ (planeCoeff hn (M q)).1, continuous_fst.comp hc⟩,
    ⟨fun q ↦ (planeCoeff hn (M q)).2, continuous_snd.comp hc⟩,
    fun q ↦ (frameRight_planeCoeff hn fun g hg ↦ ?_).symm, fun q hq ↦ ?_⟩
  · rw [← hV.map_smul, sect, gramSection, frameRight_stabilizer_two hn _ _ hg]
  · have h1 : M q = frameRight (rootA (gram q)) (rootB (gram q)) (basePair hn) :=
      hV.eq_self _ _ (by rw [gramTheta_sect, hq])
    have h2 := planeCoeff_frameRight hn (rootA (gram q)) (rootB (gram q))
    rw [← h1] at h2
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- **A gauge preserves the orientation of the planes.** Otherwise it would give a homotopy from the
identity of the circle to a constant map. -/
theorem normSq_le_normSq [PreconnectedSpace N] (hV : IsPairGauge V) (hn : 2 ≤ n)
    {a b : C(PuncturedBase N, ℂ)}
    (hab : ∀ q, V (sect hn q, q.1.2) = frameRight (a q) (b q) (basePair hn))
    (h0 : ∀ q, q.1.1.1 = 0 → a q = rootA (gram q) ∧ b q = rootB (gram q)) (q : PuncturedBase N) :
    normSq (b q) ≤ normSq (a q) := by
  have hθ : ∀ q, (2 * (normSq (a q) - normSq (b q))) ^ 2 = q.1.1.1 := fun q ↦ by
    rw [← gramTheta_frameRight_fst hn, ← hab, hV.gramTheta_eq, gramTheta_sect]
  have hr : ∀ q, 2 * (normSq (a q) + normSq (b q)) = (gram q).1 := fun q ↦ by
    have h1 := gramTheta_eq_iff_pairGram.1 (hV.gramTheta_eq (sect hn q) q.1.2)
    rw [hab, pairGram_frameRight_basePair, pairGram_sect] at h1
    exact congrArg Prod.fst h1
  by_contra! hq
  have hd : Continuous fun q ↦ normSq (a q) - normSq (b q) :=
    (continuous_normSq.comp a.continuous).sub (continuous_normSq.comp b.continuous)
  have hq0 : 0 < q.1.1.1 := by
    rw [← hθ]
    exact sq_pos_of_ne_zero (mul_ne_zero two_ne_zero (sub_neg.2 hq).ne)
  have hle : ∀ q, normSq (a q) ≤ normSq (b q) := by
    intro q'
    rcases q'.2.1.eq_or_lt with h1 | h1
    · have h2 := hθ q'
      rw [← h1] at h2
      have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
      linarith
    · by_contra! h2
      obtain ⟨q₁, hq₁, h3⟩ := isPreconnected_interior.intermediate_value (f := fun q ↦
        normSq (a q) - normSq (b q)) hq0 h1 hd.continuousOn ⟨(sub_neg.2 hq).le, (sub_pos.2 h2).le⟩
      have h4 := hθ q₁
      beta_reduce at h3
      rw [h3] at h4
      have h5 : 0 < q₁.1.1.1 := hq₁
      rw [← h4] at h5
      norm_num at h5
  have hb : ∀ q, b q ≠ 0 := fun q' h1 ↦ by
    have h2 := hle q'
    have h3 := hr q'
    have h4 := gram_fst_pos q'
    rw [h1, map_zero] at h2 h3
    linarith [normSq_nonneg (a q')]
  let v := unitMap b hb
  let ω : C(Circle, PuncturedBase N) := ⟨fun c ↦ PuncturedBase.mk (0, c) q.1.2 le_rfl
    fun h ↦ c.coe_ne_zero (congrArg Prod.snd h), continuous_mk
      (continuous_const.prodMk continuous_subtype_val) continuous_const _ _⟩
  have h1 : v.comp ω = ContinuousMap.id Circle := by
    ext c
    change b (ω c) / ‖b (ω c)‖ = (c : ℂ)
    rw [(h0 (ω c) rfl).2, rootB]
    have h2 : 0 < 4 * rootA (gram (ω c)) := mul_pos four_pos (rootA_pos (gram_fst_pos _))
    have h3 : (gram (ω c)).2 = c := rfl
    rw [h3, norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h2.le]
    have h4 := ofReal_ne_zero.2 h2.ne'
    rw [ofReal_div, ofReal_one, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h4]
  have h2 : (v.comp ω).Homotopic (ContinuousMap.const Circle
      (v (toInterior (ω 1)))) := by
    have h3 := (ContinuousMap.Homotopic.refl v).comp
      (homotopic_toInterior.comp (ContinuousMap.Homotopic.refl ω))
    exact h3
  rw [h1, ContinuousMap.homotopic_iff_circleDegree_eq, ContinuousMap.circleDegree_id,
    ContinuousMap.circleDegree_const] at h2
  exact one_ne_zero h2

/-- **The angle of a gauge**: it is a rotation in the planes of the pairs, by an angle that is a
continuous function on the orbit space off the origin and is zero over the boundary. -/
theorem exists_angle [PreconnectedSpace N] (hV : IsPairGauge V) (hn : 2 ≤ n) :
    ∃ α : C(PuncturedBase N, ℝ), (∀ q, q.1.1.1 = 0 → α q = 0) ∧
      ∀ (q : PuncturedBase N) (z : FramePair n), gramTheta z = q.1.1 →
        V (z, q.1.2) = pairTurn (α q) z := by
  obtain ⟨a, b, hab, h0⟩ := hV.exists_coeff hn
  have hle := hV.normSq_le_normSq hn hab h0
  have hG : ∀ q, pairGram (frameRight (a q) (b q) (basePair hn)) =
      pairGram (frameRight (rootA (gram q)) (rootB (gram q)) (basePair hn)) := fun q ↦ by
    rw [← hab]
    exact gramTheta_eq_iff_pairGram.1 (hV.gramTheta_eq (sect hn q) q.1.2)
  have ha : ∀ q, a q ≠ 0 := fun q h1 ↦ by
    have h2 := hle q
    have h3 := congrArg Prod.fst ((hG q).trans (pairGram_sect hn q))
    have h4 := gram_fst_pos q
    rw [← h3, pairGram_frameRight_basePair, h1, map_zero, zero_add] at h4
    rw [h1, map_zero] at h2
    dsimp only at h4
    linarith
  let u := unitMap a ha
  have hu1 : ∀ q, q.1.1.1 = 0 → u q = 1 := fun q hq ↦ by
    refine Subtype.ext ?_
    change a q / ‖a q‖ = 1
    have h2 := rootA_pos (gram_fst_pos q)
    rw [(h0 q hq).1, Complex.norm_real, Real.norm_of_nonneg h2.le]
    exact div_self (ofReal_ne_zero.2 h2.ne')
  have hu : u.Homotopic 1 := by
    have h1 := (ContinuousMap.Homotopic.refl u).comp
      (homotopic_toInterior.trans homotopic_toBoundary)
    have h2 : u.comp toBoundary = 1 := ContinuousMap.ext fun q ↦ hu1 _ rfl
    rw [h2] at h1
    exact h1
  obtain ⟨θ, hθ⟩ := exists_exp_mul_eq_of_homotopic hu
  have hθ' : ∀ q, u q = Circle.exp (θ q) := fun q ↦ (hθ q).trans (mul_one _)
  have hθ0 : ∀ q, q.1.1.1 = 0 → θ q = θ (toBoundary q) := fun q hq ↦ by
    have h1 : IsDiscrete (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
      ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi)))⟩
    obtain ⟨c, -, hc⟩ := isPreconnected_boundary.eqOn_const_of_mapsTo h1 (f := θ)
      θ.continuous.continuousOn (fun q' hq' ↦ by
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hθ' q').symm.trans (hu1 q' hq'))
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [hm, zsmul_eq_mul]⟩) ⟨0, zero_mem _⟩
    exact (hc hq).trans (hc (x := toBoundary q) rfl).symm
  let α : C(PuncturedBase N, ℝ) := θ - θ.comp toBoundary
  have hα : ∀ q, u q = Circle.exp (α q) := fun q ↦ by
    change u q = Circle.exp (θ q - θ (toBoundary q))
    rw [Circle.exp_sub, ← hθ', ← hθ', hu1 (toBoundary q) rfl, div_one]
  refine ⟨α, fun q hq ↦ sub_eq_zero.2 (hθ0 q hq), fun q z hz ↦ ?_⟩
  rcases q.2.1.eq_or_lt with hq | hq
  · rw [hV.eq_self _ _ (by rw [hz, ← hq]), show α q = 0 from sub_eq_zero.2 (hθ0 q hq.symm),
      pairTurn_zero]
  · obtain ⟨g, rfl⟩ := gramTheta_eq_iff.1 (hz.trans (gramTheta_sect hn q).symm)
    rw [hV.map_smul, hab, pairTurn_smul]
    congr 1
    have h1 : normSq (rootB (gram q)) ≤ normSq (rootA (gram q) : ℂ) := by
      have h2 := four_mul_rootA_sq (gram_mem q)
      have h3 := four_mul_normSq_rootB (gram_mem q) (gram_fst_pos q)
      have h4 := Real.sqrt_nonneg ((gram q).1 ^ 2 - ‖(gram q).2‖ ^ 2)
      rw [normSq_ofReal]
      nlinarith
    have h2 : normSq (rootB (gram q)) < normSq (rootA (gram q) : ℂ) := by
      refine lt_of_le_of_ne h1 fun h3 ↦ ?_
      have h4 := gramTheta_frameRight_fst hn (rootA (gram q)) (rootB (gram q))
      rw [h3, sub_self] at h4
      have h5 : (gramTheta (sect hn q)).1 = q.1.1.1 := by rw [gramTheta_sect]
      rw [← h5] at hq
      change 0 < (gramTheta (frameRight _ _ _)).1 at hq
      rw [h4] at hq
      norm_num at hq
    obtain ⟨h3, h4⟩ := coeff_eq_of_pairGram_eq hn (hG q) (hle q) h1 (ha q)
    have h5 : a q = Circle.exp (α q) * (rootA (gram q) : ℂ) := by
      have h6 := coe_unitMap_mul a ha q
      have h7 : ‖a q‖ = rootA (gram q) := by
        have h8 := rootA_pos (gram_fst_pos q)
        rw [normSq_ofReal, normSq_eq_norm_sq, ← pow_two] at h3
        exact (pow_left_inj₀ (norm_nonneg _) h8.le two_ne_zero).1 h3
      rw [h7] at h6
      rw [← hα]
      exact h6
    have h6 : b q = Circle.exp (α q) * rootB (gram q) := h4 _ (Circle.normSq_coe _) h5
    rw [h5, h6]
    exact (pairTurn_frameRight hn h2 (α q)).symm

/-- **The change of a gauge near the zero section**: there is a gauge that is the identity at the
points with `‖θ(z)‖ ≤ 1` and is equal to `V` at the points with `‖θ(z)‖ ≥ 2`. -/
theorem exists_eq_near_zero [PreconnectedSpace N] (hV : IsPairGauge V) (hn : 2 ≤ n) :
    ∃ W : FramePair n × N → FramePair n, IsPairGauge W ∧
      (∀ z y, ‖gramTheta z‖ ≤ 1 → W (z, y) = z) ∧
      ∀ z y, 2 ≤ ‖gramTheta z‖ → W (z, y) = V (z, y) := by
  classical
  obtain ⟨α, hα0, hα⟩ := hV.exists_angle hn
  let μ : ℝ → ℝ := fun t ↦ max 0 (min 1 (t - 1))
  have hμ : Continuous μ := by fun_prop
  have hθ0 : ∀ z : FramePair n, z ≠ 0 → gramTheta z ≠ 0 := fun z hz h ↦
    hz (gramTheta_eq_zero_iff.1 h)
  let β : FramePair n × N → ℝ := fun q ↦ if h : q.1 = 0 then 0 else
    μ ‖gramTheta q.1‖ * α (PuncturedBase.mk (gramTheta q.1) q.2 (gramTheta_nonneg _) (hθ0 _ h))
  have hβ : ∀ z y (h : z ≠ 0), β (z, y) = μ ‖gramTheta z‖ *
      α (PuncturedBase.mk (gramTheta z) y (gramTheta_nonneg _) (hθ0 _ h)) := fun z y h ↦
    dite_eq_right h
  have hβ0 : ∀ q : FramePair n × N, (gramTheta q.1).1 = 0 → β q = 0 := by
    rintro ⟨z, y⟩ h
    by_cases hz : z = 0
    · exact dite_eq_left hz
    · rw [hβ z y hz, hα0 _ h, mul_zero]
  have hβc : ∀ q : FramePair n × N, q.1 ≠ 0 → ContinuousAt β q := by
    intro q hq
    have hopen : IsOpen {q : FramePair n × N | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    refine ContinuousOn.continuousAt (s := {q | q.1 ≠ 0}) ?_ (hopen.mem_nhds hq)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun q : {q : FramePair n × N | q.1 ≠ 0} ↦ gramTheta q.1.1 :=
      contDiff_gramTheta.continuous.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun q : {q : FramePair n × N | q.1 ≠ 0} ↦ μ ‖gramTheta q.1.1‖ *
        α (PuncturedBase.mk (gramTheta q.1.1) q.1.2 (gramTheta_nonneg _) (hθ0 _ q.2)) :=
      (hμ.comp h1.norm).mul (α.continuous.comp (continuous_mk h1
        (continuous_snd.comp continuous_subtype_val) _ _))
    exact h2.congr fun q ↦ (hβ q.1.1 q.1.2 q.2).symm
  refine ⟨fun q ↦ pairTurn (β q) q.1, ⟨continuous_pairTurn_comp hn continuous_fst hβc hβ0,
    fun g z y ↦ ?_, fun z y ↦ gramTheta_pairTurn hn (hβ0 (z, y)), fun z y h ↦ ?_⟩,
    fun z y h ↦ ?_, fun z y h ↦ ?_⟩
  · have h1 : β (g • z, y) = β (z, y) := by
      by_cases hz : z = 0
      · rw [hz, smul_zero]
      · have hz' : g • z ≠ 0 := fun h ↦ hz ((smul_eq_zero_iff_eq g).1 h)
        rw [hβ _ _ hz, hβ _ _ hz']
        congr 2
        · rw [gramTheta_smul]
        · exact Subtype.ext (Prod.ext (gramTheta_smul g z) rfl)
    change pairTurn (β (g • z, y)) (g • z) = g • pairTurn (β (z, y)) z
    rw [h1, pairTurn_smul]
  · change pairTurn (β (z, y)) z = z
    rw [hβ0 (z, y) h, pairTurn_zero]
  · change pairTurn (β (z, y)) z = z
    have h1 : β (z, y) = 0 := by
      by_cases hz : z = 0
      · exact dite_eq_left hz
      · have h2 : μ ‖gramTheta z‖ = 0 :=
          max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 h))
        rw [hβ z y hz, h2, zero_mul]
    rw [h1, pairTurn_zero]
  · have hz : z ≠ 0 := fun h1 ↦ by
      rw [h1, gramTheta_eq_zero_iff.2 rfl, norm_zero] at h
      norm_num at h
    have h2 : μ ‖gramTheta z‖ = 1 := by
      change max 0 (min 1 (‖gramTheta z‖ - 1)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    change pairTurn (β (z, y)) z = V (z, y)
    rw [hβ z y hz, h2, one_mul]
    exact (hα (PuncturedBase.mk (gramTheta z) y (gramTheta_nonneg _) (hθ0 _ hz)) z rfl).symm

end IsPairGauge

end TopComb
