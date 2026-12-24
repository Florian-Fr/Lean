module

public import TopComb.TransformationGroups.ExercisesVOneMonodromy
public import TopComb.TransformationGroups.UnitaryOverDiskTrivial

/-!
# Exercise V.1: the two halves of `X₁`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293). `X₁ = {‖y‖ ≤ 3/4} × S¹` is the union of the closed halves
`{Im u ≥ 0}` and `{Im u ≤ 0}`, the images of the embeddings
`TopComb.halfEmb ε : (y, r) ↦ (y, r + iε√(1 - r²))` (`ε = ± 1`) of the compact convex set
`D = {‖y‖ ≤ 3/4} × [-1, 1]`; they meet over `r = ± 1`.

An `O(n)`-space `W` over `X₁` with orbit type `O(n)/O(n - 2)` everywhere has, over each half,
a section through points with isotropy group `H = O(n - 2)` (the covering homotopy theorem, for
the contractible `D`). Two such sections differ by the action of `N = N(H)/H` on `W^H`
(`TopComb.exists_continuous_smul_eq`), and over the points `r = ± 1` the sections of the two
halves differ by elements `c₁, c₂ ∈ N`. The product of the signs (`TopComb.planeSign`) of `c₁`
and `c₂` does not depend on the sections and is invariant under equivalence
(`TopComb.planeSign_mul_eq_of_equivalent`); spaces whose sections have the same `c₁`, `c₂` are
equivalent (`TopComb.equivalent_of_halfSections`).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix

namespace TopComb

/-! ### The parameter space `D` -/

/-- **The parameter space `D = {‖y‖ ≤ 3/4} × [-1, 1]`** of the halves of `X₁`. -/
abbrev HalfParam : Type :=
  closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4) × Icc (-1 : ℝ) 1

instance : ContractibleSpace HalfParam := by
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)).contractibleSpace
    (nonempty_closedBall.2 (by norm_num))
  have := (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
  infer_instance

instance : CompactSpace HalfParam := by
  have := isCompact_iff_compactSpace.1
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4))
  infer_instance

instance : PreconnectedSpace HalfParam := by
  have := isPreconnected_iff_preconnectedSpace.1
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
  infer_instance

theorem hereditarilyParacompact_halfParam : HereditarilyParacompact HalfParam :=
  HereditarilyParacompact.of_metrizableSpace

/-- The seam point `(y, 1)` of `D`. -/
def seamPlus (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) : HalfParam :=
  (y, ⟨1, by norm_num, le_rfl⟩)

/-- The seam point `(y, -1)` of `D`. -/
def seamMinus (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) : HalfParam :=
  (y, ⟨-1, le_rfl, by norm_num⟩)

/-- The centre `0` of `{‖y‖ ≤ 3/4}`. -/
def ballCentre : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4) :=
  ⟨0, mem_closedBall_self (by norm_num)⟩

/-! ### The embeddings of the halves -/

/-- The point `r + iε√(1 - r²)` of `S¹`, for `ε = ± 1`. -/
def halfPoint (ε : ℝ) (hε : ε ^ 2 = 1) (r : Icc (-1 : ℝ) 1) : Circle :=
  ⟨(r : ℂ) + ((ε * √(1 - (r : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I, by
    have h1 : 0 ≤ 1 - (r : ℝ) ^ 2 := by nlinarith [r.2.1, r.2.2]
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, Complex.normSq_add_mul_I, mul_pow, Real.sq_sqrt h1, hε, one_mul,
      add_sub_cancel, Real.sqrt_one]⟩

theorem coe_halfPoint (ε : ℝ) (hε : ε ^ 2 = 1) (r : Icc (-1 : ℝ) 1) :
    (halfPoint ε hε r : ℂ) = (r : ℂ) + ((ε * √(1 - (r : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I :=
  rfl

theorem re_halfPoint (ε : ℝ) (hε : ε ^ 2 = 1) (r : Icc (-1 : ℝ) 1) :
    (halfPoint ε hε r : ℂ).re = r := by
  simp [coe_halfPoint]

theorem im_halfPoint (ε : ℝ) (hε : ε ^ 2 = 1) (r : Icc (-1 : ℝ) 1) :
    (halfPoint ε hε r : ℂ).im = ε * √(1 - (r : ℝ) ^ 2) := by
  simp [coe_halfPoint]

theorem continuous_halfPoint (ε : ℝ) (hε : ε ^ 2 = 1) : Continuous (halfPoint ε hε) := by
  refine Continuous.subtype_mk ?_ _
  have hr : Continuous fun r : Icc (-1 : ℝ) 1 => (r : ℝ) := continuous_subtype_val
  exact (Complex.continuous_ofReal.comp hr).add ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_const.sub (hr.pow 2)).sqrt)).mul continuous_const)

theorem halfPoint_one (ε : ℝ) (hε : ε ^ 2 = 1) : halfPoint ε hε ⟨1, by norm_num, le_rfl⟩ = 1 :=
  Circle.ext (Complex.ext (by rw [re_halfPoint]; simp) (by rw [im_halfPoint]; simp))

theorem halfPoint_neg_one (ε : ℝ) (hε : ε ^ 2 = 1) :
    halfPoint ε hε ⟨-1, le_rfl, by norm_num⟩ = -1 :=
  Circle.ext (Complex.ext (by rw [re_halfPoint]; simp) (by rw [im_halfPoint]; simp))

theorem mem_regular_of_mem_ball (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4))
    (u : Circle) :
    ((⟨y, closedBall_subset_closedBall (by norm_num) y.2⟩, u) : SolidTorus) ∈
      solidTorusCollar.regular := by
  rw [mem_solidTorusCollar_regular_iff]
  exact mem_closedBall_zero_iff.1 y.2

/-- **The embedding `(y, r) ↦ (y, r + iε√(1 - r²))` of `D` in `X₁`**, `ε = ± 1`. -/
def halfEmb (ε : ℝ) (hε : ε ^ 2 = 1) (d : HalfParam) : solidTorusCollar.regular :=
  ⟨(⟨d.1, closedBall_subset_closedBall (by norm_num) d.1.2⟩, halfPoint ε hε d.2),
    mem_regular_of_mem_ball _ _⟩

theorem continuous_halfEmb (ε : ℝ) (hε : ε ^ 2 = 1) : Continuous (halfEmb ε hε) :=
  Continuous.subtype_mk (Continuous.prodMk
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
    ((continuous_halfPoint ε hε).comp continuous_snd)) _

theorem halfEmb_eq_iff {ε ε' : ℝ} {hε : ε ^ 2 = 1} {hε' : ε' ^ 2 = 1} {d d' : HalfParam} :
    halfEmb ε hε d = halfEmb ε' hε' d' ↔
      d = d' ∧ ε * √(1 - (d.2 : ℝ) ^ 2) = ε' * √(1 - (d.2 : ℝ) ^ 2) := by
  constructor
  · intro h
    have h1 := congrArg (fun x : solidTorusCollar.regular =>
      ((x : SolidTorus).1 : EuclideanSpace ℝ (Fin 3))) h
    have h2 := congrArg (fun x : solidTorusCollar.regular => ((x : SolidTorus).2 : ℂ)) h
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp only [halfEmb] at h1 hre him
    rw [re_halfPoint, re_halfPoint] at hre
    rw [im_halfPoint, im_halfPoint] at him
    have hd : d = d' := Prod.ext (Subtype.ext h1) (Subtype.ext hre)
    subst hd
    exact ⟨rfl, him⟩
  · rintro ⟨rfl, h⟩
    refine Subtype.ext (Prod.ext rfl (Circle.ext (Complex.ext ?_ ?_)))
    · change (halfPoint ε hε d.2 : ℂ).re = (halfPoint ε' hε' d.2 : ℂ).re
      rw [re_halfPoint, re_halfPoint]
    · change (halfPoint ε hε d.2 : ℂ).im = (halfPoint ε' hε' d.2 : ℂ).im
      rw [im_halfPoint, im_halfPoint, h]

theorem injective_halfEmb (ε : ℝ) (hε : ε ^ 2 = 1) : Injective (halfEmb ε hε) := fun _ _ h =>
  (halfEmb_eq_iff.1 h).1

theorem isClosedEmbedding_halfEmb (ε : ℝ) (hε : ε ^ 2 = 1) : IsClosedEmbedding (halfEmb ε hε) :=
  (continuous_halfEmb ε hε).isClosedEmbedding (injective_halfEmb ε hε)

theorem range_halfEmb (ε : ℝ) (hε : ε ^ 2 = 1) :
    range (halfEmb ε hε) =
      {x : solidTorusCollar.regular | 0 ≤ ε * ((x : SolidTorus).2 : ℂ).im} := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    change 0 ≤ ε * (halfPoint ε hε d.2 : ℂ).im
    rw [im_halfPoint, ← mul_assoc, ← sq, hε, one_mul]
    exact Real.sqrt_nonneg _
  · intro hx
    set u : Circle := (x : SolidTorus).2
    have hn : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      nlinarith
    have hre : (u : ℂ).re ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg ((u : ℂ).im), sq_nonneg ((u : ℂ).re + 1),
        sq_nonneg ((u : ℂ).re - 1)]
    have hy : ‖((x : SolidTorus).1 : EuclideanSpace ℝ (Fin 3))‖ ≤ 3 / 4 :=
      (mem_solidTorusCollar_regular_iff _).1 x.2
    refine ⟨(⟨((x : SolidTorus).1 : EuclideanSpace ℝ (Fin 3)), mem_closedBall_zero_iff.2 hy⟩,
      ⟨_, hre⟩), ?_⟩
    refine Subtype.ext (Prod.ext rfl (Circle.ext (Complex.ext ?_ ?_)))
    · change (halfPoint ε hε _ : ℂ).re = _
      rw [re_halfPoint]
    · change (halfPoint ε hε _ : ℂ).im = _
      rw [im_halfPoint]
      have h1 : 1 - (u : ℂ).re ^ 2 = (ε * (u : ℂ).im) ^ 2 := by
        rw [mul_pow, hε, one_mul]
        linarith
      change ε * √(1 - (u : ℂ).re ^ 2) = (u : ℂ).im
      rw [h1, Real.sqrt_sq hx, ← mul_assoc, ← sq, hε, one_mul]

theorem isClosed_range_halfEmb (ε : ℝ) (hε : ε ^ 2 = 1) : IsClosed (range (halfEmb ε hε)) :=
  (isClosedEmbedding_halfEmb ε hε).isClosed_range

theorem range_halfEmb_union :
    range (halfEmb 1 (one_pow 2)) ∪ range (halfEmb (-1) neg_one_sq) = univ := by
  rw [range_halfEmb, range_halfEmb]
  ext x
  simp only [mem_union, mem_ofPred_eq, one_mul, neg_one_mul, neg_nonneg, mem_univ, iff_true]
  exact le_total 0 _

theorem eq_seam_of_halfEmb_eq {d d' : HalfParam}
    (h : halfEmb 1 (one_pow 2) d = halfEmb (-1) neg_one_sq d') :
    d' = d ∧ (d = seamPlus d.1 ∨ d = seamMinus d.1) := by
  obtain ⟨rfl, h⟩ := halfEmb_eq_iff.1 h
  refine ⟨rfl, ?_⟩
  have h0 : √(1 - (d.2 : ℝ) ^ 2) = 0 := by linarith
  rw [Real.sqrt_eq_zero (by nlinarith [d.2.2.1, d.2.2.2])] at h0
  have h1 : ((d.2 : ℝ) - 1) * ((d.2 : ℝ) + 1) = 0 := by linear_combination -h0
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (Prod.ext rfl (Subtype.ext (by simp [seamPlus]; linarith)))
  · exact Or.inr (Prod.ext rfl (Subtype.ext (by simp [seamMinus]; linarith)))

theorem halfEmb_seamPlus (ε : ℝ) (hε : ε ^ 2 = 1) (ε' : ℝ) (hε' : ε' ^ 2 = 1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    halfEmb ε hε (seamPlus y) = halfEmb ε' hε' (seamPlus y) :=
  halfEmb_eq_iff.2 ⟨rfl, by simp [seamPlus]⟩

theorem halfEmb_seamMinus (ε : ℝ) (hε : ε ^ 2 = 1) (ε' : ℝ) (hε' : ε' ^ 2 = 1)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    halfEmb ε hε (seamMinus y) = halfEmb ε' hε' (seamMinus y) :=
  halfEmb_eq_iff.2 ⟨rfl, by simp [seamMinus]⟩

/-! ### The action of `N` on `W^H` -/

section OneType

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Xr" => solidTorusCollar.regular

include hn in
theorem compactSpace_normalizerQuotient_two : CompactSpace Nn := by
  have : CompactSpace (Subgroup.normalizer ((Hn : Subgroup Gn) : Set Gn)) :=
    isCompact_iff_compactSpace.1
      (isClosed_normalizer (isClosed_orthogonalStabilizer_two hn)).isCompact
  infer_instance

variable {E : Type*} [TopologicalSpace E] [MulAction (orthogonalGroup (Fin n) ℝ) E]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E]
  {ω : solidTorusCollar.regular → OrbitType (orthogonalGroup (Fin n) ℝ)}

omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E] in
theorem isOrbitOfType_of_spaceOver (s : SpaceOver ω E) (hω : ∀ x, ω x = OrbitType.mk Hn)
    (w : E) : IsOrbitOfType (orbit Gn w) Hn :=
  orbitTypeOf_eq_mk_iff_isOrbitOfType.1 (by rw [s.orbitTypeOf_eq, hω])

omit [TopologicalSpace E] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E] in
theorem coe_nn_smul_fixed (k : Nn) (p : fixedSubMulAction Hn E) (g : Subgroup.normalizer
    ((Hn : Subgroup Gn) : Set Gn)) (hg : (g : Nn) = k) : ((k • p : fixedSubMulAction Hn E) : E) =
      (g : Gn) • (p : E) := by
  rw [← hg]
  rfl

omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E] in
theorem proj_nn_smul (s : SpaceOver ω E) (k : Nn) (p : fixedSubMulAction Hn E) :
    s.proj ((k • p : fixedSubMulAction Hn E) : E) = s.proj p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective k
  rw [coe_nn_smul_fixed _ p g rfl, s.proj_smul]

/-- Points of `W^H` over the same point differ by an element of `N`. -/
theorem exists_nn_smul_eq (s : SpaceOver ω E) (hω : ∀ x, ω x = OrbitType.mk Hn)
    {p q : fixedSubMulAction Hn E} (h : s.proj p = s.proj q) : ∃ k : Nn, k • p = q := by
  have h1 : Quotient.mk (orbitRel Gn E) (p : E) = Quotient.mk _ (q : E) := s.homeo.injective h
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (Quotient.exact h1)
  have hg' : g⁻¹ • (p : E) = q := by rw [← hg, inv_smul_smul]
  have hN : g⁻¹ ∈ Subgroup.normalizer ((Hn : Subgroup Gn) : Set Gn) :=
    mem_normalizer_of_smul_mem (isOrbitOfType_of_spaceOver s hω) p.2 (by rw [hg']; exact q.2)
  exact ⟨((⟨g⁻¹, hN⟩ : Subgroup.normalizer ((Hn : Subgroup Gn) : Set Gn)) : Nn),
    Subtype.ext (by rw [coe_nn_smul_fixed _ p _ rfl]; exact hg')⟩

/-- `N` acts freely on `W^H`. -/
theorem eq_of_nn_smul_eq (s : SpaceOver ω E) (hω : ∀ x, ω x = OrbitType.mk Hn)
    {k k' : Nn} {p : fixedSubMulAction Hn E} (h : k • p = k' • p) : k = k' := by
  have h1 : (k'⁻¹ * k) • p = p := by rw [mul_smul, h, inv_smul_smul]
  suffices ∀ j : Nn, j • p = p → j = 1 from by
    have := this _ h1
    rw [inv_mul_eq_one] at this
    exact this.symm
  intro j hj
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective j
  have hg : (g : Gn) • (p : E) = p := by
    rw [← coe_nn_smul_fixed _ p g rfl, hj]
  have hmem : (g : Gn) ∈ stabilizer Gn (p : E) := hg
  rw [stabilizer_eq_of_mem_fixedSubMulAction (isOrbitOfType_of_spaceOver s hω) p.2] at hmem
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hmem)

include hn in
/-- **Two families of points of `W^H` over the same points differ by a continuous family in
`N`**: the family `k` with `k(d) p(d) = q(d)` has a closed graph, and `N` is compact. -/
theorem exists_continuous_smul_eq (s : SpaceOver ω E) (hω : ∀ x, ω x = OrbitType.mk Hn)
    {D : Type*} [TopologicalSpace D] (p q : C(D, fixedSubMulAction Hn E))
    (h : ∀ d, s.proj (p d) = s.proj (q d)) : ∃ k : C(D, Nn), ∀ d, k d • p d = q d := by
  have := compactSpace_normalizerQuotient_two hn
  choose k hk using fun d => exists_nn_smul_eq s hω (h d)
  have hg : Function.graph k = {z : D × Nn | z.2 • p z.1 = q z.1} := by
    ext ⟨d, j⟩
    change k d = j ↔ j • p d = q d
    exact ⟨fun h => h ▸ hk d, fun h => eq_of_nn_smul_eq s hω ((hk d).trans h.symm)⟩
  refine ⟨⟨k, continuous_of_isClosed_graph ?_⟩, hk⟩
  rw [hg]
  exact isClosed_eq (continuous_snd.smul (p.continuous.comp continuous_fst))
    (q.continuous.comp continuous_fst)

omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E] in
/-- Points over the same point lie in one orbit. -/
theorem exists_smul_eq_of_spaceOver_proj (s : SpaceOver ω E) {w w' : E} (h : s.proj w = s.proj w') :
    ∃ g : Gn, g • w' = w := by
  have h1 : Quotient.mk (orbitRel Gn E) w = Quotient.mk _ w' := s.homeo.injective h
  exact mem_orbit_iff.1 (Quotient.exact h1)

/-- **Sections over the halves of `X₁`** through points with isotropy group `H`. -/
theorem exists_halfSection (s : SpaceOver ω E) (hω : ∀ x, ω x = OrbitType.mk Hn) (ε : ℝ)
    (hε : ε ^ 2 = 1) :
    ∃ a : C(HalfParam, fixedSubMulAction Hn E), ∀ d, s.proj (a d) = halfEmb ε hε d := by
  have hk := (isClosedEmbedding_halfEmb ε hε).isEmbedding
  obtain ⟨σ, hσ⟩ := (s.restrictAlong hk).exists_section_of_contractibleSpace
    (isFiniteDimRealLieGroup_orthogonalGroup n) hereditarilyParacompact_halfParam
    (fun d => hω _)
  have hfix : ∀ d, ((σ d : s.part (range (halfEmb ε hε))) : E) ∈ fixedSubMulAction Hn E :=
    fun d => mem_fixedSubMulAction.2 fun h hh => by
      rw [← (hσ d).2] at hh
      exact congrArg Subtype.val hh
  refine ⟨⟨fun d => ⟨σ d, hfix d⟩, (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩,
    fun d => ?_⟩
  change s.proj (σ d : E) = _
  rw [← s.apply_restrictAlong_proj hk (σ d), (hσ d).1]

/-- An equivalence maps `W^H` to `W'^H`. -/
def fixedMapOfEquiv {E' : Type*} [TopologicalSpace E'] [MulAction Gn E']
    (θ : EquivariantHomeomorph Gn E E') : C(fixedSubMulAction Hn E, fixedSubMulAction Hn E') :=
  ⟨fun x => ⟨θ x, mem_fixedSubMulAction.2 fun h hh =>
    (θ.map_smul' h x).symm.trans (congrArg θ (mem_fixedSubMulAction.1 x.2 h hh))⟩,
    (θ.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E] in
theorem fixedMapOfEquiv_smul {E' : Type*} [TopologicalSpace E'] [MulAction Gn E']
    (θ : EquivariantHomeomorph Gn E E') (k : Nn) (x : fixedSubMulAction Hn E) :
    fixedMapOfEquiv θ (k • x) = k • fixedMapOfEquiv θ x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective k
  refine Subtype.ext ?_
  change θ ((((g : Nn) • x : fixedSubMulAction Hn E)) : E) = _
  rw [coe_nn_smul_fixed _ _ g rfl, coe_nn_smul_fixed _ _ g rfl]
  exact θ.map_smul' (g : Gn) x

theorem planeSign_sq (k : Nn) : planeSign hn k ^ 2 = 1 := by
  rcases planeSign_eq_or hn k with h | h <;> rw [h] <;> norm_num

/-- `planeSign ∘ k` is constant on a preconnected space. -/
theorem planeSign_eq_of_preconnected {D : Type*} [TopologicalSpace D] [PreconnectedSpace D]
    (k : C(D, Nn)) (d d' : D) : planeSign hn (k d) = planeSign hn (k d') := by
  have hc : Continuous fun d => planeSign hn (k d) := (continuous_planeSign hn).comp k.continuous
  have hset : {d | planeSign hn (k d) = 1} = {d | 0 < planeSign hn (k d)} := by
    ext d
    rcases planeSign_eq_or hn (k d) with h | h <;> norm_num [h]
  have hU : IsClopen {d | planeSign hn (k d) = 1} :=
    ⟨isClosed_eq hc continuous_const, by rw [hset]; exact isOpen_lt continuous_const hc⟩
  rcases isClopen_iff.1 hU with h | h
  · have h1 : ∀ d, planeSign hn (k d) = -1 := fun d =>
      (planeSign_eq_or hn (k d)).resolve_left fun h' => (h ▸ h' : d ∈ (∅ : Set D))
    rw [h1, h1]
  · have h1 : ∀ d, planeSign hn (k d) = 1 := fun d => by
      have : d ∈ {d | planeSign hn (k d) = 1} := h ▸ mem_univ d
      exact this
    rw [h1, h1]

omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) E] [T2Space E] in
/-- **The sign invariant of the halves.** Let `W ≈ W'` over `X₁` (orbit type `G/H` everywhere),
with sections `a₁, a₂` of `W` and `b₁, b₂` of `W'` over the two halves through `W^H`, and
`c₁ a₁ = a₂`, `c₂ a₁ = a₂`, `c₁' b₁ = b₂`, `c₂' b₁ = b₂` at `(0, 1)` and `(0, -1)`. Then
`sign(c₁) sign(c₂) = sign(c₁') sign(c₂')`. -/
theorem planeSign_mul_eq_of_equivalent {E' : Type*} [TopologicalSpace E'] [MulAction Gn E']
    [ContinuousSMul Gn E'] [T2Space E'] {s : SpaceOver ω E} {s' : SpaceOver ω E'}
    (hω : ∀ x, ω x = OrbitType.mk Hn) (hs : s.Equivalent s')
    {a₁ a₂ : C(HalfParam, fixedSubMulAction Hn E)} {b₁ b₂ : C(HalfParam, fixedSubMulAction Hn E')}
    (ha₁ : ∀ d, s.proj (a₁ d) = halfEmb 1 (one_pow 2) d)
    (ha₂ : ∀ d, s.proj (a₂ d) = halfEmb (-1) neg_one_sq d)
    (hb₁ : ∀ d, s'.proj (b₁ d) = halfEmb 1 (one_pow 2) d)
    (hb₂ : ∀ d, s'.proj (b₂ d) = halfEmb (-1) neg_one_sq d) {c₁ c₂ c₁' c₂' : Nn}
    (hc₁ : c₁ • a₁ (seamPlus ballCentre) = a₂ (seamPlus ballCentre))
    (hc₂ : c₂ • a₁ (seamMinus ballCentre) = a₂ (seamMinus ballCentre))
    (hc₁' : c₁' • b₁ (seamPlus ballCentre) = b₂ (seamPlus ballCentre))
    (hc₂' : c₂' • b₁ (seamMinus ballCentre) = b₂ (seamMinus ballCentre)) :
    planeSign hn c₁ * planeSign hn c₂ = planeSign hn c₁' * planeSign hn c₂' := by
  obtain ⟨θ, hθ⟩ := hs
  let Θ := fixedMapOfEquiv (n := n) θ
  have hΘ : ∀ x : fixedSubMulAction Hn E, s'.proj (Θ x) = s.proj x := fun x => hθ x
  obtain ⟨k₁, hk₁⟩ := exists_continuous_smul_eq hn s' hω b₁ (Θ.comp a₁) fun d => by
    rw [hb₁, ContinuousMap.comp_apply, hΘ, ha₁]
  obtain ⟨k₂, hk₂⟩ := exists_continuous_smul_eq hn s' hω b₂ (Θ.comp a₂) fun d => by
    rw [hb₂, ContinuousMap.comp_apply, hΘ, ha₂]
  have key : ∀ (z : HalfParam) (c c' : Nn), c • a₁ z = a₂ z → c' • b₁ z = b₂ z →
      planeSign hn c * planeSign hn (k₁ z) = planeSign hn (k₂ z) * planeSign hn c' := by
    intro z c c' hc hc'
    have h1 : (c * k₁ z) • b₁ z = (k₂ z * c') • b₁ z := by
      rw [mul_smul, mul_smul, hk₁, hc', hk₂, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        ← hc, fixedMapOfEquiv_smul]
    rw [← planeSign_mul, ← planeSign_mul, eq_of_nn_smul_eq s' hω h1]
  have e1 := key _ _ _ hc₁ hc₁'
  have e2 := key _ _ _ hc₂ hc₂'
  rw [planeSign_eq_of_preconnected hn k₁ (seamPlus ballCentre) (seamMinus ballCentre),
    planeSign_eq_of_preconnected hn k₂ (seamPlus ballCentre) (seamMinus ballCentre)] at e1
  have hA := planeSign_sq hn (k₁ (seamMinus ballCentre))
  have hB := planeSign_sq hn (k₂ (seamMinus ballCentre))
  linear_combination (planeSign hn c₂ * planeSign hn (k₁ (seamMinus ballCentre))) * e1 +
    (planeSign hn (k₂ (seamMinus ballCentre)) * planeSign hn c₁') * e2 -
    (planeSign hn c₁ * planeSign hn c₂) * hA + (planeSign hn c₁' * planeSign hn c₂') * hB

/-- **The equivariant map of a half given by sections**: for sections `a` of `W` and `b` of `W'`
over the same half through `W^H`, `W'^H`, the map `g a(d) ↦ g b(d)` on the part of `W` over the
half; `G × D → W` is a closed surjection onto that part. -/
theorem exists_equivariantMap_of_halfSection {E' : Type*} [TopologicalSpace E'] [MulAction Gn E']
    [ContinuousSMul Gn E'] (s : SpaceOver ω E) (s' : SpaceOver ω E')
    (hω : ∀ x, ω x = OrbitType.mk Hn) (ε : ℝ) (hε : ε ^ 2 = 1)
    (a : C(HalfParam, fixedSubMulAction Hn E)) (b : C(HalfParam, fixedSubMulAction Hn E'))
    (ha : ∀ d, s.proj (a d) = halfEmb ε hε d) (hb : ∀ d, s'.proj (b d) = halfEmb ε hε d) :
    ∃ f : EquivariantMap Gn (s.part (range (halfEmb ε hε))) E',
      (∀ (w : s.part (range (halfEmb ε hε))) (g : Gn) (d : HalfParam),
        (w : E) = g • (a d : E) → f w = g • (b d : E')) ∧
      ∀ w, s'.proj (f w) = s.proj w := by
  have hmem : ∀ (g : Gn) (d : HalfParam), g • (a d : E) ∈ s.part (range (halfEmb ε hε)) :=
    fun g d => ⟨d, by rw [s.proj_smul, ha]⟩
  let π : Gn × HalfParam → s.part (range (halfEmb ε hε)) := fun p => ⟨p.1 • (a p.2 : E),
    hmem p.1 p.2⟩
  have hπc : Continuous π :=
    (continuous_fst.smul
      (continuous_subtype_val.comp (a.continuous.comp continuous_snd))).subtype_mk _
  have hπs : Surjective π := fun w => by
    obtain ⟨d, hd⟩ := w.2
    obtain ⟨g, hg⟩ := exists_smul_eq_of_spaceOver_proj s (w := (w : E)) (w' := (a d : E))
      (by rw [ha, ← hd])
    exact ⟨(g, d), Subtype.ext hg⟩
  have hq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  have hwd : ∀ (g g' : Gn) (d d' : HalfParam), g • (a d : E) = g' • (a d' : E) →
      g • (b d : E') = g' • (b d' : E') := by
    intro g g' d d' h
    have hdd : d = d' := injective_halfEmb ε hε (by
      have := congrArg s.proj h
      rwa [s.proj_smul, s.proj_smul, ha, ha] at this)
    subst hdd
    have h1 : (g'⁻¹ * g) • (a d : E) = a d := by rw [mul_smul, h, inv_smul_smul]
    have h2 : g'⁻¹ * g ∈ Hn := by
      rw [← stabilizer_eq_of_mem_fixedSubMulAction (isOrbitOfType_of_spaceOver s hω) (a d).2]
      exact h1
    have h3 := mem_fixedSubMulAction.1 (b d).2 _ h2
    rw [mul_smul] at h3
    conv_rhs => rw [← h3]
    rw [smul_inv_smul]
  choose gz hgz using fun w => hπs w
  let f : s.part (range (halfEmb ε hε)) → E' := fun w => (gz w).1 • (b (gz w).2 : E')
  have hfπ : ∀ p, f (π p) = p.1 • (b p.2 : E') := fun p =>
    hwd _ _ _ _ (congrArg Subtype.val (hgz (π p)))
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have : f ∘ π = fun p => p.1 • (b p.2 : E') := funext hfπ
    rw [this]
    exact continuous_fst.smul (continuous_subtype_val.comp (b.continuous.comp continuous_snd))
  have hf : ∀ (w : s.part (range (halfEmb ε hε))) (g : Gn) (d : HalfParam),
      (w : E) = g • (a d : E) → f w = g • (b d : E') := fun w g d h => by
    have : w = π (g, d) := Subtype.ext h
    rw [this, hfπ]
  refine ⟨⟨⟨f, hfc⟩, fun g w => ?_⟩, hf, fun w => ?_⟩
  · change f (g • w) = g • f w
    obtain ⟨⟨g', d⟩, rfl⟩ := hπs w
    rw [hf (g • π (g', d)) (g * g') d (by change g • g' • _ = _; rw [smul_smul]), hfπ,
      smul_smul]
  · change s'.proj (f w) = _
    obtain ⟨⟨g', d⟩, rfl⟩ := hπs w
    rw [hfπ, s'.proj_smul, hb]
    change _ = s.proj (g' • (a d : E))
    rw [s.proj_smul, ha]

/-- **Spaces with sections of the same seam elements are equivalent.** Let `W`, `W'` be
`G`-spaces over `X₁` with orbit type `G/H` everywhere, with sections `a₁, a₂` of `W` and `b₁, b₂`
of `W'` over the two halves through `W^H`, `W'^H`, such that over each point `(y, ± 1)` of the
seam the same `c ∈ N` has `c a₁ = a₂` and `c b₁ = b₂`. Then `W ≈ W'` over `X₁`:
`g a_i(d) ↦ g b_i(d)` pastes over the closed cover by the halves. -/
theorem equivalent_of_halfSections {E' : Type*} [TopologicalSpace E'] [MulAction Gn E']
    [ContinuousSMul Gn E'] [T2Space E'] (s : SpaceOver ω E) (s' : SpaceOver ω E')
    (hω : ∀ x, ω x = OrbitType.mk Hn)
    {a₁ a₂ : C(HalfParam, fixedSubMulAction Hn E)} {b₁ b₂ : C(HalfParam, fixedSubMulAction Hn E')}
    (ha₁ : ∀ d, s.proj (a₁ d) = halfEmb 1 (one_pow 2) d)
    (ha₂ : ∀ d, s.proj (a₂ d) = halfEmb (-1) neg_one_sq d)
    (hb₁ : ∀ d, s'.proj (b₁ d) = halfEmb 1 (one_pow 2) d)
    (hb₂ : ∀ d, s'.proj (b₂ d) = halfEmb (-1) neg_one_sq d)
    (hc : ∀ d, d = seamPlus d.1 ∨ d = seamMinus d.1 →
      ∃ c : Nn, c • a₁ d = a₂ d ∧ c • b₁ d = b₂ d) :
    s.Equivalent s' := by
  obtain ⟨f₁, hf₁, hp₁⟩ := exists_equivariantMap_of_halfSection s s' hω 1 (one_pow 2) a₁ b₁ ha₁ hb₁
  obtain ⟨f₂, hf₂, hp₂⟩ := exists_equivariantMap_of_halfSection s s' hω (-1) neg_one_sq a₂ b₂ ha₂
    hb₂
  refine SpaceOver.equivalent_of_closed_cover s s' (isClosed_range_halfEmb 1 (one_pow 2))
    (isClosed_range_halfEmb (-1) neg_one_sq) range_halfEmb_union f₁ f₂ hp₁ hp₂ ?_
  intro w hw₁ hw₂
  have e₁ := hf₁ ⟨w, hw₁⟩
  have e₂ := hf₂ ⟨w, hw₂⟩
  obtain ⟨d, hd⟩ := hw₁
  obtain ⟨d', hd'⟩ := hw₂
  obtain ⟨-, hseam⟩ := eq_seam_of_halfEmb_eq (hd.trans hd'.symm)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_spaceOver_proj s (w := (a₁ d : E)) (w' := w)
    (by rw [ha₁, hd])
  obtain ⟨c, hca, hcb⟩ := hc d hseam
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective c
  have hwa : w = g⁻¹ • (a₁ d : E) := by rw [← hg, inv_smul_smul]
  have ha₂' : (a₂ d : E) = (m : Gn) • (a₁ d : E) := by
    rw [← hca, coe_nn_smul_fixed _ _ m rfl]
  have hb₂' : (b₂ d : E') = (m : Gn) • (b₁ d : E') := by
    rw [← hcb, coe_nn_smul_fixed _ _ m rfl]
  rw [e₁ g⁻¹ d hwa, e₂ (g⁻¹ * (m : Gn)⁻¹) d (by
    change w = _
    rw [ha₂', mul_smul, inv_smul_smul, hwa]), hb₂', mul_smul, inv_smul_smul]

theorem rotationClass_one : rotationClass hn 1 = 1 := by
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ?_)
  rw [mem_orthogonalStabilizer_two_iff hn]
  constructor <;> simp [circleRotation_smul]

/-- The point `t y` of `{‖y‖ ≤ 3/4}`, `0 ≤ t ≤ 1`. -/
def solidBallScale (t : ℝ) (ht : |t| ≤ 1) (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4) :=
  ⟨t • (y : EuclideanSpace ℝ (Fin 3)), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (mem_closedBall_zero_iff.1 y.2)⟩

theorem abs_half_le (r : Icc (-1 : ℝ) 1) : |(1 - (r : ℝ)) / 2| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [r.2.1, r.2.2]

/-- The homotopy `Γ(r, y) = h((1 - r)/2 · y) h(0)⁻¹ [R(exp((1 - r)/2 · θ₀))]` from `1` (at `r = 1`)
to `h` (at `r = -1`), for `h(0) = [R(exp θ₀)]`. -/
def ballHomotopy (h : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), Nn)) (θ₀ : ℝ)
    (d : HalfParam) : Nn :=
  h (solidBallScale ((1 - (d.2 : ℝ)) / 2) (abs_half_le d.2) d.1) * (h ballCentre)⁻¹ *
    rotationClass hn (Circle.exp ((1 - (d.2 : ℝ)) / 2 * θ₀))

theorem continuous_ballHomotopy (h : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), Nn))
    (θ₀ : ℝ) : Continuous (ballHomotopy hn h θ₀) := by
  have hr : Continuous fun d : HalfParam => (1 - (d.2 : ℝ)) / 2 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 2
  refine ((h.continuous.comp ?_).mul continuous_const).mul
    ((continuous_rotationClass hn).comp (Circle.exp.continuous.comp (hr.mul continuous_const)))
  exact (hr.smul (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem ballHomotopy_seamPlus (h : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), Nn))
    (θ₀ : ℝ) (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    ballHomotopy hn h θ₀ (seamPlus y) = 1 := by
  have h0 : solidBallScale ((1 - ((seamPlus y).2 : ℝ)) / 2) (abs_half_le _) (seamPlus y).1 =
      ballCentre := Subtype.ext (by simp [solidBallScale, seamPlus, ballCentre])
  rw [ballHomotopy, h0, mul_inv_cancel, one_mul]
  have h1 : (1 - ((seamPlus y).2 : ℝ)) / 2 * θ₀ = 0 := by simp [seamPlus]
  rw [h1, Circle.exp_zero, rotationClass_one]

theorem ballHomotopy_seamMinus (h : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), Nn))
    {w₀ : Circle} (hw₀ : rotationClass hn w₀ = h ballCentre)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4)) :
    ballHomotopy hn h (Complex.arg w₀) (seamMinus y) = h y := by
  have h0 : solidBallScale ((1 - ((seamMinus y).2 : ℝ)) / 2) (abs_half_le _) (seamMinus y).1 = y :=
    Subtype.ext (by simp [solidBallScale, seamMinus])
  have h1 : (1 - ((seamMinus y).2 : ℝ)) / 2 * Complex.arg w₀ = Complex.arg w₀ := by
    simp [seamMinus]
  rw [ballHomotopy, h0, h1, Circle.exp_arg, hw₀, inv_mul_cancel_right]

/-- `y ↦ (y, 1)`. -/
def seamPlusMap : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), HalfParam) :=
  ⟨seamPlus, continuous_id.prodMk continuous_const⟩

/-- `y ↦ (y, -1)`. -/
def seamMinusMap : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), HalfParam) :=
  ⟨seamMinus, continuous_id.prodMk continuous_const⟩

/-- **Normal form of the sections over the halves.** A `G`-space over `X₁` with orbit type `G/H`
everywhere has sections `a₁, a₂` over the two halves through `W^H` with `a₁ = a₂` over
`(y, 1)` and `c a₁ = a₂` over `(y, -1)`, for `c = 1` or `c = m` the reflection. Starting from
any sections, with `k₁ a₁ = a₂` over `(y, 1)` and `k₂ a₁ = a₂` over `(y, -1)`, `a₂` is replaced by
`k₁⁻¹ Γ a₂` for a homotopy `Γ` from `1` to `k₁ c k₂⁻¹`, which has sign `1`. -/
theorem exists_halfSections_normal (s : SpaceOver ω E) (hω : ∀ x, ω x = OrbitType.mk Hn) :
    ∃ (a₁ a₂ : C(HalfParam, fixedSubMulAction Hn E)) (c : Nn), (c = 1 ∨ c = flipClass hn) ∧
      (∀ d, s.proj (a₁ d) = halfEmb 1 (one_pow 2) d) ∧
      (∀ d, s.proj (a₂ d) = halfEmb (-1) neg_one_sq d) ∧
      (∀ y, a₁ (seamPlus y) = a₂ (seamPlus y)) ∧
      (∀ y, c • a₁ (seamMinus y) = a₂ (seamMinus y)) := by
  obtain ⟨a₁, ha₁⟩ := exists_halfSection s hω 1 (one_pow 2)
  obtain ⟨a₂, ha₂⟩ := exists_halfSection s hω (-1) neg_one_sq
  obtain ⟨k₁, hk₁⟩ := exists_continuous_smul_eq hn s hω (a₁.comp seamPlusMap)
    (a₂.comp seamPlusMap) fun y => by
      simp only [ContinuousMap.comp_apply]
      rw [ha₁, ha₂]
      exact halfEmb_seamPlus _ _ _ _ y
  obtain ⟨k₂, hk₂⟩ := exists_continuous_smul_eq hn s hω (a₁.comp seamMinusMap)
    (a₂.comp seamMinusMap) fun y => by
      simp only [ContinuousMap.comp_apply]
      rw [ha₁, ha₂]
      exact halfEmb_seamMinus _ _ _ _ y
  classical
  set c : Nn := if planeSign hn (k₁ ballCentre) = planeSign hn (k₂ ballCentre) then 1
    else flipClass hn with hc_def
  have hc : c = 1 ∨ c = flipClass hn := by
    by_cases h : planeSign hn (k₁ ballCentre) = planeSign hn (k₂ ballCentre)
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  let h : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 4), Nn) :=
    ⟨fun y => k₁ y * c * (k₂ y)⁻¹, (k₁.continuous.mul continuous_const).mul k₂.continuous.inv⟩
  have hsign : planeSign hn (h ballCentre) = 1 := by
    change planeSign hn (k₁ ballCentre * c * (k₂ ballCentre)⁻¹) = 1
    rw [planeSign_mul, planeSign_mul, planeSign_inv, hc_def]
    by_cases hs : planeSign hn (k₁ ballCentre) = planeSign hn (k₂ ballCentre)
    · rw [ite_eq_left hs, planeSign_one, mul_one, hs, ← sq, planeSign_sq]
    · rw [ite_eq_right hs, planeSign_flipClass]
      rcases planeSign_eq_or hn (k₁ ballCentre) with h1 | h1 <;>
        rcases planeSign_eq_or hn (k₂ ballCentre) with h2 | h2 <;> rw [h1, h2] at hs ⊢ <;>
        norm_num at *
  obtain ⟨w₀, hw₀⟩ := exists_rotationClass_eq_of_sign hn hsign
  let β : C(HalfParam, Nn) := ⟨fun d => (k₁ d.1)⁻¹ * ballHomotopy hn h (Complex.arg w₀) d,
    (k₁.continuous.comp continuous_fst).inv.mul (continuous_ballHomotopy hn h _)⟩
  let a₂' : C(HalfParam, fixedSubMulAction Hn E) :=
    ⟨fun d => β d • a₂ d, β.continuous.smul a₂.continuous⟩
  refine ⟨a₁, a₂', c, hc, ha₁, fun d => ?_, fun y => ?_, fun y => ?_⟩
  · change s.proj ((β d • a₂ d : fixedSubMulAction Hn E) : E) = _
    rw [proj_nn_smul, ha₂]
  · change a₁ (seamPlus y) = β (seamPlus y) • a₂ (seamPlus y)
    have e : k₁ y • a₁ (seamPlus y) = a₂ (seamPlus y) := hk₁ y
    change a₁ (seamPlus y) = ((k₁ y)⁻¹ * ballHomotopy hn h (Complex.arg w₀) (seamPlus y)) •
      a₂ (seamPlus y)
    rw [ballHomotopy_seamPlus, mul_one, ← e, inv_smul_smul]
  · change c • a₁ (seamMinus y) = β (seamMinus y) • a₂ (seamMinus y)
    have e : k₂ y • a₁ (seamMinus y) = a₂ (seamMinus y) := hk₂ y
    change c • a₁ (seamMinus y) = ((k₁ y)⁻¹ * ballHomotopy hn h (Complex.arg w₀) (seamMinus y)) •
      a₂ (seamMinus y)
    rw [ballHomotopy_seamMinus hn h hw₀, ← e, ← mul_smul]
    change c • a₁ (seamMinus y) = ((k₁ y)⁻¹ * (k₁ y * c * (k₂ y)⁻¹) * k₂ y) • a₁ (seamMinus y)
    congr 1
    group

end OneType

end TopComb
