module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import TopComb.Cech.UnitSpheres
public import TopComb.TransformationGroups.InvolutionOrder.OddSectorFunction

/-!
# A class on a half of a Brieskorn manifold

Let `W_a` be a Brieskorn manifold with exponents `a_j ≥ 2`, `a_k = 2`, and `m + 2` coordinates, and
let `W₊` be the half `Re z_k ≥ 0`. With `φ = (π/2) Im z_k` and the functions `σ_p` of
`TopComb.sectorFn` put `Q(z)_j = σ_{a_j}(e^{-iφ/a_j} z_j)` for `j ≠ k`.

* `TopComb.Brieskorn.halfMap_ne_zero`: `Q` has no zeros on `W₊`. So `Q/|Q|` is a map from `W₊` to
  the sphere `S^m`.
* `TopComb.Brieskorn.halfSection`: a map `J : S^m → W₊` such that `J` followed
  by `Q/|Q|` is homotopic to the identity. So a class `σ ≠ 0` of `S^m` gives a class `e ≠ 0` of
  `W₊`.
* `TopComb.pullClass_eq_zero_of_forall_ne`: the classes of positive degree of a sphere are zero on
  the spaces that are mapped to the complement of a point.
* `TopComb.nontrivial_fieldCohomology_sphere`: `Ȟᵐ(S^m; K) ≠ 0`.
-/

@[expose] public section

noncomputable section

open Set Function Module Filter Topology Metric

open scoped Real

namespace TopComb

/-! ### Classes of spheres -/

section Spheres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : Type) [Field K]

/-- **The cohomology of the sphere `S^m` in the degree `m ≥ 1`** is not zero. -/
theorem nontrivial_fieldCohomology_sphere [FiniteDimensional ℝ E] {m : ℕ} (hm : m ≠ 0)
    (hE : finrank ℝ E = m + 1) :
    Nontrivial (FieldCohomology K m (sphere (0 : E) 1)) := by
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have : Fact (finrank ℝ E = m + 1 + 1) := ⟨hE⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  let e := onePointHyperplaneHomeoUnitSphere hv
  let e₁ := Cech.onePointSphereEquiv (ModuleCat.of K K)
    (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := m + 1) hv0)
  let e₂ := LinearEquiv.ofBijective _ (Cech.bijective_restrictMap_singleton (ModuleCat.of K K)
    (OnePoint.infty : OnePoint (ℝ ∙ v)ᗮ) m)
  let e₃ := (Cech.cohomologyIsoOfHomeomorph .rel (ModuleCat.of K K) (m + 1) e
    (A := ∅) (B := ∅) preimage_empty).toLinearEquiv
  have : Nontrivial (ModuleCat.of K K) := inferInstanceAs (Nontrivial K)
  exact ((e₃.trans e₂.symm).trans e₁).toEquiv.nontrivial

variable {K} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- **Classes on the complement of a point of a sphere.** If a map to a sphere omits a point, then
it is homotopic to a constant map, and the classes of positive degree of the sphere are pulled back
to zero. -/
theorem pullClass_eq_zero_of_forall_ne {m : ℕ} (hm : m ≠ 0) {f : C(X, sphere (0 : E) 1)}
    {q : sphere (0 : E) 1} (h : ∀ x, f x ≠ q) (z : FieldCohomology K m (sphere (0 : E) 1)) :
    pullClass K m f z = 0 := by
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have h1 : f.Homotopic (ContinuousMap.const X (-q)) :=
    ContinuousMap.homotopic_of_forall_ne_neg fun x => by
      rw [ContinuousMap.const_apply, neg_neg]
      exact h x
  rw [pullClass_eq_of_homotopic h1]
  let i : C(({-q} : Set (sphere (0 : E) 1)), sphere (0 : E) 1) := ⟨_, continuous_subtype_val⟩
  have := Cech.subsingleton_cohomology_singleton (ModuleCat.of K K) (-q) m
  have h2 : pullClass K (m + 1) i z = 0 := Subsingleton.elim _ _
  rw [← pullClass_pullClass (f := ContinuousMap.const X ⟨-q, rfl⟩) (g := i) (fun _ => rfl), h2,
    map_zero]

end Spheres

namespace Brieskorn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} (k : ι)

/-- **The map `Q`** with the coordinates `σ_{a_j}(e^{-iφ/a_j} z_j)`, `j ≠ k`, `φ = (π/2) Im z_k`. -/
def halfMap (z : Brieskorn a) : EuclideanSpace ℝ {j // j ≠ k} :=
  WithLp.toLp 2 fun j => sectorFn (a j.1)
    (Complex.exp ((-(π / 2 * (z.1 k).im / a j.1) : ℝ) * Complex.I) * z.1 j.1)

theorem halfMap_apply (z : Brieskorn a) (j : {j // j ≠ k}) :
    halfMap k z j = sectorFn (a j.1)
      (Complex.exp ((-(π / 2 * (z.1 k).im / a j.1) : ℝ) * Complex.I) * z.1 j.1) :=
  rfl

theorem continuous_halfMap : Continuous (halfMap (a := a) k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (continuous_sectorFn _).comp ?_)
  have h : ∀ i, Continuous fun z : Brieskorn a => z.1 i := fun i => by fun_prop
  have h' : Continuous fun z : Brieskorn a =>
      ((-(π / 2 * (z.1 k).im / a j.1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.mul (Complex.continuous_im.comp (h k))).div_const _).neg
  exact (Complex.continuous_exp.comp (h'.mul continuous_const)).mul (h j.1)

variable {k}

/-- **`Q` has no zeros on the half `Re z_k ≥ 0`.** At a zero of `Q` one has `z_k² = -e^{iφ} R` with
`R ≥ 0`, hence `z_k = i t e^{iφ/2}` with a real number `t`, which has the sign of `φ`; then
`Re z_k = -t sin (φ/2)` is negative unless `t = 0`. -/
theorem halfMap_ne_zero (ha : ∀ i, 2 ≤ a i) (hk : a k = 2) {z : Brieskorn a}
    (hz : 0 ≤ (z.1 k).re) : halfMap k z ≠ 0 := fun h => by
  set φ : ℝ := π / 2 * (z.1 k).im with hφ
  have hπ := Real.pi_pos
  have h1 : ∀ j : {j // j ≠ k}, ∃ r : ℝ, 0 ≤ r ∧
      z.1 j.1 ^ a j.1 = Complex.exp (φ * Complex.I) * r ∧ (r = 0 → z.1 j.1 = 0) := fun j => by
    obtain ⟨r, h2, h3, h4⟩ := pow_of_sectorFn_eq_zero (ha j.1)
      ((halfMap_apply k z j).symm.trans (congrArg (fun v : EuclideanSpace ℝ _ => v j) h))
    have hj : (a j.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := ha j.1; omega)
    refine ⟨r, h2, ?_, fun h5 => (mul_eq_zero.1 (h4 h5)).resolve_left (Complex.exp_ne_zero _)⟩
    rw [mul_pow, ← Complex.exp_nat_mul] at h3
    rw [← h3, ← mul_assoc, ← Complex.exp_add]
    rw [show (φ : ℂ) * Complex.I + (a j.1 : ℂ) *
      (((-(φ / a j.1) : ℝ) : ℂ) * Complex.I) = 0 by push_cast; field_simp; ring, Complex.exp_zero,
      one_mul]
  choose r h2 h3 h4 using h1
  have h5 := sum_pow_eq_zero z
  rw [sum_split k, hk] at h5
  have h6 : z.1 k ^ 2 = -(Complex.exp (φ * Complex.I) * ((∑ j, r j : ℝ) : ℂ)) := by
    rw [eq_neg_iff_add_eq_zero, Complex.ofReal_sum, Finset.mul_sum, ← h5]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (h3 j).symm)
  -- the square of `e^{-iφ/2} z_k` is not positive
  set w : ℂ := Complex.exp ((-(φ / 2) : ℝ) * Complex.I) * z.1 k with hw
  have h7 : w ^ 2 = -((∑ j, r j : ℝ) : ℂ) := by
    rw [hw, mul_pow, h6, ← Complex.exp_nat_mul, mul_neg, ← mul_assoc, ← Complex.exp_add,
      show ((2 : ℕ) : ℂ) * (((-(φ / 2) : ℝ) : ℂ) * Complex.I) + φ * Complex.I = 0 by
        push_cast; ring, Complex.exp_zero, one_mul]
  have hR : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ => h2 j
  have h8 : w.re = 0 := by
    have hre := congrArg Complex.re h7
    have him := congrArg Complex.im h7
    rw [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re] at hre
    rw [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at him
    rcases mul_eq_zero.1 (show w.re * w.im = 0 by linarith) with h9 | h9
    · exact h9
    · rw [h9] at hre
      nlinarith [mul_self_nonneg w.re]
  have h9 : z.1 k = Complex.exp ((φ / 2 : ℝ) * Complex.I) * ((w.im : ℂ) * Complex.I) := by
    have h10 : w = (w.im : ℂ) * Complex.I := Complex.ext (by simp [h8]) (by simp)
    rw [← h10, hw, ← mul_assoc, ← Complex.exp_add,
      show ((φ / 2 : ℝ) : ℂ) * Complex.I + ((-(φ / 2) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  have hre : (z.1 k).re = -(w.im * Real.sin (φ / 2)) := by
    conv_lhs => rw [h9]
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
    ring
  have him : (z.1 k).im = w.im * Real.cos (φ / 2) := by
    conv_lhs => rw [h9]
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
    ring
  have hle : |(z.1 k).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans ((PiLp.norm_apply_le z.1 k).trans_eq z.2.1)
  obtain ⟨hl, hu⟩ := abs_le.1 hle
  have hc : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by rw [hφ]; nlinarith, by
    rw [hφ]; nlinarith⟩
  have hw0 : w.im = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · have h10 : (z.1 k).im < 0 := him ▸ mul_neg_of_neg_of_pos h0 hc
      have h11 : Real.sin (φ / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt
        (by rw [hφ]; nlinarith) (by rw [hφ]; nlinarith)
      nlinarith [mul_pos_of_neg_of_neg h0 h11]
    · have h10 : 0 < (z.1 k).im := him ▸ mul_pos h0 hc
      have h11 : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi
        (by rw [hφ]; nlinarith) (by rw [hφ]; nlinarith)
      nlinarith [mul_pos h0 h11]
  have hzk : z.1 k = 0 := by rw [h9, hw0, Complex.ofReal_zero, zero_mul, mul_zero]
  have hw' : w = 0 := by rw [hw, hzk, mul_zero]
  have hR0 : ∑ j, r j = 0 := by
    rw [hw', zero_pow two_ne_zero, eq_comm, neg_eq_zero] at h7
    exact Complex.ofReal_eq_zero.1 h7
  have h12 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h2 j).1 hR0
  have h13 : (z : EuclideanSpace ℂ ι) = 0 := by
    ext i
    by_cases hi : i = k
    · rw [hi]
      exact hzk
    · exact h4 ⟨i, hi⟩ (h12 ⟨i, hi⟩ (Finset.mem_univ _))
  have h14 := norm_eq_one z
  rw [h13, norm_zero] at h14
  exact zero_ne_one h14

/-- **The points `J(x)` before the scaling**: `|x_j| e^{± iπ/a_j}` for `j ≠ k`, and
`(∑ |x_j|^{a_j})^{1/2}` for `k`. -/
def halfSectionAux (a : ι → ℕ) (k : ι) (x : EuclideanSpace ℝ {j // j ≠ k}) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => if h : i = k then ((√(∑ j : {j // j ≠ k}, |x j| ^ a j.1) : ℝ) : ℂ)
    else sectorArm (a i) (x ⟨i, h⟩)

theorem halfSectionAux_self (x : EuclideanSpace ℝ {j // j ≠ k}) :
    halfSectionAux a k x k = ((√(∑ j : {j // j ≠ k}, |x j| ^ a j.1) : ℝ) : ℂ) :=
  dite_eq_left rfl

theorem halfSectionAux_of_ne (x : EuclideanSpace ℝ {j // j ≠ k}) (j : {j // j ≠ k}) :
    halfSectionAux a k x j.1 = sectorArm (a j.1) (x j) :=
  dite_eq_right j.2

theorem continuous_halfSectionAux : Continuous (halfSectionAux a k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : ∀ j, Continuous fun x : EuclideanSpace ℝ {j // j ≠ k} => x j := fun j => by fun_prop
  by_cases hi : i = k
  · simp only [hi, dite_true]
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => (h j).abs.pow _))
  · simp only [hi, dite_false]
    exact (continuous_sectorArm _).comp (h _)

theorem halfSectionAux_ne_zero (ha : ∀ i, 2 ≤ a i) {x : EuclideanSpace ℝ {j // j ≠ k}}
    (hx : ‖x‖ = 1) : halfSectionAux a k x ≠ 0 := fun h => by
  have h1 : x = 0 := by
    ext j
    by_contra hj
    have h2 := sectorFn_sectorArm (ha j.1) hj
    rw [← halfSectionAux_of_ne, h] at h2
    have h3 : sectorFn (a j.1) ((0 : EuclideanSpace ℂ ι) j.1) = 0 := by
      have := sectorFn_smul (a j.1) le_rfl (0 : ℂ)
      rwa [Complex.ofReal_zero, mul_zero, zero_mul] at this
    rw [h3, mul_zero] at h2
    exact lt_irrefl _ h2
  rw [h1, norm_zero] at hx
  exact zero_ne_one hx

theorem sum_halfSectionAux (ha : ∀ i, 2 ≤ a i) (hk : a k = 2)
    (x : EuclideanSpace ℝ {j // j ≠ k}) : ∑ i, halfSectionAux a k x i ^ a i = 0 := by
  have h1 : 0 ≤ ∑ j : {j // j ≠ k}, |x j| ^ a j.1 :=
    Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) _
  rw [sum_split k, halfSectionAux_self, hk, ← Complex.ofReal_pow, Real.sq_sqrt h1,
    Complex.ofReal_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := ha j.1
  rw [proj_apply, halfSectionAux_of_ne, sectorArm_pow (by omega), add_neg_cancel]

/-- **The map `J : S^m → W_a`.** -/
def halfSection (ha : ∀ i, 2 ≤ a i) (hk : a k = 2) :
    C(sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1, Brieskorn a) where
  toFun x := ⟨wscale (weight a) (normTime (weight a) (halfSectionAux a k x.1))
    (halfSectionAux a k x.1),
    (normTime_spec (weight_ne_zero a fun i => two_pos.trans_le (ha i))
      (halfSectionAux_ne_zero ha (mem_sphere_zero_iff_norm.1 x.2))).2, by
    rw [sum_pow_wscale, sum_halfSectionAux ha hk, mul_zero]⟩
  continuous_toFun := by
    have h : Continuous fun x : sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1 =>
        halfSectionAux a k x.1 := continuous_halfSectionAux.comp continuous_subtype_val
    refine Continuous.subtype_mk ((continuous_wscale (weight a)).comp
      (Continuous.prodMk (continuous_iff_continuousAt.2 fun x => ?_) h)) _
    exact ContinuousAt.comp (f := fun x : sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1 =>
      halfSectionAux a k x.1) (x := x)
      (continuousAt_normTime (weight_ne_zero a fun i => two_pos.trans_le (ha i))
        (halfSectionAux_ne_zero ha (mem_sphere_zero_iff_norm.1 x.2))) h.continuousAt

theorem exists_halfSection_apply (ha : ∀ i, 2 ≤ a i) (hk : a k = 2)
    (x : sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, (halfSection ha hk x).1 i = c i * halfSectionAux a k x.1 i := by
  have h := normTime_pos (weight_ne_zero a fun i => two_pos.trans_le (ha i))
    (halfSectionAux_ne_zero ha (mem_sphere_zero_iff_norm.1 x.2))
  refine ⟨fun i => normTime (weight a) (halfSectionAux a k x.1) ^ weight a i,
    fun i => pow_pos h _, fun i => ?_⟩
  rw [Complex.ofReal_pow]
  rfl

/-- **The map `J`** goes into the half `Re z_k ≥ 0`, and `x_j Q(J(x))_j > 0` for `x_j ≠ 0`. -/
theorem halfSection_spec (ha : ∀ i, 2 ≤ a i) (hk : a k = 2)
    (x : sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1) :
    0 ≤ ((halfSection ha hk x).1 k).re ∧
      ∀ j, x.1 j ≠ 0 → 0 < x.1 j * halfMap k (halfSection ha hk x) j := by
  obtain ⟨c, hc, h⟩ := exists_halfSection_apply ha hk x
  have h1 : (halfSection ha hk x).1 k =
      ((c k * √(∑ j : {j // j ≠ k}, |x.1 j| ^ a j.1) : ℝ) : ℂ) := by
    rw [h, halfSectionAux_self, Complex.ofReal_mul]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [h1, Complex.ofReal_re]
    exact mul_nonneg (hc k).le (Real.sqrt_nonneg _)
  · rw [halfMap_apply, h1, Complex.ofReal_im, mul_zero, zero_div, neg_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul, h, halfSectionAux_of_ne, sectorFn_smul _ (hc _).le,
      mul_left_comm]
    exact mul_pos (hc _) (sectorFn_sectorArm (ha j.1) hj)

/-- **The map `Q/|Q|`** from a subset of the half `Re z_k ≥ 0` to the sphere. -/
def halfSphereMap (ha : ∀ i, 2 ≤ a i) (hk : a k = 2) {A : Set (Brieskorn a)}
    (hA : ∀ z ∈ A, 0 ≤ (z.1 k).re) : C(A, sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1) :=
  TauCeti.normalizeToSphere (fun z : A => halfMap k z.1)
    ((continuous_halfMap k).comp continuous_subtype_val) fun z => halfMap_ne_zero ha hk (hA z.1 z.2)

theorem halfMap_eq_smul (ha : ∀ i, 2 ≤ a i) (hk : a k = 2) {A : Set (Brieskorn a)}
    (hA : ∀ z ∈ A, 0 ≤ (z.1 k).re) (z : A) :
    halfMap k z.1 = ‖halfMap k z.1‖ • (halfSphereMap ha hk hA z).1 := by
  rw [halfSphereMap, TauCeti.coe_normalizeToSphere_apply, NormedSpace.norm_smul_normalize]

/-- **The class `e` is not zero.** For `A = {Re z_k ≥ 0}`, the pullback by `Q/|Q|` is injective,
since the composition with `J` is homotopic to the identity. -/
theorem pullClass_halfSphereMap_ne_zero (ha : ∀ i, 2 ≤ a i) (hk : a k = 2) {A : Set (Brieskorn a)}
    (hA : ∀ z, z ∈ A ↔ 0 ≤ (z.1 k).re) {K : Type} [Field K] {m : ℕ}
    {σ : FieldCohomology K m (sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1)} (hσ : σ ≠ 0) :
    pullClass K m (halfSphereMap ha hk fun z => (hA z).1) σ ≠ 0 := fun h => hσ (by
  let J := halfSection ha hk
  let J' : C(sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1, A) :=
    ⟨fun x => ⟨J x, (hA _).2 (halfSection_spec ha hk x).1⟩, J.continuous.subtype_mk _⟩
  have h3 : ((halfSphereMap ha hk fun z => (hA z).1).comp J').Homotopic (.id _) := by
    refine ContinuousMap.homotopic_id_of_forall_ne_neg fun x hx => ?_
    have h4 := halfMap_eq_smul ha hk (fun z => (hA z).1) (J' x)
    have hx' : ((halfSphereMap ha hk fun z => (hA z).1) (J' x)).1 = -x.1 := congrArg Subtype.val hx
    rw [hx'] at h4
    obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ 0 := by
      by_contra! h5
      have h6 : x.1 = 0 := by ext j; exact h5 j
      have h7 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
      rw [h6, norm_zero] at h7
      exact zero_ne_one h7
    have h5 := (halfSection_spec ha hk x).2 j hj
    have h6 : halfMap k (J x) j = ‖halfMap k (J x)‖ * -x.1 j :=
      congrArg (fun v : EuclideanSpace ℝ {j // j ≠ k} => v j) h4
    rw [h6] at h5
    nlinarith [mul_nonneg (norm_nonneg (halfMap k (J x))) (mul_self_nonneg (x.1 j))]
  rw [← pullClass_eq_self (f := .id _) (fun _ => rfl) σ, ← pullClass_eq_of_homotopic h3,
    ← pullClass_pullClass (f := J') (fun _ => rfl), h, map_zero])

/-- **The class `e` is zero where two coordinates of `Q` are not both positive.** -/
theorem pullClass_halfSphereMap_restrict (ha : ∀ i, 2 ≤ a i) (hk : a k = 2)
    {A : Set (Brieskorn a)} (hA : ∀ z ∈ A, 0 ≤ (z.1 k).re) {K : Type} [Field K] {m : ℕ}
    (hm : m ≠ 0) (σ : FieldCohomology K m (sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1))
    {D : Set (Brieskorn a)} (hD : IsCompact D) (hDA : D ⊆ A) {u v : {j // j ≠ k}}
    (hDuv : ∀ z ∈ D, ¬ (0 < halfMap k z u ∧ 0 < halfMap k z v)) :
    fieldRestrict K m hDA (pullClass K m (halfSphereMap ha hk hA) σ) = 0 := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  let w : EuclideanSpace ℝ {j // j ≠ k} := WithLp.toLp 2 fun j => if j = u ∨ j = v then 1 else 0
  have hwu : w u = 1 := ite_eq_left (Or.inl rfl)
  have hwv : w v = 1 := ite_eq_left (Or.inr rfl)
  have hw : w ≠ 0 := fun h => by
    rw [h] at hwu
    exact zero_ne_one hwu
  let q : sphere (0 : EuclideanSpace ℝ {j // j ≠ k}) 1 :=
    ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩
  refine (pullClass_pullClass (h := (halfSphereMap ha hk hA).comp
    ⟨Set.inclusion hDA, continuous_inclusion hDA⟩) (fun _ => rfl) σ).trans
      (pullClass_eq_zero_of_forall_ne hm (q := q) (fun z hz => hDuv z.1 z.2 ?_) σ)
  have h1 := halfMap_eq_smul ha hk hA ⟨z.1, hDA z.2⟩
  have h2 : (halfSphereMap ha hk hA ⟨z.1, hDA z.2⟩).1 = NormedSpace.normalize w :=
    congrArg Subtype.val hz
  have h3 : 0 < ‖halfMap k z.1‖ :=
    norm_pos_iff.2 (halfMap_ne_zero ha hk (hA z.1 (hDA z.2)))
  rw [h2, NormedSpace.normalize] at h1
  have h4 : ∀ j, halfMap k z.1 j = ‖halfMap k z.1‖ * (‖w‖⁻¹ * w j) := fun j =>
    congrArg (fun v : EuclideanSpace ℝ {j // j ≠ k} => v j) h1
  have h5 : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
  rw [h4 u, h4 v, hwu, hwv, mul_one]
  exact ⟨mul_pos h3 h5, mul_pos h3 h5⟩

end Brieskorn

end TopComb
