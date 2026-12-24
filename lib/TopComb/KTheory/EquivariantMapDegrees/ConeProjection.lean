module

public import TopComb.EquivariantHomotopy.DegreeCongruences.PointedMaps
public import TopComb.EquivariantHomotopy.Stable.SphereSum

/-!
# A comparison map between two suspensions

Let `V` be a finite-dimensional complex inner product space. A pointed map `f : S^V → S^W` has two
suspensions `S^{V ⊕ ℂ} → S^{W ⊕ ℂ}`. One is the smash product `f ∧ id`. The other one is the
one-point compactification of the radial map `TopComb.suspMap f`, which uses the stereographic
projection `S^V ≅ S(V ⊕ ℝ)`. This file constructs a map

`κ_V : S^{V ⊕ ℂ} → S^{V ⊕ ℂ}`, `(v, s + it) ↦ q(v, s) ∧ (1/r - r + it)`, `r = |(v, s)|`,

where `q(v, s) ∈ S^V` corresponds to `(v, s) / r` under the stereographic projection
(`TopComb.coneProjection`). It has the following properties.

* It is continuous (`TopComb.continuous_coneProjection`).
* `κ_W ∘ (suspMap f)⁺ = (f ∧ id) ∘ κ_V` (`TopComb.coneProjection_suspMap`).
* It commutes with linear isometries (`TopComb.coneProjection_isometry`).
* The points `κ_V(x)` and `x + 1` of the sphere are never antipodal, and the points `x + 1` and `x`
  are never antipodal (`TopComb.poleFun_coneProjection_ne`, `TopComb.poleFun_poleShift_ne`). Hence
  `κ_V` is homotopic to the identity through maps which commute with the linear isometries of `V`.

* `TopComb.poleProj`: the map `(V ⊕ ℝ) ∖ 0 → S^V` given by the radial projection to the unit sphere.
-/

@[expose] public section

noncomputable section

open Metric Module Topology Filter Set
open scoped OnePoint

namespace TopComb

/-! ### Maps to a sphere -/

section Tendsto

/-- A map to a one-point compactification tends to `∞` if the norms of its finite values become
arbitrarily large. -/
theorem tendsto_onePoint_infty_of_norm {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {k : α → OnePoint E} (h : ∀ R : ℝ, ∀ᶠ a in l, ∀ w : E, k a = (w : OnePoint E) → R < ‖w‖) :
    Tendsto k l (𝓝 ∞) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro K ⟨-, hK⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [h R] with a ha
  cases hk : k a with
  | infty => exact .inr rfl
  | coe w => exact .inl ⟨w, fun hw ↦ (ha w hk).not_ge (hR w hw), rfl⟩

/-- If the second factor tends to `∞`, then the smash product tends to `∞`. -/
theorem tendsto_sphereAdd_infty {α U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] (φ : (U × V) ≃ₗ[ℝ] W) {l : Filter α}
    (p : α → OnePoint U) {k : α → OnePoint V} (hk : Tendsto k l (𝓝 ∞)) :
    Tendsto (fun a ↦ sphereAdd φ (p a, k a)) l (𝓝 ∞) := by
  refine tendsto_nhds.2 fun O hO hO' ↦ ?_
  obtain ⟨A, B, -, hB, hA, hB', hAB⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (OnePoint U)))
    (isCompact_singleton (x := (∞ : OnePoint V)))
    (hO.preimage (continuous_sphereAdd φ)) (by
      rintro ⟨x, y⟩ ⟨-, hy⟩
      obtain rfl : y = ∞ := hy
      rw [mem_preimage, sphereAdd_infty_right]
      exact hO')
  filter_upwards [hk (hB.mem_nhds (hB' rfl))] with a ha
  exact hAB ⟨hA (mem_univ _), ha⟩

end Tendsto

/-! ### The radial projection to the sphere -/

section Projection

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The stereographic projection has values in the unit sphere. -/
theorem norm_poleFun (p : OnePoint V) : ‖poleFun p‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (poleFun_mem p)

/-- The vector `z/|z|` belongs to the unit sphere. -/
theorem inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

open Classical in
/-- **The radial projection** `(V ⊕ ℝ) ∖ 0 → S(V ⊕ ℝ) ≅ S^V`; the point `0` is sent to `∞`. -/
def poleProj (z : WithLp 2 (V × ℝ)) : OnePoint V :=
  if hz : z ≠ 0 then (poleHomeomorph V).symm ⟨‖z‖⁻¹ • z, inv_norm_smul_mem_sphere hz⟩ else ∞

/-- The value of the radial projection at a vector `z ≠ 0`. -/
theorem poleProj_of_ne {z : WithLp 2 (V × ℝ)} (hz : z ≠ 0) : poleProj z =
    (poleHomeomorph V).symm ⟨‖z‖⁻¹ • z, inv_norm_smul_mem_sphere hz⟩ := dite_eq_left hz

/-- The point of the unit sphere which corresponds to the radial projection of `z` is `z/|z|`. -/
theorem poleFun_poleProj {z : WithLp 2 (V × ℝ)} (hz : z ≠ 0) :
    poleFun (poleProj z) = ‖z‖⁻¹ • z := by
  rw [poleProj_of_ne hz, ← coe_poleHomeomorph, Homeomorph.apply_symm_apply]

/-- The radial projection is the inverse of the stereographic projection on the unit sphere. -/
theorem poleProj_poleFun (p : OnePoint V) : poleProj (poleFun p) = p := by
  have h : poleFun p ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_poleFun]; exact one_ne_zero)
  refine poleFun_injective ?_
  rw [poleFun_poleProj h, norm_poleFun, inv_one, one_smul]

/-- The radial projection is continuous on the complement of `0`. -/
theorem continuousOn_poleProj : ContinuousOn (poleProj (V := V)) {0}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous fun z : ({0}ᶜ : Set (WithLp 2 (V × ℝ))) ↦
      (⟨‖z.1‖⁻¹ • z.1, inv_norm_smul_mem_sphere z.2⟩ : sphere (0 : WithLp 2 (V × ℝ)) 1) :=
    ((continuous_subtype_val.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 z.2).smul
      continuous_subtype_val).subtype_mk _
  exact ((poleHomeomorph V).symm.continuous.comp h).congr fun z ↦
    (poleProj_of_ne z.2).symm

/-- The radial projection is natural for linear isometries. -/
theorem poleProj_isometryCone (i : V →ₗᵢ[ℝ] W) (z : WithLp 2 (V × ℝ)) :
    poleProj (isometryCone i z) = OnePoint.map i (poleProj z) := by
  by_cases hz : z = 0
  · have h : isometryCone i z = 0 := norm_eq_zero.1 (by rw [norm_isometryCone, hz, norm_zero])
    rw [hz] at h
    rw [hz, h, poleProj, poleProj, dite_eq_right (not_not.2 rfl), dite_eq_right (not_not.2 rfl)]
    rfl
  · have h : isometryCone i z ≠ 0 := norm_ne_zero_iff.1 (by
      rw [norm_isometryCone]
      exact norm_ne_zero_iff.2 hz)
    refine poleFun_injective ?_
    rw [poleFun_poleProj h, poleFun_map, poleFun_poleProj hz, norm_isometryCone]
    exact congrArg (WithLp.toLp 2) (Prod.ext (map_smul i _ z.fst).symm rfl)

/-- The radial projection and the radial map of a map `S^V → S^W`. -/
theorem poleProj_poleRadialMap (f : C(OnePoint V, OnePoint W)) {z : WithLp 2 (V × ℝ)} (hz : z ≠ 0) :
    poleProj (poleRadialMap f z) = f (poleProj z) := by
  have h : poleRadialMap f z ≠ 0 := norm_ne_zero_iff.1 (by
    rw [RadialMap.norm_map]
    exact norm_ne_zero_iff.2 hz)
  refine poleFun_injective ?_
  rw [poleFun_poleProj h, ← poleRadialMap_poleFun, poleFun_poleProj hz, RadialMap.norm_map,
    RadialMap.map_smul _ (inv_nonneg.2 (norm_nonneg z))]

/-! ### Antipodal points -/

omit [FiniteDimensional ℝ V] in
/-- Antipodal points of the sphere: the antipode of `w ≠ 0` is `-|w|⁻² w`. -/
theorem eq_of_poleFun_eq_neg {w w' : V}
    (h : poleFun (w : OnePoint V) = -poleFun (w' : OnePoint V)) :
    w' ≠ 0 ∧ w = -((‖w'‖ ^ 2)⁻¹ • w') := by
  have h1 : (2 / (‖w‖ ^ 2 + 1)) • w = -((2 / (‖w'‖ ^ 2 + 1)) • w') := congrArg WithLp.fst h
  have h2 : (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = -((‖w'‖ ^ 2 - 1) / (‖w'‖ ^ 2 + 1)) :=
    congrArg WithLp.snd h
  have h3 : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have h4 : 0 < ‖w'‖ ^ 2 + 1 := by positivity
  have h5 : ‖w‖ ^ 2 * ‖w'‖ ^ 2 = 1 := by
    field_simp at h2
    nlinarith
  have h6 : ‖w'‖ ^ 2 ≠ 0 := right_ne_zero_of_mul (h5.trans_ne one_ne_zero)
  refine ⟨fun h0 ↦ h6 (by rw [h0, norm_zero, zero_pow two_ne_zero]), ?_⟩
  have h7 : w = ((‖w‖ ^ 2 + 1) / 2) • (2 / (‖w‖ ^ 2 + 1)) • w := by
    rw [smul_smul, div_mul_div_comm, mul_comm, div_self (by positivity), one_smul]
  rw [h7, h1, smul_neg, smul_smul]
  congr 2
  refine eq_inv_of_mul_eq_one_left ?_
  field_simp
  linear_combination h5

omit [FiniteDimensional ℝ V] in
/-- The antipode of `∞` is `0`. -/
theorem eq_zero_of_poleFun_eq_neg {w : V} (h : poleFun (w : OnePoint V) = -poleFun ∞) : w = 0 := by
  have h2 : (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = -1 := congrArg WithLp.snd h
  have h3 : 0 < ‖w‖ ^ 2 + 1 := by positivity
  rw [div_eq_iff h3.ne'] at h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

omit [FiniteDimensional ℝ V] in
/-- The point `∞` is not its own antipode. -/
theorem poleFun_infty_ne_neg : poleFun (∞ : OnePoint V) ≠ -poleFun ∞ := fun h ↦ by
  have h2 : (1 : ℝ) = -1 := congrArg WithLp.snd h
  norm_num at h2

/-- The point on the arc between two points of the sphere which are not antipodal. -/
def poleSegment (t : ℝ) (p q : OnePoint V) : OnePoint V :=
  poleProj ((1 - t) • poleFun p + t • poleFun q)

/-- The arc from `p` to `q` starts at `p`. -/
theorem poleSegment_zero (p q : OnePoint V) : poleSegment 0 p q = p := by
  rw [poleSegment, sub_zero, one_smul, zero_smul, add_zero, poleProj_poleFun]

/-- The arc from `p` to `q` ends at `q`. -/
theorem poleSegment_one (p q : OnePoint V) : poleSegment 1 p q = q := by
  rw [poleSegment, sub_self, one_smul, zero_smul, zero_add, poleProj_poleFun]

/-- The arcs are natural for linear isometries. -/
theorem poleSegment_map (i : V →ₗᵢ[ℝ] W) (t : ℝ) (p q : OnePoint V) :
    poleSegment t (OnePoint.map i p) (OnePoint.map i q) = OnePoint.map i (poleSegment t p q) := by
  rw [poleSegment, poleSegment, ← poleProj_isometryCone, poleFun_map, poleFun_map]
  refine congrArg poleProj (congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl))
  change (1 - t) • i (poleFun p).fst + t • i (poleFun q).fst =
    i ((1 - t) • (poleFun p).fst + t • (poleFun q).fst)
  rw [map_add, map_smul, map_smul]

omit [FiniteDimensional ℝ V] in
/-- The segment between two points of the unit sphere which are not antipodal does not contain `0`.
-/
theorem segment_ne_zero {p q : OnePoint V} (h : poleFun p ≠ -poleFun q) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (1 - t) • poleFun p + t • poleFun q ≠ 0 := fun h2 ↦ by
  have h3 : (1 - t) • poleFun p = -(t • poleFun q) := eq_neg_of_add_eq_zero_left h2
  have h4 := congrArg norm h3
  rw [norm_neg, norm_smul, norm_smul, norm_poleFun, norm_poleFun, mul_one, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0] at h4
  rw [h4, ← smul_neg] at h3
  exact h (smul_right_injective _ (by linarith : t ≠ 0) h3)

/-- Two continuous maps to the sphere which are nowhere antipodal are homotopic along the arcs. -/
theorem continuous_poleSegment {X : Type*} [TopologicalSpace X] {a b : X → OnePoint V}
    (ha : Continuous a) (hb : Continuous b) (h : ∀ x, poleFun (a x) ≠ -poleFun (b x)) :
    Continuous fun p : unitInterval × X ↦ poleSegment p.1 (a p.2) (b p.2) := by
  have h1 : Continuous fun p : unitInterval × X ↦ (1 - (p.1 : ℝ)) • poleFun (a p.2) +
      (p.1 : ℝ) • poleFun (b p.2) := by
    have ha' := continuous_poleFun.comp (ha.comp (continuous_snd (X := unitInterval)))
    have hb' := continuous_poleFun.comp (hb.comp (continuous_snd (X := unitInterval)))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul ha').add
      ((continuous_subtype_val.comp continuous_fst).smul hb')
  exact continuousOn_poleProj.comp_continuous h1 fun p ↦ segment_ne_zero (h p.2) p.1.2.1 p.1.2.2

end Projection

/-! ### The comparison map -/

section Comparison

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W]

/-- The point `(v, s)` for `(v, s + it) ∈ V ⊕ ℂ`. -/
def coneReal (x : WithLp 2 (V × ℂ)) : WithLp 2 (V × ℝ) := WithLp.toLp 2 (x.fst, x.snd.re)

omit [InnerProductSpace ℂ V] in
/-- The map `(v, s + it) ↦ (v, s)` is continuous. -/
theorem continuous_coneReal : Continuous (coneReal (V := V)) :=
  (WithLp.prod_continuous_toLp 2 V ℝ).comp ((continuous_fst.comp
    (WithLp.prod_continuous_ofLp 2 V ℂ)).prodMk (Complex.continuous_re.comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 V ℂ))))

omit [InnerProductSpace ℂ V] in
/-- The square of the norm of `(v, s + it)` is `|(v, s)|² + t²`. -/
theorem norm_sq_eq_coneReal (x : WithLp 2 (V × ℂ)) :
    ‖x‖ ^ 2 = ‖coneReal x‖ ^ 2 + x.snd.im ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm,
    Complex.normSq_apply]
  change _ = ‖x.fst‖ ^ 2 + ‖x.snd.re‖ ^ 2 + _
  rw [Real.norm_eq_abs, sq_abs]
  ring

open Classical in
/-- The second component `1/r - r + it ∈ S^ℂ` of the comparison map, with `r = |(v, s)|` and the
value `∞` for `r = 0`. -/
def capHeight (x : WithLp 2 (V × ℂ)) : OnePoint ℂ :=
  if coneReal x = 0 then ∞ else ((⟨‖coneReal x‖⁻¹ - ‖coneReal x‖, x.snd.im⟩ : ℂ) : OnePoint ℂ)

omit [InnerProductSpace ℂ V] in
/-- The second component of the comparison map is `∞` if `(v, s) = 0`. -/
theorem capHeight_of_eq {x : WithLp 2 (V × ℂ)} (hx : coneReal x = 0) : capHeight x = ∞ :=
  ite_eq_left hx

omit [InnerProductSpace ℂ V] in
/-- The second component of the comparison map is `1/r - r + it` if `(v, s) ≠ 0`. -/
theorem capHeight_of_ne {x : WithLp 2 (V × ℂ)} (hx : coneReal x ≠ 0) : capHeight x =
    ((⟨‖coneReal x‖⁻¹ - ‖coneReal x‖, x.snd.im⟩ : ℂ) : OnePoint ℂ) := ite_eq_right hx

omit [InnerProductSpace ℂ V] [InnerProductSpace ℂ W] in
/-- The second component depends only on `r` and `t`. -/
theorem capHeight_congr {x : WithLp 2 (V × ℂ)} {y : WithLp 2 (W × ℂ)}
    (h : ‖coneReal y‖ = ‖coneReal x‖) (h' : y.snd.im = x.snd.im) :
    capHeight y = capHeight x := by
  by_cases hx : coneReal x = 0
  · rw [capHeight_of_eq hx, capHeight_of_eq (norm_eq_zero.1 (h.trans (norm_eq_zero.2 hx)))]
  · rw [capHeight_of_ne hx, capHeight_of_ne fun hy ↦
      hx (norm_eq_zero.1 (h.symm.trans (norm_eq_zero.2 hy))), h, h']

omit [InnerProductSpace ℂ V] in
/-- If the second component of the comparison map at `x` is a finite value `w`, then
`|w|² = 1/r² + |x|² - 2`. -/
theorem norm_sq_capHeight {x : WithLp 2 (V × ℂ)} {w : ℂ} (h : capHeight x = (w : OnePoint ℂ)) :
    ‖w‖ ^ 2 = (‖coneReal x‖ ^ 2)⁻¹ + ‖x‖ ^ 2 - 2 := by
  by_cases hx : coneReal x = 0
  · rw [capHeight_of_eq hx] at h
    exact (OnePoint.infty_ne_coe w h).elim
  · rw [capHeight_of_ne hx] at h
    have h1 : ‖coneReal x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [← OnePoint.coe_injective h, norm_sq_eq_coneReal, Complex.sq_norm, Complex.normSq_apply]
    field_simp
    ring

variable [FiniteDimensional ℂ V] in
/-- The second component of the comparison map tends to `∞` at the point `∞`. -/
theorem tendsto_capHeight_infty : Tendsto (fun x : OnePoint (WithLp 2 (V × ℂ)) ↦
    (x.elim ∞ capHeight : OnePoint ℂ)) (𝓝 ∞) (𝓝 ∞) := by
  have : ProperSpace (WithLp 2 (V × ℂ)) := FiniteDimensional.proper ℂ _
  refine tendsto_onePoint_infty_of_norm fun R ↦ ?_
  have h1 : ((fun v : WithLp 2 (V × ℂ) ↦ (v : OnePoint (WithLp 2 (V × ℂ)))) ''
      closedBall 0 (R ^ 2 + 2))ᶜ ∈ 𝓝 (∞ : OnePoint (WithLp 2 (V × ℂ))) :=
    (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall,
      isCompact_closedBall 0 _⟩).mem_nhds OnePoint.infty_notMem_image_coe
  filter_upwards [h1] with y hy w hw
  cases y with
  | infty => exact (OnePoint.infty_ne_coe w hw).elim
  | coe x =>
    have h2 := norm_sq_capHeight (x := x) hw
    have h3 : R ^ 2 + 2 < ‖x‖ := lt_of_not_ge fun h ↦ hy ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩
    have h4 : 0 ≤ (‖coneReal x‖ ^ 2)⁻¹ := by positivity
    have h5 : R ^ 2 < ‖w‖ ^ 2 := by nlinarith [sq_nonneg R, sq_nonneg (‖x‖ - 1)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) h5

omit [InnerProductSpace ℂ V] in
/-- The second component of the comparison map tends to `∞` at the points with `(v, s) = 0`. -/
theorem tendsto_capHeight {x : WithLp 2 (V × ℂ)} (hx : coneReal x = 0) :
    Tendsto (capHeight (V := V)) (𝓝 x) (𝓝 ∞) := by
  refine tendsto_onePoint_infty_of_norm fun R ↦ ?_
  have h1 : Tendsto (fun y : WithLp 2 (V × ℂ) ↦ ‖coneReal y‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have h2 := (continuous_coneReal (V := V)).norm.tendsto x
    rw [hx, norm_zero] at h2
    simpa using h2.pow 2
  filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0 < (R ^ 2 + 2)⁻¹))] with y hy w hw
  have h2 := norm_sq_capHeight hw
  have h3 : 0 < ‖coneReal y‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h ↦ ?_) 2
    rw [capHeight_of_eq h] at hw
    exact OnePoint.infty_ne_coe w hw
  have h4 : R ^ 2 + 2 < (‖coneReal y‖ ^ 2)⁻¹ := (lt_inv_comm₀ (by positivity) h3).2 hy
  have h5 : R ^ 2 < ‖w‖ ^ 2 := by
    have := sq_nonneg ‖y‖
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) h5

variable (V) in
/-- The isomorphism of `V × ℂ` with the direct sum `V ⊕ ℂ` of inner product spaces. -/
def prodLp : (V × ℂ) ≃ₗ[ℂ] WithLp 2 (V × ℂ) := (WithLp.linearEquiv 2 ℂ (V × ℂ)).symm

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- **The comparison map** `κ_V : S^{V ⊕ ℂ} → S^{V ⊕ ℂ}`, which sends `(v, s + it)` to
`q(v, s) ∧ (1/r - r + it)`, where `r = |(v, s)|` and `q` is the radial projection to `S^V`. -/
def coneProjection (x : OnePoint (WithLp 2 (V × ℂ))) : OnePoint (WithLp 2 (V × ℂ)) :=
  x.elim ∞ fun x ↦ sphereAdd ((prodLp V).restrictScalars ℝ) (poleProj (coneReal x), capHeight x)

/-- The comparison map is continuous. -/
theorem continuous_coneProjection : Continuous (coneProjection (V := V)) := by
  have := FiniteDimensional.complexToReal V
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  cases x with
  | infty =>
    refine (tendsto_sphereAdd_infty ((prodLp V).restrictScalars ℝ)
      (fun x : OnePoint (WithLp 2 (V × ℂ)) ↦ x.elim ∞ fun x ↦ poleProj (coneReal x))
      tendsto_capHeight_infty).congr fun x ↦ ?_
    cases x <;> rfl
  | coe x =>
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := coneProjection)).1 ?_
    by_cases hx : coneReal x = 0
    · have h : coneProjection (x : OnePoint (WithLp 2 (V × ℂ))) = ∞ := by
        change sphereAdd _ (_, capHeight x) = _
        rw [capHeight_of_eq hx, sphereAdd_infty_right]
      change Tendsto _ _ (𝓝 (coneProjection (x : OnePoint (WithLp 2 (V × ℂ)))))
      rw [h]
      exact tendsto_sphereAdd_infty ((prodLp V).restrictScalars ℝ) _ (tendsto_capHeight hx)
    · have ho : {x : WithLp 2 (V × ℂ) | coneReal x ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage continuous_coneReal).mem_nhds hx
      refine (continuous_sphereAdd _).continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
      · exact (continuousOn_poleProj.continuousAt (isOpen_ne.mem_nhds hx)).comp
          continuous_coneReal.continuousAt
      · have h1 : ContinuousAt (fun y : WithLp 2 (V × ℂ) ↦
            ((⟨‖coneReal y‖⁻¹ - ‖coneReal y‖, y.snd.im⟩ : ℂ) : OnePoint ℂ)) x := by
          refine OnePoint.continuous_coe.continuousAt.comp ?_
          have h2 := continuous_coneReal.norm.continuousAt (x := x)
          have h3 : ContinuousAt (fun y : WithLp 2 (V × ℂ) ↦ y.snd.im) x :=
            (Complex.continuous_im.comp (continuous_snd.comp
              (WithLp.prod_continuous_ofLp 2 V ℂ))).continuousAt
          exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
            (((h2.inv₀ (norm_ne_zero_iff.2 hx)).sub h2).prodMk h3)
        refine h1.congr ?_
        filter_upwards [ho] with y hy
        exact (capHeight_of_ne hy).symm

/-- The comparison map is natural for linear isometries. -/
theorem coneProjection_isometry (i : V ≃ₗᵢ[ℂ] W) (x : OnePoint (WithLp 2 (V × ℂ))) :
    coneProjection (OnePoint.map (LinearIsometryEquiv.withLpProdCongr 2 i (.refl ℂ ℂ)) x) =
      OnePoint.map (LinearIsometryEquiv.withLpProdCongr 2 i (.refl ℂ ℂ)) (coneProjection x) := by
  have := FiniteDimensional.complexToReal V
  have := FiniteDimensional.complexToReal W
  cases x with
  | infty => rfl
  | coe x =>
    let i' : V →ₗᵢ[ℝ] W := ⟨i.toLinearEquiv.toLinearMap.restrictScalars ℝ, i.norm_map⟩
    let y : WithLp 2 (W × ℂ) := WithLp.toLp 2 (i x.fst, x.snd)
    have h1 : coneReal y = isometryCone i' (coneReal x) := rfl
    have h2 : capHeight y = capHeight x :=
      capHeight_congr ((congrArg norm h1).trans (norm_isometryCone i' (coneReal x))) rfl
    change sphereAdd _ (poleProj (coneReal y), capHeight y) =
      OnePoint.map _ (sphereAdd _ (poleProj (coneReal x), capHeight x))
    rw [h1, h2, poleProj_isometryCone]
    cases poleProj (coneReal x) with
    | infty => rfl
    | coe v => cases capHeight x <;> rfl

/-- **The comparison of the two suspensions**: `κ_W ∘ (suspMap f)⁺ = (f ∧ id) ∘ κ_V` for a pointed
map `f : S^V → S^W`. -/
theorem coneProjection_suspMap (f : C(OnePoint V, OnePoint W)) (hf : f ∞ = ∞)
    {k : OnePoint (WithLp 2 (V × ℂ)) → OnePoint (WithLp 2 (W × ℂ))}
    (hk : ∀ p, k (sphereAdd ((prodLp V).restrictScalars ℝ) p) =
      sphereAdd ((prodLp W).restrictScalars ℝ) (f p.1, p.2)) (x : OnePoint (WithLp 2 (V × ℂ))) :
    coneProjection (OnePoint.map (suspMap f) x) = k (coneProjection x) := by
  have := FiniteDimensional.complexToReal V
  have := FiniteDimensional.complexToReal W
  cases x with
  | infty =>
    have h := hk (∞, ∞)
    rw [hf] at h
    exact h.symm
  | coe x =>
    change sphereAdd _ (poleProj (coneReal (suspMap f x)), capHeight (suspMap f x)) =
      k (sphereAdd _ (poleProj (coneReal x), capHeight x))
    have h1 : coneReal (suspMap f x) = poleRadialMap f (coneReal x) := by
      rw [suspMap_apply]
      rfl
    have h4 : capHeight (suspMap f x) = capHeight x := capHeight_congr
      (by rw [h1, RadialMap.norm_map]) (by rw [suspMap_apply, WithLp.toLp_snd])
    rw [hk, h4]
    by_cases hx : coneReal x = 0
    · rw [capHeight_of_eq hx, sphereAdd_infty_right, sphereAdd_infty_right]
    · rw [h1, poleProj_poleRadialMap f hx]

/-! ### The homotopy to the identity -/

variable (V) in
/-- The point `(0, 1)` of `V ⊕ ℂ`. -/
def coneUnit : WithLp 2 (V × ℂ) := WithLp.toLp 2 (0, 1)

/-- The translation `x ↦ x + 1` of `S^{V ⊕ ℂ}`. -/
def poleShift (x : OnePoint (WithLp 2 (V × ℂ))) : OnePoint (WithLp 2 (V × ℂ)) :=
  OnePoint.map (· + coneUnit V) x

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- The translation of the sphere is continuous. -/
theorem continuous_poleShift : Continuous (poleShift (V := V)) :=
  (Homeomorph.addRight (coneUnit V)).onePointCongr.continuous

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- The vector `(0, 1)` has the norm `1`. -/
theorem norm_coneUnit : ‖coneUnit V‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : V)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1 ^ 2
  rw [norm_zero, norm_one]
  norm_num

omit [FiniteDimensional ℂ V] in
/-- The points `x + 1` and `x` of the sphere are not antipodal. -/
theorem poleFun_poleShift_ne (x : OnePoint (WithLp 2 (V × ℂ))) :
    poleFun (poleShift x) ≠ -poleFun x := by
  intro h
  cases x with
  | infty => exact poleFun_infty_ne_neg h
  | coe x =>
    obtain ⟨h0, h1⟩ := eq_of_poleFun_eq_neg (w := x + coneUnit V) (w' := x) h
    have h2 : (1 + (‖x‖ ^ 2)⁻¹) • x = -coneUnit V := by
      rw [add_smul, one_smul, ← neg_neg ((‖x‖ ^ 2)⁻¹ • x), ← h1]
      abel
    have h3 := congrArg norm h2
    have h4 : 0 < ‖x‖ := norm_pos_iff.2 h0
    rw [norm_neg, norm_coneUnit, norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    field_simp at h3
    nlinarith [sq_nonneg (‖x‖ - 1)]

/-- The points `κ_V(x)` and `x + 1` of the sphere are not antipodal. -/
theorem poleFun_coneProjection_ne (x : OnePoint (WithLp 2 (V × ℂ))) :
    poleFun (coneProjection x) ≠ -poleFun (poleShift x) := by
  have := FiniteDimensional.complexToReal V
  intro h
  cases x with
  | infty => exact poleFun_infty_ne_neg h
  | coe x =>
    change poleFun (sphereAdd _ (poleProj (coneReal x), capHeight x)) =
      -poleFun ((x + coneUnit V : WithLp 2 (V × ℂ)) : OnePoint (WithLp 2 (V × ℂ))) at h
    -- if `κ_V(x) = ∞`, then `x + 1 = 0`
    have key (h' : poleFun (∞ : OnePoint (WithLp 2 (V × ℂ))) =
        -poleFun ((x + coneUnit V : WithLp 2 (V × ℂ)) : OnePoint (WithLp 2 (V × ℂ)))) :
        x.snd.re = -1 := by
      have h1 := eq_zero_of_poleFun_eq_neg (neg_eq_iff_eq_neg.2 h').symm
      have h2 : x.snd + 1 = 0 := congrArg WithLp.snd h1
      have h3 := congrArg Complex.re h2
      rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h3
      linarith
    by_cases hx : coneReal x = 0
    · rw [capHeight_of_eq hx, sphereAdd_infty_right] at h
      have h1 : x.snd.re = 0 := congrArg WithLp.snd hx
      rw [key h] at h1
      norm_num at h1
    · have hr : 0 < ‖coneReal x‖ := norm_pos_iff.2 hx
      have h1 := poleFun_poleProj hx
      cases hp : poleProj (coneReal x) with
      | infty =>
        rw [hp] at h h1
        have h2 : (1 : ℝ) = ‖coneReal x‖⁻¹ * x.snd.re := congrArg WithLp.snd h1
        rw [key h] at h2
        have := inv_pos.2 hr
        linarith
      | coe w =>
        rw [hp] at h h1
        rw [capHeight_of_ne hx] at h
        obtain ⟨h0, h2⟩ := eq_of_poleFun_eq_neg h
        set r := ‖coneReal x‖
        set m := ‖x + coneUnit V‖ ^ 2 with hm
        have hm0 : 0 < m := pow_pos (norm_pos_iff.2 h0) 2
        -- the component in `V` vanishes
        have h3 : w = -(m⁻¹ • x.fst) := by
          have h4 : w = -(m⁻¹ • (x.fst + 0)) := congrArg WithLp.fst h2
          rwa [add_zero] at h4
        have h4 : (2 / (‖w‖ ^ 2 + 1)) • w = r⁻¹ • x.fst := congrArg WithLp.fst h1
        have h5 : x.fst = 0 := by
          rw [h3, smul_neg, smul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at h4
          exact (smul_eq_zero.1 h4).resolve_left (by positivity)
        rw [h5, smul_zero, neg_zero] at h3
        -- the component in `ℂ`
        have h6 : (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) = r⁻¹ * x.snd.re := congrArg WithLp.snd h1
        rw [h3, norm_zero] at h6
        have h7 : x.snd.re = -r := by
          field_simp at h6
          linarith
        have h8 : (⟨r⁻¹ - r, x.snd.im⟩ : ℂ) = -(m⁻¹ • (x.snd + 1)) := congrArg WithLp.snd h2
        have h9 : r⁻¹ - r = -(m⁻¹ * (x.snd.re + 1)) := by
          have h10 := congrArg Complex.re h8
          rw [Complex.neg_re, Complex.smul_re, Complex.add_re, Complex.one_re] at h10
          exact h10
        have h10 : x.snd.im = -(m⁻¹ * x.snd.im) := by
          have h11 := congrArg Complex.im h8
          rw [Complex.neg_im, Complex.smul_im, Complex.add_im, Complex.one_im, add_zero] at h11
          exact h11
        have h11 : x.snd.im = 0 := by
          have h12 : (1 + m⁻¹) * x.snd.im = 0 := by linarith
          exact (mul_eq_zero.1 h12).resolve_left (by positivity)
        have h12 : m = (1 - r) ^ 2 := by
          rw [hm, WithLp.prod_norm_sq_eq_of_L2]
          change ‖x.fst + 0‖ ^ 2 + ‖x.snd + 1‖ ^ 2 = _
          rw [h5, add_zero, norm_zero, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, h11, h7, Complex.one_re, Complex.one_im]
          ring
        have h13 : 1 - r ≠ 0 := fun h' ↦ by
          rw [h', zero_pow two_ne_zero] at h12
          exact hm0.ne' h12
        rw [h7, h12] at h9
        have h14 : (1 - r) ^ 2 * (1 + r) = -r := by
          field_simp at h9
          have h15 : (1 - r) * ((1 - r) ^ 2 * (1 + r) + r) = 0 := by linear_combination h9
          linarith [(mul_eq_zero.1 h15).resolve_left h13]
        have h15 : 0 ≤ (1 - r) ^ 2 * (1 + r) := by positivity
        linarith

end Comparison

end TopComb
