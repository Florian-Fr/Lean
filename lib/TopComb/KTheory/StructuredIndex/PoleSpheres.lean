module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Algebra.Ring.Action.Group

/-!
# Spheres with two poles

Let `E` be a real normed space. The unit sphere `TopComb.PoleSphere E` of `ℝ × E`, with the
involution `(s, x) ↦ (s, -x)`, is the unreduced suspension of the unit sphere of `E` with the
antipodal map. The poles `(1, 0)` and `(-1, 0)` are fixed points. The involution is written as an
action of the group `ℤˣ`.

* `TopComb.PoleSphere.joinMap`: an equivariant map from the product of the spheres for `E` and `V`
  to the sphere for `E × V`. It is constant on `(1, 0) × PoleSphere V`, and its restriction to
  `(-1, 0) × PoleSphere V` is the inclusion of the sphere for `V`.
* `TopComb.PoleSphere.onePointHomeomorph`: the sphere for `V` is the one-point compactification of
  `V`, by the stereographic projection.
-/

@[expose] public section

noncomputable section

open Topology Filter Metric

namespace TopComb

/-- The unit sphere of `ℝ × E`. -/
def PoleSphere (E : Type*) [NormedAddCommGroup E] : Type _ := {p : ℝ × E // ‖p‖ = 1}

namespace PoleSphere

section Basic

variable {E : Type*} [NormedAddCommGroup E]

instance : TopologicalSpace (PoleSphere E) := inferInstanceAs (TopologicalSpace {_p : ℝ × E // _})

instance : T2Space (PoleSphere E) := inferInstanceAs (T2Space {_p : ℝ × E // _})

/-- The coordinates of a point of the sphere. -/
def coords (p : PoleSphere E) : ℝ × E := p.1

theorem norm_coords (p : PoleSphere E) : ‖p.coords‖ = 1 := p.2

theorem continuous_coords : Continuous (coords : PoleSphere E → ℝ × E) := continuous_subtype_val

@[ext]
theorem ext {p q : PoleSphere E} (h : p.coords = q.coords) : p = q := Subtype.ext h

theorem coords_ne_zero (p : PoleSphere E) : p.coords ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [p.norm_coords]; exact one_ne_zero)

instance [NormedSpace ℝ E] [FiniteDimensional ℝ E] : CompactSpace (PoleSphere E) := by
  have : ProperSpace (ℝ × E) := FiniteDimensional.proper ℝ _
  have h : IsCompact {p : ℝ × E | ‖p‖ = 1} := by
    refine (isCompact_sphere (0 : ℝ × E) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const) fun p hp ↦ ?_
    exact mem_sphere_zero_iff_norm.2 hp
  exact isCompact_iff_compactSpace.1 h

variable (E) in
/-- The pole `(1, 0)`. -/
def plusPole : PoleSphere E := ⟨(1, 0), by simp [Prod.norm_def]⟩

variable (E) in
/-- The pole `(-1, 0)`. -/
def minusPole : PoleSphere E := ⟨(-1, 0), by simp [Prod.norm_def]⟩

theorem coords_plusPole : (plusPole E).coords = (1, 0) := rfl

theorem coords_minusPole : (minusPole E).coords = (-1, 0) := rfl

theorem norm_units_smul (g : ℤˣ) (x : E) : ‖g • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, norm_neg]

instance : MulAction ℤˣ (PoleSphere E) where
  smul g p := ⟨(p.coords.1, g • p.coords.2), by
    change max ‖p.coords.1‖ ‖g • p.coords.2‖ = 1
    rw [norm_units_smul]
    exact p.norm_coords⟩
  one_smul p := ext (Prod.ext rfl (one_smul _ _))
  mul_smul g h p := ext (Prod.ext rfl (mul_smul g h _))

theorem coords_smul (g : ℤˣ) (p : PoleSphere E) :
    (g • p).coords = (p.coords.1, g • p.coords.2) := rfl

theorem smul_plusPole (g : ℤˣ) : g • plusPole E = plusPole E := ext (Prod.ext rfl (smul_zero g))

theorem smul_minusPole (g : ℤˣ) : g • minusPole E = minusPole E := ext (Prod.ext rfl (smul_zero g))

theorem continuous_units_smul (g : ℤˣ) : Continuous fun x : E ↦ g • x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simpa only [one_smul] using continuous_id'
  · simpa only [Units.neg_smul, one_smul] using continuous_neg

instance : ContinuousConstSMul ℤˣ (PoleSphere E) where
  continuous_const_smul g := ((continuous_fst.comp continuous_coords).prodMk
    ((continuous_units_smul g).comp (continuous_snd.comp continuous_coords))).subtype_mk _

/-! ### Normalization -/

variable [NormedSpace ℝ E]

theorem units_smul_real_smul (g : ℤˣ) (r : ℝ) (x : E) : g • r • x = r • g • x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp only [one_smul]
  · simp only [Units.neg_smul, one_smul, smul_neg]

/-- The point of the sphere on the ray through a nonzero vector. -/
def normalize (p : ℝ × E) (hp : p ≠ 0) : PoleSphere E :=
  ⟨‖p‖⁻¹ • p, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]⟩

theorem coords_normalize {p : ℝ × E} (hp : p ≠ 0) : (normalize p hp).coords = ‖p‖⁻¹ • p := rfl

theorem normalize_coords (p : PoleSphere E) : normalize p.coords p.coords_ne_zero = p :=
  ext (by rw [coords_normalize, p.norm_coords, inv_one, one_smul])

theorem continuous_normalize {X : Type*} [TopologicalSpace X] {f : X → ℝ × E} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x ↦ normalize (f x) (h x) :=
  ((hf.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (h x)).smul hf).subtype_mk _

theorem normalize_congr {p q : ℝ × E} (h : p = q) (hp : p ≠ 0) :
    normalize p hp = normalize q (h ▸ hp) := by subst h; rfl

theorem smul_normalize (g : ℤˣ) {p : ℝ × E} (hp : p ≠ 0) (hq : (p.1, g • p.2) ≠ 0) :
    g • normalize p hp = normalize (p.1, g • p.2) hq := by
  have h : ‖(p.1, g • p.2)‖ = ‖p‖ := by
    rw [Prod.norm_def, Prod.norm_def, norm_units_smul]
  refine ext ?_
  rw [coords_smul, coords_normalize, coords_normalize, h]
  exact Prod.ext rfl (units_smul_real_smul g _ _)

theorem normalize_smul {c : ℝ} (hc : 0 < c) {p : ℝ × E} (hp : p ≠ 0) (hq : c • p ≠ 0) :
    normalize (c • p) hq = normalize p hp := by
  refine ext ?_
  rw [coords_normalize, coords_normalize, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

end Basic

/-! ### The map from a product of two spheres -/

section Join

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The inclusion of the sphere for `V` into the sphere for `E × V`. -/
def inclRight (E : Type*) [NormedAddCommGroup E] (q : PoleSphere V) : PoleSphere (E × V) :=
  ⟨(q.coords.1, 0, q.coords.2), by
    have h := q.norm_coords
    rw [Prod.norm_def] at h ⊢
    rw [← h]
    simp [Prod.norm_def]⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem coords_inclRight (q : PoleSphere V) :
    (inclRight E q).coords = (q.coords.1, 0, q.coords.2) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem continuous_inclRight : Continuous (inclRight E : PoleSphere V → _) :=
  ((continuous_fst.comp continuous_coords).prodMk (continuous_const.prodMk
    (continuous_snd.comp continuous_coords))).subtype_mk _

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem smul_inclRight (g : ℤˣ) (q : PoleSphere V) : inclRight E (g • q) = g • inclRight E q :=
  ext (Prod.ext rfl (Prod.ext (smul_zero g).symm rfl))

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem inclRight_plusPole : inclRight E (plusPole V) = plusPole (E × V) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem inclRight_minusPole : inclRight E (minusPole V) = minusPole (E × V) := rfl

/-- The vector `((1 - a) + a u, x, a y)` for `(s, x)`, `(u, y)` and `a = (1 - s) / 2`. -/
def joinVec (p : PoleSphere E) (q : PoleSphere V) : ℝ × E × V :=
  ((1 + p.coords.1) / 2 + (1 - p.coords.1) / 2 * q.coords.1, p.coords.2,
    ((1 - p.coords.1) / 2) • q.coords.2)

omit [NormedSpace ℝ E] in
theorem fst_eq_of_snd_eq_zero {p : PoleSphere E} (h : p.coords.2 = 0) :
    p = plusPole E ∨ p = minusPole E := by
  have h1 := p.norm_coords
  rw [Prod.norm_def, h, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs] at h1
  rcases (abs_eq zero_le_one).1 h1 with h2 | h2
  · exact .inl (ext (Prod.ext h2 h))
  · exact .inr (ext (Prod.ext h2 h))

omit [NormedSpace ℝ E] in
theorem joinVec_plusPole (q : PoleSphere V) : joinVec (plusPole E) q = (1, 0) := by
  simp only [joinVec, coords_plusPole]
  norm_num

omit [NormedSpace ℝ E] in
theorem joinVec_minusPole (q : PoleSphere V) :
    joinVec (minusPole E) q = (inclRight E q).coords := by
  simp only [joinVec, coords_minusPole, coords_inclRight]
  norm_num

omit [NormedSpace ℝ E] in
theorem joinVec_ne_zero (p : PoleSphere E) (q : PoleSphere V) : joinVec p q ≠ 0 := by
  intro h
  rcases fst_eq_of_snd_eq_zero (p := p) (congrArg (fun v ↦ v.2.1) h) with rfl | rfl
  · rw [joinVec_plusPole] at h
    exact one_ne_zero (congrArg Prod.fst h)
  · rw [joinVec_minusPole] at h
    exact coords_ne_zero _ h

/-- **The map from a product of two spheres** to the sphere for the sum of the spaces. -/
def joinMap (p : PoleSphere E) (q : PoleSphere V) : PoleSphere (E × V) :=
  normalize (joinVec p q) (joinVec_ne_zero p q)

theorem continuous_joinMap : Continuous fun z : PoleSphere E × PoleSphere V ↦ joinMap z.1 z.2 := by
  have h1 : Continuous fun z : PoleSphere E × PoleSphere V ↦ z.1.coords :=
    continuous_coords.comp continuous_fst
  have h2 : Continuous fun z : PoleSphere E × PoleSphere V ↦ z.2.coords :=
    continuous_coords.comp continuous_snd
  refine continuous_normalize (f := fun z : PoleSphere E × PoleSphere V ↦ joinVec z.1 z.2) ?_ _
  unfold joinVec
  fun_prop

theorem smul_joinMap (g : ℤˣ) (p : PoleSphere E) (q : PoleSphere V) :
    joinMap (g • p) (g • q) = g • joinMap p q := by
  have h : joinVec (g • p) (g • q) = ((joinVec p q).1, g • (joinVec p q).2) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (units_smul_real_smul g _ _).symm
  rw [joinMap, joinMap, smul_normalize g _ (h ▸ joinVec_ne_zero _ _)]
  exact normalize_congr h _

theorem joinMap_plusPole (q : PoleSphere V) : joinMap (plusPole E) q = plusPole (E × V) :=
  (normalize_congr (joinVec_plusPole q) _).trans (normalize_coords (plusPole (E × V)))

theorem joinMap_minusPole (q : PoleSphere V) : joinMap (minusPole E) q = inclRight E q :=
  (normalize_congr (joinVec_minusPole q) _).trans (normalize_coords _)

end Join

/-! ### The stereographic projection -/

section Stereographic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector `(‖v‖² - 1, 2 v)`. -/
def stereoVec (v : V) : ℝ × V := (‖v‖ ^ 2 - 1, (2 : ℝ) • v)

theorem stereoVec_ne_zero (v : V) : stereoVec v ≠ 0 := by
  intro h
  have h1 : (2 : ℝ) • v = 0 := congrArg Prod.snd h
  have h2 : ‖v‖ ^ 2 - 1 = 0 := congrArg Prod.fst h
  rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero, norm_zero] at h2
  norm_num at h2

/-- The inverse of the stereographic projection, on the one-point compactification. -/
def ofOnePoint : OnePoint V → PoleSphere V
  | OnePoint.infty => plusPole V
  | OnePoint.some v => normalize (stereoVec v) (stereoVec_ne_zero v)

theorem ofOnePoint_infty : ofOnePoint (OnePoint.infty : OnePoint V) = plusPole V := rfl

theorem ofOnePoint_coe (v : V) :
    ofOnePoint (v : OnePoint V) = normalize (stereoVec v) (stereoVec_ne_zero v) := rfl

/-- The function `√(u² + ‖y‖²)`. -/
def radius (p : ℝ × V) : ℝ := √(p.1 ^ 2 + ‖p.2‖ ^ 2)

theorem radius_smul {c : ℝ} (hc : 0 ≤ c) (p : ℝ × V) : radius (c • p) = c * radius p := by
  have h : (c • p).1 ^ 2 + ‖(c • p).2‖ ^ 2 = c ^ 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, Real.norm_of_nonneg hc]
    ring
  rw [radius, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, radius]

theorem radius_stereoVec (v : V) : radius (stereoVec v) = ‖v‖ ^ 2 + 1 := by
  have h : (stereoVec v).1 ^ 2 + ‖(stereoVec v).2‖ ^ 2 = (‖v‖ ^ 2 + 1) ^ 2 := by
    rw [stereoVec, norm_smul, Real.norm_of_nonneg zero_le_two]
    ring
  rw [radius, h, Real.sqrt_sq (by positivity)]

omit [NormedSpace ℝ V] in
theorem continuous_radius : Continuous (radius : ℝ × V → ℝ) := by
  unfold radius
  fun_prop

/-- The stereographic projection `y / (√(u² + ‖y‖²) - u)`. -/
def stereo (p : ℝ × V) : V := (radius p - p.1)⁻¹ • p.2

theorem stereo_smul {c : ℝ} (hc : 0 < c) (p : ℝ × V) : stereo (c • p) = stereo p := by
  have h : c * radius p - c * p.1 = c * (radius p - p.1) := by ring
  rw [stereo, radius_smul hc.le, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, stereo]

theorem stereo_stereoVec (v : V) : stereo (stereoVec v) = v := by
  rw [stereo, radius_stereoVec, stereoVec, smul_smul]
  have h : ‖v‖ ^ 2 + 1 - (‖v‖ ^ 2 - 1) = 2 := by ring
  rw [h, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [NormedSpace ℝ V] in
theorem abs_fst_le_radius (p : ℝ × V) : |p.1| ≤ radius p :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

omit [NormedSpace ℝ V] in
theorem fst_lt_radius {p : ℝ × V} (h : p.2 ≠ 0) : p.1 < radius p := by
  refine (le_abs_self _).trans_lt ?_
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [sq_abs]
  exact lt_add_of_pos_right _ (by positivity)

theorem stereoVec_stereo {p : ℝ × V} (h : p.1 < radius p) :
    stereoVec (stereo p) = (2 / (radius p - p.1)) • p := by
  have h1 : 0 < radius p - p.1 := sub_pos.2 h
  have h2 : radius p ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  refine Prod.ext ?_ ?_
  · change ‖(radius p - p.1)⁻¹ • p.2‖ ^ 2 - 1 = 2 / (radius p - p.1) * p.1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, mul_pow]
    have h3 : ‖p.2‖ ^ 2 = (radius p - p.1) * (radius p + p.1) := by linear_combination -h2
    rw [h3]
    field_simp
    ring
  · change (2 : ℝ) • (radius p - p.1)⁻¹ • p.2 = (2 / (radius p - p.1)) • p.2
    rw [smul_smul, div_eq_mul_inv]

theorem bijective_ofOnePoint : Function.Bijective (ofOnePoint : OnePoint V → PoleSphere V) := by
  have key (v : V) : stereo (ofOnePoint (v : OnePoint V)).coords = v := by
    rw [ofOnePoint_coe, coords_normalize,
      stereo_smul (inv_pos.2 (norm_pos_iff.2 (stereoVec_ne_zero v))), stereo_stereoVec]
  have hr (v : V) : ofOnePoint (v : OnePoint V) ≠ plusPole V := by
    intro h
    have h1 := congrArg (fun q ↦ radius q.coords - q.coords.1) h
    have h3 : 0 < ‖stereoVec v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (stereoVec_ne_zero v))
    have h2 : radius (plusPole V).coords - (plusPole V).coords.1 = 0 := by
      simp [radius, coords_plusPole]
    have h4 : radius (ofOnePoint (v : OnePoint V)).coords - (ofOnePoint (v : OnePoint V)).coords.1 =
        ‖stereoVec v‖⁻¹ * 2 := by
      rw [ofOnePoint_coe, coords_normalize, radius_smul h3.le, radius_stereoVec]
      change _ - ‖stereoVec v‖⁻¹ * (‖v‖ ^ 2 - 1) = _
      ring
    have h5 : ‖stereoVec v‖⁻¹ * 2 = 0 := h4.symm.trans (h1.trans h2)
    exact (mul_pos h3 two_pos).ne' h5
  constructor
  · intro a b h
    induction a using OnePoint.rec with
    | infty => induction b using OnePoint.rec with
      | infty => rfl
      | coe b => exact absurd h.symm (hr b)
    | coe a => induction b using OnePoint.rec with
      | infty => exact absurd h (hr a)
      | coe b => rw [← key a, h, key b]
  · intro q
    by_cases hq : q = plusPole V
    · exact ⟨OnePoint.infty, hq.symm⟩
    have h1 : q.coords.1 < radius q.coords := by
      by_cases h2 : q.coords.2 = 0
      · have h3 := (fst_eq_of_snd_eq_zero h2).resolve_left hq
        subst h3
        simp [radius, coords_minusPole]
      · exact fst_lt_radius h2
    refine ⟨(stereo q.coords : V), ?_⟩
    have h2 : 0 < 2 / (radius q.coords - q.coords.1) := div_pos two_pos (sub_pos.2 h1)
    rw [ofOnePoint_coe]
    refine (normalize_congr (stereoVec_stereo h1) _).trans ?_
    exact (normalize_smul h2 q.coords_ne_zero _).trans q.normalize_coords

theorem continuous_ofOnePoint [ProperSpace V] :
    Continuous (ofOnePoint : OnePoint V → PoleSphere V) := by
  have hc : Continuous fun v : V ↦ ofOnePoint (v : OnePoint V) := by
    refine continuous_normalize (f := stereoVec) ?_ stereoVec_ne_zero
    unfold stereoVec
    fun_prop
  refine (OnePoint.continuous_iff _).2 ⟨?_, hc⟩
  rw [coclosedCompact_eq_cocompact]
  refine tendsto_subtype_rng.2 ?_
  let f (v : V) : ℝ × V := (1 - (‖v‖ ^ 2)⁻¹, (2 * (‖v‖ ^ 2)⁻¹) • v)
  have h1 : Tendsto (fun v : V ↦ ‖v‖⁻¹) (cocompact V) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have h2 : Tendsto f (cocompact V) (𝓝 (1, 0)) := by
    refine Tendsto.prodMk_nhds ?_ (squeeze_zero_norm' (a := fun v ↦ 2 * ‖v‖⁻¹) ?_ ?_)
    · have h3 := (h1.pow 2).const_sub 1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_pow] at h3
      exact h3
    · refine .of_forall fun v ↦ le_of_eq ?_
      rw [norm_smul, norm_mul, norm_inv, norm_pow, norm_norm, Real.norm_of_nonneg zero_le_two]
      by_cases hv : ‖v‖ = 0
      · rw [hv]
        simp
      · field_simp
    · simpa only [mul_zero] using h1.const_mul 2
  have h3 : Tendsto (fun v ↦ ‖f v‖⁻¹ • f v) (cocompact V) (𝓝 (1, 0)) := by
    have h4 : ‖((1, 0) : ℝ × V)‖ = 1 := norm_coords (plusPole V)
    have h5 := (h2.norm.inv₀ (by rw [h4]; exact one_ne_zero)).smul h2
    rwa [h4, inv_one, one_smul] at h5
  refine h3.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with v hv
  have h4 : f v = (‖v‖ ^ 2)⁻¹ • stereoVec v := by
    refine Prod.ext ?_ ?_
    · change 1 - (‖v‖ ^ 2)⁻¹ = (‖v‖ ^ 2)⁻¹ * (‖v‖ ^ 2 - 1)
      field_simp
    · change (2 * (‖v‖ ^ 2)⁻¹) • v = (‖v‖ ^ 2)⁻¹ • (2 : ℝ) • v
      rw [smul_smul, mul_comm]
  have h5 : 0 < (‖v‖ ^ 2)⁻¹ := by positivity
  have h6 : f v ≠ 0 := by
    rw [h4]
    exact smul_ne_zero h5.ne' (stereoVec_ne_zero v)
  exact congrArg coords ((normalize_congr h4 h6).trans (normalize_smul h5 (stereoVec_ne_zero v) _))

variable [ProperSpace V]

variable (V) in
/-- **The stereographic projection**: the sphere `PoleSphere V` is the one-point compactification of
`V`. The point at infinity corresponds to the pole `(1, 0)`, and the origin to `(-1, 0)`. -/
def onePointHomeomorph : OnePoint V ≃ₜ PoleSphere V :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_ofOnePoint)
    continuous_ofOnePoint

theorem onePointHomeomorph_infty : onePointHomeomorph V OnePoint.infty = plusPole V := rfl

theorem onePointHomeomorph_zero : onePointHomeomorph V ((0 : V) : OnePoint V) = minusPole V := by
  have h : stereoVec (0 : V) = (minusPole V).coords := by
    simp [stereoVec, coords_minusPole]
  exact (normalize_congr h (stereoVec_ne_zero 0)).trans (normalize_coords _)

omit [ProperSpace V] in
theorem stereoVec_smul (g : ℤˣ) (v : V) :
    stereoVec (g • v) = ((stereoVec v).1, g • (stereoVec v).2) := by
  refine Prod.ext ?_ (units_smul_real_smul g 2 v).symm
  change ‖g • v‖ ^ 2 - 1 = ‖v‖ ^ 2 - 1
  rw [norm_units_smul]

/-- The stereographic projection is equivariant. -/
theorem onePointHomeomorph_coe_smul (g : ℤˣ) (v : V) :
    onePointHomeomorph V ((g • v : V) : OnePoint V) =
      g • onePointHomeomorph V (v : OnePoint V) := by
  have h := stereoVec_smul g v
  refine Eq.trans ?_ (smul_normalize g (stereoVec_ne_zero v)
    (h ▸ stereoVec_ne_zero (g • v))).symm
  exact normalize_congr h (stereoVec_ne_zero (g • v))

end Stereographic

end PoleSphere

end TopComb
