module

public import TopComb.BrieskornFibres.SmoothStructure
public import TopComb.TransformationGroups.BrieskornPages.BrieskornCoordinates

@[expose] public section

/-!
# Weighted scaling and the Brieskorn fibre

Let `f(u) = ∑ uᵢ^{aᵢ}` and `c · u = (c^{1/aᵢ} uᵢ)`, so `f(c · u) = c f(u)`. Every point `u ≠ 0` with
`f(u) ≥ 0` has a unique multiple `c · u`, `c > 0`, in the compact fibre
`V = {f(x) = 1 - |x|^{2m}, |x| ≤ 1}` (`TopComb.BrieskornFibres.toFibre`). The function `c` is
continuous. This gives the homotopy equivalence of `V` with the set
`P = {u ≠ 0 | f(u) ∈ [0, ∞)}` (`TopComb.BrieskornFibres.fibreEquivPosSet`).
-/

noncomputable section

open Set Function Topology Filter ContinuousMap

open scoped unitInterval

namespace TopComb.BrieskornFibres

open Brieskorn

variable {ι : Type} [Fintype ι] (a : ι → ℕ) [ha : ∀ i, NeZero (a i)]

/-- **The weighted cone** of `f(u) = ∑ uᵢ^{aᵢ}`. -/
abbrev cone : WeightedCone (EuclideanSpace ℂ ι) :=
  WeightedCone.brieskorn a fun _ => Nat.one_le_iff_ne_zero.2 (NeZero.ne _)

variable {a}

theorem cone_scale_apply (c : ℝ) (u : EuclideanSpace ℂ ι) (i : ι) :
    (cone a).scale c u i = ((c ^ ((a i : ℝ)⁻¹) : ℝ) : ℂ) * u i := rfl

theorem norm_sq_scale (c : ℝ) (u : EuclideanSpace ℂ ι) :
    ‖(cone a).scale c u‖ ^ 2 = ∑ i, (c ^ ((a i : ℝ)⁻¹)) ^ 2 * ‖u i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cone_scale_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem norm_sq_scale_le {c d : ℝ} (hc : 0 ≤ c) (h : c ≤ d) (u : EuclideanSpace ℂ ι) :
    ‖(cone a).scale c u‖ ^ 2 ≤ ‖(cone a).scale d u‖ ^ 2 := by
  rw [norm_sq_scale, norm_sq_scale]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (Real.rpow_nonneg hc _)
    (Real.rpow_le_rpow hc h (inv_nonneg.2 (Nat.cast_nonneg _))) 2

theorem norm_sq_scale_lt {c d : ℝ} (hc : 0 ≤ c) (h : c < d) {u : EuclideanSpace ℂ ι}
    (hu : u ≠ 0) : ‖(cone a).scale c u‖ ^ 2 < ‖(cone a).scale d u‖ ^ 2 := by
  obtain ⟨j, hj⟩ := exists_ne_zero_apply hu
  rw [norm_sq_scale, norm_sq_scale]
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right ?_ (pow_pos (norm_pos_iff.2 hj) 2)⟩
  · exact pow_le_pow_left₀ (Real.rpow_nonneg hc _)
      (Real.rpow_le_rpow hc h.le (inv_nonneg.2 (Nat.cast_nonneg _))) 2
  · exact pow_lt_pow_left₀ (Real.rpow_lt_rpow hc h
      (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))))) (Real.rpow_nonneg hc _)
      two_ne_zero

theorem scale_scale {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (u : EuclideanSpace ℂ ι) :
    (cone a).scale c ((cone a).scale d u) = (cone a).scale (c * d) u := by
  ext i
  rw [cone_scale_apply, cone_scale_apply, cone_scale_apply, Real.mul_rpow hc hd,
    Complex.ofReal_mul, mul_assoc]

/-! ### The time at which `c · u` meets the fibre -/

variable (a) in
/-- The function `c ↦ c f(u) + |c · u|^{2m}`. -/
def level (c : ℝ) (u : EuclideanSpace ℂ ι) : ℝ :=
  c * (poly a u).re + (‖(cone a).scale c u‖ ^ 2) ^ topExp a

theorem continuous_level : Continuous fun p : ℝ × EuclideanSpace ℂ ι => level a p.1 p.2 :=
  (continuous_fst.mul (Complex.continuous_re.comp (continuous_poly.comp continuous_snd))).add
    (((cone a).continuous_scale.norm.pow 2).pow _)

theorem level_lt {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) {c d : ℝ} (hc : 0 ≤ c)
    (h : c < d) : level a c u < level a d u :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h.le hu.2.2)
    (pow_lt_pow_left₀ (norm_sq_scale_lt hc h hu.1) (sq_nonneg _) topExp_pos.ne')

theorem level_le {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) {c d : ℝ} (hc : 0 ≤ c)
    (h : c ≤ d) : level a c u ≤ level a d u := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (level_lt hu hc h).le

theorem exists_level_eq_one {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) :
    ∃ c, 0 < c ∧ level a c u = 1 := by
  obtain ⟨j, hj⟩ := exists_ne_zero_apply hu.1
  have hj' : 0 < ‖u j‖ := norm_pos_iff.2 hj
  let d : ℝ := (‖u j‖⁻¹) ^ a j
  have hd : 0 < d := pow_pos (inv_pos.2 hj') _
  have h0 : level a 0 u = 0 := by
    rw [level, (cone a).scale_zero]
    change 0 * _ + (‖(0 : EuclideanSpace ℂ ι)‖ ^ 2) ^ _ = (0 : ℝ)
    rw [norm_zero, zero_pow two_ne_zero, zero_pow topExp_pos.ne', zero_mul, add_zero]
  have h1 : 1 ≤ level a d u := by
    have h2 : 1 ≤ ‖(cone a).scale d u‖ ^ 2 := by
      rw [norm_sq_scale]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => (d ^ ((a i : ℝ)⁻¹)) ^ 2 * ‖u i‖ ^ 2)
        (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
      change 1 = (((‖u j‖⁻¹) ^ a j) ^ ((a j : ℝ)⁻¹)) ^ 2 * ‖u j‖ ^ 2
      rw [Real.pow_rpow_inv_natCast (inv_pos.2 hj').le (NeZero.ne _), ← mul_pow,
        inv_mul_cancel₀ hj'.ne', one_pow]
    exact le_add_of_nonneg_of_le (mul_nonneg hd.le hu.2.2) (one_le_pow₀ h2)
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc hd.le
    ((continuous_level.comp (.prodMk_left u)).continuousOn (s := Icc 0 d))
    ⟨h0.trans_le zero_le_one, h1⟩
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, hc'⟩
  rintro rfl
  exact zero_ne_one (h0.symm.trans hc')

open Classical in
variable (a) in
/-- **The time** `c > 0` with `c f(u) + |c · u|^{2m} = 1`, for `u ≠ 0`, `f(u) ≥ 0`. -/
def time (u : EuclideanSpace ℂ ι) : ℝ :=
  if h : u ∈ (cone a).posSet then (exists_level_eq_one h).choose else 1

theorem time_spec {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) :
    0 < time a u ∧ level a (time a u) u = 1 := by
  rw [time, dite_eq_left hu]
  exact (exists_level_eq_one hu).choose_spec

theorem time_eq {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) {c : ℝ} (hc : 0 < c)
    (h : level a c u = 1) : time a u = c := by
  obtain ⟨h₁, h₂⟩ := time_spec hu
  rcases lt_trichotomy (time a u) c with h' | h' | h'
  · exact absurd (h₂.trans h.symm) (level_lt hu h₁.le h').ne
  · exact h'
  · exact absurd (h.trans h₂.symm) (level_lt hu hc.le h').ne

/-- **The time is continuous.** -/
theorem continuous_time : Continuous fun u : ↥(cone a).posSet => time a u.1 := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  obtain ⟨hp, hn⟩ := time_spec u.2
  have hl (c : ℝ) : Continuous fun v : ↥(cone a).posSet => level a c v.1 :=
    continuous_level.comp (continuous_const.prodMk continuous_subtype_val)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases le_or_gt b 0 with hb0 | hb0
    · exact .of_forall fun v => hb0.trans_lt (time_spec v.2).1
    · have h1 : level a b u.1 < 1 := hn ▸ level_lt u.2 hb0.le hb
      filter_upwards [(hl b).continuousAt.eventually (gt_mem_nhds h1)] with v hv
      by_contra! hle
      exact absurd ((level_le v.2 (time_spec v.2).1.le hle).trans_lt hv)
        (by rw [(time_spec v.2).2]; exact lt_irrefl 1)
  · have h1 : 1 < level a b u.1 := hn ▸ level_lt u.2 hp.le hb
    filter_upwards [(hl b).continuousAt.eventually (lt_mem_nhds h1)] with v hv
    by_contra! hle
    exact absurd (hv.trans_le (level_le v.2 (hp.trans hb).le hle))
      (by rw [(time_spec v.2).2]; exact lt_irrefl 1)

/-! ### The fibre and the set `P` -/

theorem poly_scale {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℂ ι) :
    poly a ((cone a).scale c u) = c * poly a u := (cone a).f_scale hc u

theorem mem_openFibre_iff_level {u : EuclideanSpace ℂ ι} (hu : (poly a u).im = 0) :
    u ∈ openFibre a ↔ level a 1 u = 1 := by
  have h : level a 1 u = (poly a u).re + (‖u‖ ^ 2) ^ topExp a := by
    rw [level, (cone a).scale_one, one_mul]
  rw [mem_openFibre, h]
  constructor
  · intro h
    rw [h, Complex.ofReal_re, sub_add_cancel]
  · intro h
    exact Complex.ext (by rw [Complex.ofReal_re]; linarith) (by rw [hu, Complex.ofReal_im])

omit [∀ i, NeZero (a i)] in
theorem Fibre.zero_le_re (x : Fibre a) : 0 ≤ (poly a x.val).re := by
  rw [x.poly_eq, Complex.ofReal_re]
  exact sub_nonneg.2 (pow_le_one₀ (sq_nonneg _) x.norm_sq_le)

omit [∀ i, NeZero (a i)] in
theorem Fibre.im_eq_zero (x : Fibre a) : (poly a x.val).im = 0 := by
  rw [x.poly_eq, Complex.ofReal_im]

theorem Fibre.mem_posSet (x : Fibre a) : x.val ∈ (cone a).posSet :=
  ⟨ne_zero_of_mem_openFibre (fun i => NeZero.ne (a i)) x.1.2, x.im_eq_zero, x.zero_le_re⟩

/-- The inclusion of the fibre in `P`. -/
def fibreIncl : C(Fibre a, ↥(cone a).posSet) where
  toFun x := ⟨x.val, x.mem_posSet⟩
  continuous_toFun := Fibre.continuous_val.subtype_mk _

theorem scale_mem_posSet {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℂ ι}
    (hu : u ∈ (cone a).posSet) : (cone a).scale c u ∈ (cone a).posSet := by
  refine ⟨(cone a).scale_ne hc hu.1, ?_, ?_⟩
  · rw [(cone a).f_scale hc.le, Complex.im_ofReal_mul, hu.2.1, mul_zero]
  · rw [(cone a).f_scale hc.le, Complex.re_ofReal_mul]
    exact mul_nonneg hc.le hu.2.2

theorem scale_time_mem {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) :
    (cone a).scale (time a u) u ∈ openFibre a := by
  obtain ⟨h₁, h₂⟩ := time_spec hu
  refine (mem_openFibre_iff_level (scale_mem_posSet h₁ hu).2.1).2 ?_
  rw [level, (cone a).scale_one, one_mul, poly_scale h₁.le, Complex.re_ofReal_mul]
  exact h₂

theorem norm_sq_scale_time_le {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) :
    ‖(cone a).scale (time a u) u‖ ^ 2 ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := time_spec hu
  refine (pow_le_one_iff_of_nonneg (sq_nonneg _) (topExp_pos (a := a)).ne').1 ?_
  rw [← h₂, level]
  exact le_add_of_nonneg_left (mul_nonneg h₁.le hu.2.2)

/-- **The projection of `P` to the fibre**, `u ↦ c · u`. -/
def toFibre : C(↥(cone a).posSet, Fibre a) where
  toFun u := Fibre.mk _ (scale_time_mem u.2) (norm_sq_scale_time_le u.2)
  continuous_toFun := Fibre.isEmbedding_val.continuous_iff.2
    ((cone a).continuous_scale.comp (continuous_time.prodMk continuous_subtype_val))

theorem val_toFibre (u : ↥(cone a).posSet) :
    (toFibre u).val = (cone a).scale (time a u.1) u.1 := rfl

theorem time_val (x : Fibre a) : time a x.val = 1 :=
  time_eq x.mem_posSet one_pos ((mem_openFibre_iff_level x.im_eq_zero).1 x.1.2)

theorem toFibre_fibreIncl (x : Fibre a) : toFibre (fibreIncl x) = x := by
  refine Fibre.ext ?_
  rw [val_toFibre]
  change (cone a).scale (time a x.val) x.val = x.val
  rw [time_val, (cone a).scale_one]

theorem time_scale {u : EuclideanSpace ℂ ι} (hu : u ∈ (cone a).posSet) {c : ℝ} (hc : 0 < c) :
    time a ((cone a).scale c u) = time a u / c := by
  obtain ⟨h₁, h₂⟩ := time_spec hu
  refine time_eq (scale_mem_posSet hc hu) (div_pos h₁ hc) ?_
  rw [← h₂, level, level, scale_scale (div_pos h₁ hc).le hc.le, div_mul_cancel₀ _ hc.ne',
    poly_scale hc.le, Complex.re_ofReal_mul, ← mul_assoc, div_mul_cancel₀ _ hc.ne']

theorem toFibre_scale (u : ↥(cone a).posSet) {c : ℝ} (hc : 0 < c) :
    toFibre ⟨(cone a).scale c u.1, scale_mem_posSet hc u.2⟩ = toFibre u := by
  refine Fibre.ext ?_
  rw [val_toFibre, val_toFibre]
  change (cone a).scale (time a ((cone a).scale c u.1)) ((cone a).scale c u.1) = _
  rw [time_scale u.2 hc, scale_scale (div_pos (time_spec u.2).1 hc).le hc.le,
    div_mul_cancel₀ _ hc.ne']

theorem convex_time_pos (s : I) {c : ℝ} (hc : 0 < c) : 0 < (1 - (s : ℝ)) * c + s := by
  rcases s.2.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_mul, add_zero]
    exact hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) hc.le) h

/-- The homotopy from the projection to the fibre to the identity of `P`. -/
def scalingHomotopy : (fibreIncl.comp toFibre).Homotopy (ContinuousMap.id ↥(cone a).posSet) where
  toFun p := ⟨(cone a).scale ((1 - (p.1 : ℝ)) * time a p.2.1 + p.1) p.2.1,
    scale_mem_posSet (convex_time_pos p.1 (time_spec p.2.2).1) p.2.2⟩
  continuous_toFun := by
    have h : Continuous fun p : I × ↥(cone a).posSet => time a p.2.1 :=
      continuous_time.comp continuous_snd
    exact ((cone a).continuous_scale.comp (.prodMk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h).add
        (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left u := Subtype.ext (by
    change (cone a).scale ((1 - ((0 : I) : ℝ)) * _ + ((0 : I) : ℝ)) u.1 = _
    rw [Icc.coe_zero, sub_zero, one_mul, add_zero]
    rfl)
  map_one_left u := Subtype.ext (by
    change (cone a).scale ((1 - ((1 : I) : ℝ)) * _ + ((1 : I) : ℝ)) u.1 = u.1
    rw [Icc.coe_one, sub_self, zero_mul, zero_add, (cone a).scale_one])

/-- **The fibre is homotopy equivalent to the set `P`** of the points `u ≠ 0` with `f(u) ≥ 0`. -/
def fibreEquivPosSet : Fibre a ≃ₕ ↥(cone a).posSet where
  toFun := fibreIncl
  invFun := toFibre
  left_inv := by
    rw [show toFibre.comp fibreIncl = ContinuousMap.id (Fibre a) from
      ContinuousMap.ext toFibre_fibreIncl]
  right_inv := ⟨scalingHomotopy⟩

end TopComb.BrieskornFibres
