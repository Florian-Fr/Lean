module

public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import Mathlib.Topology.Homotopy.Contractible

/-!
# An open cover of the mapping cone of a map of spheres

Let `E`, `F` be real normed spaces and let `f : S(E) → S(F)` be a map of their unit spheres. The
mapping cone `S(F) ∪_f D(E)` is realized in `F × E` as the set `TopComb.MooreSpace.cone f` of the
points `(a, 0)` with `|a| = 1` and the points `(r f(x), (1 - r) r x)` with `x ∈ S(E)` and
`0 ≤ r ≤ 1`.

* `TopComb.MooreSpace.outer f`: the open set of the points with first coordinate different from
  zero, the complement of the centre of the cell. The map `(a, b) ↦ a / |a|` is a homotopy
  equivalence to `S(F)` (`TopComb.MooreSpace.outerEquiv`).
* `TopComb.MooreSpace.inner f`: the open cell. It is contractible.
* `TopComb.MooreSpace.overlapEquiv`: the map `(a, b) ↦ b / |b|` is a homotopy equivalence from the
  intersection of these two sets to `S(E)`. The inclusion of the intersection into the outer part
  corresponds to `f` (`TopComb.MooreSpace.outerMap_inclusion`).
* `TopComb.MooreSpace.coneMap u φ`: the map `S(F) ∪_{u ∘ φ} D(E) → S(F) ∪_u D(E')` which is the
  identity on `S(F)` and the cone of `φ : S(E) → S(E')` on the cell.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti Metric

namespace TopComb.MooreSpace

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]

section Points

variable (f : C(sphere (0 : E) 1, sphere (0 : F) 1))

/-- The point `(r f(x), (1 - r) r x)` of `F × E`. -/
def polarPoint (r : ℝ) (x : sphere (0 : E) 1) : F × E := (r • (f x : F), ((1 - r) * r) • (x : E))

/-- **The mapping cone** `S(F) ∪_f D(E)` of a map `f : S(E) → S(F)` of unit spheres, as a subset of
`F × E`. -/
def cone : Set (F × E) :=
  {p | (∃ a : sphere (0 : F) 1, p = ((a : F), 0)) ∨
    ∃ (r : ℝ) (x : sphere (0 : E) 1), 0 ≤ r ∧ r < 1 ∧ p = polarPoint f r x}

theorem base_mem (a : sphere (0 : F) 1) : ((a : F), (0 : E)) ∈ cone f := .inl ⟨a, rfl⟩

theorem polarPoint_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : sphere (0 : E) 1) :
    polarPoint f r x ∈ cone f := by
  rcases h1.lt_or_eq with h | rfl
  · exact .inr ⟨r, x, h0, h, rfl⟩
  · exact .inl ⟨f x, by simp [polarPoint]⟩

theorem norm_polarPoint_fst {r : ℝ} (h0 : 0 ≤ r) (x : sphere (0 : E) 1) :
    ‖(polarPoint f r x).1‖ = r := by
  rw [polarPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0]

/-- The norm of the second coordinate is determined by the norm of the first. -/
theorem norm_snd {p : F × E} (hp : p ∈ cone f) :
    ‖p.2‖ = (1 - ‖p.1‖) * ‖p.1‖ := by
  rcases hp with ⟨a, rfl⟩ | ⟨r, x, h0, h1, rfl⟩
  · simp
  · rw [norm_polarPoint_fst f h0, polarPoint, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 h1.le) h0)]

theorem norm_fst_le {p : F × E} (hp : p ∈ cone f) :
    ‖p.1‖ ≤ 1 := by
  rcases hp with ⟨a, rfl⟩ | ⟨r, x, h0, h1, rfl⟩
  · exact (norm_eq_of_mem_sphere a).le
  · rw [norm_polarPoint_fst f h0]
    exact h1.le

/-- Points of the cone may be moved along the rays of the cell. -/
theorem move_mem {p : F × E} (hp : p ∈ cone f) (h : p.1 ≠ 0) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1)
    {t : ℝ} (ht : t * ((1 - ‖p.1‖) * ‖p.1‖) = (1 - s) * s) :
    ((s / ‖p.1‖) • p.1, t • p.2) ∈ cone f := by
  rcases hp with ⟨a, rfl⟩ | ⟨r, x, hr0, hr1, rfl⟩
  · have ha := norm_eq_of_mem_sphere a
    simp only [ha, sub_self, mul_zero, zero_mul] at ht ⊢
    rw [show s = 1 by linarith [(mul_eq_zero.1 ht.symm).resolve_right h0.ne']]
    simpa using base_mem f a
  · rw [norm_polarPoint_fst f hr0] at ht ⊢
    have hr : r ≠ 0 := by
      rintro rfl
      exact h (by simp [polarPoint])
    convert polarPoint_mem f h0.le h1 x using 1
    refine Prod.ext ?_ ?_
    · simp only [polarPoint]
      rw [smul_smul, div_mul_cancel₀ _ hr]
    · simp only [polarPoint]
      rw [smul_smul, ← ht]

end Points

section Cover

variable (f : C(sphere (0 : E) 1, sphere (0 : F) 1))

/-- The complement of the centre of the cell. -/
def outer : Set (cone f) := {p | p.1.1 ≠ 0}

/-- The open cell. -/
def inner : Set (cone f) := {p | ‖p.1.1‖ < 1}

theorem isOpen_outer : IsOpen (outer f) :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem isOpen_inner : IsOpen (inner f) := isOpen_lt (by fun_prop) continuous_const

theorem outer_union_inner : outer f ∪ inner f = univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  by_cases h : p.1.1 = 0
  · refine .inr ?_
    change ‖p.1.1‖ < 1
    rw [h, norm_zero]
    exact one_pos
  · exact .inl h

/-- The inclusion of the sphere `S(F)`. -/
def base : C(sphere (0 : F) 1, cone f) := ⟨fun a ↦ ⟨((a : F), 0), base_mem f a⟩, by fun_prop⟩

/-- The projection `(a, b) ↦ a / |a|` of the outer part to `S(F)`. -/
def outerMap : C(outer f, sphere (0 : F) 1) where
  toFun p := ⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 p.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun p ↦ ?_)
      (by fun_prop)) _
    exact norm_ne_zero_iff.2 p.2

/-- The inclusion of `S(F)` into the outer part. -/
def outerBase : C(sphere (0 : F) 1, outer f) where
  toFun a := ⟨base f a, ne_zero_of_mem_unit_sphere a⟩
  continuous_toFun := by fun_prop

theorem outerMap_outerBase (a : sphere (0 : F) 1) : outerMap f (outerBase f a) = a := by
  refine Subtype.ext ?_
  change ‖(a : F)‖⁻¹ • (a : F) = a
  rw [norm_eq_of_mem_sphere, inv_one, one_smul]

variable {f} in
theorem snd_ne_zero (p : (outer f ∩ inner f : Set (cone f))) : p.1.1.2 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_snd f p.1.2]
  exact mul_ne_zero (sub_ne_zero.2 (ne_of_gt p.2.2)) (norm_ne_zero_iff.2 p.2.1)

/-- The projection `(a, b) ↦ b / |b|` of the intersection to `S(E)`. -/
def overlapMap : C((outer f ∩ inner f : Set (cone f)), sphere (0 : E) 1) where
  toFun p := ⟨‖p.1.1.2‖⁻¹ • p.1.1.2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (snd_ne_zero p))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun p ↦ ?_)
      (by fun_prop)) _
    exact norm_ne_zero_iff.2 (snd_ne_zero p)

theorem overlapMap_polarPoint {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : sphere (0 : E) 1)
    (h : (⟨polarPoint f r x, polarPoint_mem f h0.le h1.le x⟩ : cone f) ∈ outer f ∩ inner f) :
    overlapMap f ⟨_, h⟩ = x := by
  have h4 : 0 < (1 - r) * r := mul_pos (sub_pos.2 h1) h0
  refine Subtype.ext ?_
  change ‖((1 - r) * r) • (x : E)‖⁻¹ • ((1 - r) * r) • (x : E) = x
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h4.le, smul_smul,
    inv_mul_cancel₀ h4.ne', one_smul]

/-- Every point of the intersection has polar coordinates. -/
theorem exists_eq_overlap (p : (outer f ∩ inner f : Set (cone f))) :
    p.1.1 = polarPoint f ‖p.1.1.1‖ (overlapMap f p) := by
  obtain ⟨⟨p, hp⟩, h1, h2⟩ := p
  rcases hp with ⟨a, rfl⟩ | ⟨r, x, h0, hr, rfl⟩
  · exact absurd (norm_eq_of_mem_sphere a) (ne_of_lt h2)
  · have h3 : r ≠ 0 := by
      rintro rfl
      exact h1 (by simp [polarPoint])
    have h5 := overlapMap_polarPoint f (lt_of_le_of_ne h0 h3.symm) hr x ⟨h1, h2⟩
    change _ = polarPoint f _ (overlapMap f ⟨⟨_, polarPoint_mem f h0 hr.le x⟩, h1, h2⟩)
    rw [h5]
    exact congrArg (polarPoint f · x) (norm_polarPoint_fst f h0 x).symm

/-- The inclusion of the intersection into the outer part corresponds to the attaching map. -/
theorem outerMap_inclusion (p : (outer f ∩ inner f : Set (cone f))) :
    outerMap f (ContinuousMap.inclusion inter_subset_left p) = f (overlapMap f p) := by
  refine Subtype.ext ?_
  change ‖p.1.1.1‖⁻¹ • p.1.1.1 = _
  have h : p.1.1.1 = ‖p.1.1.1‖ • (f (overlapMap f p) : F) :=
    congrArg Prod.fst (exists_eq_overlap f p)
  nth_rewrite 2 [h]
  rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 p.2.1), one_smul]

/-- The outer part is homotopy equivalent to the sphere `S(F)`. -/
def outerEquiv : ContinuousMap.HomotopyEquiv (outer f) (sphere (0 : F) 1) where
  toFun := outerMap f
  invFun := outerBase f
  left_inv := by
    have hs (z : I × outer f) : 0 < (1 - (z.1 : ℝ)) + z.1 * ‖z.2.1.1.1‖ ∧
        (1 - (z.1 : ℝ)) + z.1 * ‖z.2.1.1.1‖ ≤ 1 := by
      have h1 : 0 < ‖z.2.1.1.1‖ := norm_pos_iff.2 z.2.2
      have h2 := norm_fst_le f z.2.1.2
      have h3 := z.1.2.1
      have h4 := z.1.2.2
      constructor
      · rcases h3.lt_or_eq with h | h
        · nlinarith
        · rw [← h]; norm_num
      · nlinarith
    have hn (z : I × outer f) : ‖z.2.1.1.1‖ ≠ 0 := norm_ne_zero_iff.2 z.2.2
    refine ⟨⟨⟨fun z ↦ ⟨⟨((((1 - (z.1 : ℝ)) + z.1 * ‖z.2.1.1.1‖) / ‖z.2.1.1.1‖) • z.2.1.1.1,
      (z.1 * ((1 - (z.1 : ℝ)) + z.1 * ‖z.2.1.1.1‖) / ‖z.2.1.1.1‖) • z.2.1.1.2),
        move_mem f z.2.1.2 z.2.2 (hs z).1 (hs z).2 ?_⟩, ?_⟩, ?_⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩
    · field_simp [hn z]
      ring
    · exact smul_ne_zero (div_ne_zero (hs z).1.ne' (hn z)) z.2.2
    · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact Continuous.smul (Continuous.div (by fun_prop) (by fun_prop) hn) (by fun_prop)
      · exact Continuous.smul (Continuous.div (by fun_prop) (by fun_prop) hn) (by fun_prop)
    · refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · change ((1 - (0 : ℝ) + 0 * ‖p.1.1.1‖) / ‖p.1.1.1‖) • p.1.1.1 = ‖p.1.1.1‖⁻¹ • p.1.1.1
        congr 1
        ring
      · change ((0 : ℝ) * _ / ‖p.1.1.1‖) • p.1.1.2 = 0
        rw [zero_mul, zero_div, zero_smul]
    · refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · change ((1 - (1 : ℝ) + 1 * ‖p.1.1.1‖) / ‖p.1.1.1‖) • p.1.1.1 = p.1.1.1
        rw [sub_self, zero_add, one_mul, div_self (norm_ne_zero_iff.2 p.2), one_smul]
      · change (1 * (1 - (1 : ℝ) + 1 * ‖p.1.1.1‖) / ‖p.1.1.1‖) • p.1.1.2 = p.1.1.2
        rw [sub_self, zero_add, one_mul, one_mul, div_self (norm_ne_zero_iff.2 p.2), one_smul]
  right_inv := by
    rw [show (outerMap f).comp (outerBase f) = ContinuousMap.id _ from
      ContinuousMap.ext (outerMap_outerBase f)]

/-- The sphere of radius `1/2` in the open cell. -/
def overlapSection : C(sphere (0 : E) 1, (outer f ∩ inner f : Set (cone f))) where
  toFun x := ⟨⟨polarPoint f (1 / 2) x, polarPoint_mem f (by norm_num) (by norm_num) x⟩, by
    have h := norm_polarPoint_fst f (by norm_num : (0 : ℝ) ≤ 1 / 2) x
    refine ⟨norm_ne_zero_iff.1 ?_, ?_⟩
    · rw [h]
      norm_num
    · change ‖_‖ < 1
      rw [h]
      norm_num⟩
  continuous_toFun := by
    unfold polarPoint
    fun_prop

/-- The intersection is homotopy equivalent to the sphere `S(E)`. -/
def overlapEquiv :
    ContinuousMap.HomotopyEquiv (outer f ∩ inner f : Set (cone f)) (sphere (0 : E) 1) where
  toFun := overlapMap f
  invFun := overlapSection f
  left_inv := by
    let s (z : I × (outer f ∩ inner f : Set (cone f))) : ℝ :=
      (1 - (z.1 : ℝ)) / 2 + z.1 * ‖z.2.1.1.1‖
    have h1 (z : I × (outer f ∩ inner f : Set (cone f))) : 0 < ‖z.2.1.1.1‖ :=
      norm_pos_iff.2 z.2.2.1
    have h2 (z : I × (outer f ∩ inner f : Set (cone f))) : ‖z.2.1.1.1‖ < 1 := z.2.2.2
    have hs (z : I × (outer f ∩ inner f : Set (cone f))) : 0 < s z ∧ s z < 1 := by
      have h3 := z.1.2.1
      have h4 := z.1.2.2
      have h5 := h1 z
      have h6 := h2 z
      constructor <;> simp only [s] <;> nlinarith
    have hc (z : I × (outer f ∩ inner f : Set (cone f))) :
        (1 - ‖z.2.1.1.1‖) * ‖z.2.1.1.1‖ ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (h2 z).ne') (h1 z).ne'
    have hsc : Continuous s := by fun_prop
    let q (z : I × (outer f ∩ inner f : Set (cone f))) : F × E :=
      ((s z / ‖z.2.1.1.1‖) • z.2.1.1.1,
        ((1 - s z) * s z / ((1 - ‖z.2.1.1.1‖) * ‖z.2.1.1.1‖)) • z.2.1.1.2)
    have hq (z : I × (outer f ∩ inner f : Set (cone f))) : ‖(q z).1‖ = s z := by
      change ‖(s z / ‖z.2.1.1.1‖) • z.2.1.1.1‖ = _
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hs z).1.le (h1 z).le),
        div_mul_cancel₀ _ (h1 z).ne']
    refine ⟨⟨⟨fun z ↦ ⟨⟨q z, move_mem f z.2.1.2 z.2.2.1 (hs z).1 (hs z).2.le
      (div_mul_cancel₀ _ (hc z))⟩, ?_, ?_⟩, ?_⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩
    · refine norm_ne_zero_iff.1 ?_
      rw [hq]
      exact (hs z).1.ne'
    · change ‖(q z).1‖ < 1
      rw [hq]
      exact (hs z).2
    · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact Continuous.smul (Continuous.div hsc (by fun_prop) fun z ↦ (h1 z).ne') (by fun_prop)
      · exact Continuous.smul (Continuous.div (by fun_prop) (by fun_prop) hc) (by fun_prop)
    · have h3 : s (0, p) = 1 / 2 := by simp [s]
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · change (s (0, p) / ‖p.1.1.1‖) • p.1.1.1 = (1 / 2 : ℝ) • (f (overlapMap f p) : F)
        rw [h3, ← outerMap_inclusion]
        change _ = (1 / 2 : ℝ) • (‖p.1.1.1‖⁻¹ • p.1.1.1)
        rw [smul_smul, div_eq_mul_inv]
      · change ((1 - s (0, p)) * s (0, p) / ((1 - ‖p.1.1.1‖) * ‖p.1.1.1‖)) • p.1.1.2 =
          ((1 - 1 / 2 : ℝ) * (1 / 2)) • (‖p.1.1.2‖⁻¹ • p.1.1.2)
        rw [h3, norm_snd f p.1.2, smul_smul, div_eq_mul_inv]
    · have h3 : s (1, p) = ‖p.1.1.1‖ := by simp [s]
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · change (s (1, p) / ‖p.1.1.1‖) • p.1.1.1 = p.1.1.1
        rw [h3, div_self (h1 (1, p)).ne', one_smul]
      · change ((1 - s (1, p)) * s (1, p) / ((1 - ‖p.1.1.1‖) * ‖p.1.1.1‖)) • p.1.1.2 = p.1.1.2
        rw [h3, div_self (hc (1, p)), one_smul]
  right_inv := by
    rw [show (overlapMap f).comp (overlapSection f) = ContinuousMap.id _ from
      ContinuousMap.ext fun x ↦ overlapMap_polarPoint f (by norm_num) (by norm_num) x _]

/-- The open cell is contractible. -/
theorem contractibleSpace_inner [Nonempty (sphere (0 : E) 1)] : ContractibleSpace (inner f) := by
  have h2 (p : inner f) : ‖p.1.1.1‖ < 1 := p.2
  have hc (z : I × inner f) : 1 - ‖z.2.1.1.1‖ ≠ 0 := sub_ne_zero.2 (h2 z.2).ne'
  have hm (z : I × inner f) : ((z.1 : ℝ) • z.2.1.1.1,
      ((1 - z.1 * ‖z.2.1.1.1‖) * z.1 / (1 - ‖z.2.1.1.1‖)) • z.2.1.1.2) ∈ cone f := by
    obtain ⟨t, ⟨⟨p, hp⟩, h⟩⟩ := z
    rcases hp with ⟨a, rfl⟩ | ⟨r, x, h0, hr, rfl⟩
    · exact absurd (norm_eq_of_mem_sphere a) (ne_of_lt h)
    · convert polarPoint_mem f (mul_nonneg t.2.1 h0) 
        ((mul_le_of_le_one_left h0 t.2.2).trans hr.le) x using 1
      have h3 := norm_polarPoint_fst f h0 x
      refine Prod.ext (smul_smul _ _ _) ?_
      dsimp only
      rw [h3]
      simp only [polarPoint]
      rw [smul_smul]
      congr 1
      field_simp [sub_ne_zero.2 hr.ne']
  have h0 : ((0 : F), (0 : E)) ∈ cone f := by
    simpa [polarPoint] using polarPoint_mem f le_rfl zero_le_one (Classical.arbitrary _)
  let o : inner f := ⟨⟨_, h0⟩, by
    change ‖(0 : F)‖ < 1
    rw [norm_zero]
    exact one_pos⟩
  refine contractible_iff_id_nullhomotopic _ |>.2 ⟨o, ContinuousMap.Homotopic.symm
    ⟨⟨⟨fun z ↦ ⟨⟨_, hm z⟩, ?_⟩, ?_⟩, fun p ↦ ?_, fun p ↦ ?_⟩⟩⟩
  · change ‖(z.1 : ℝ) • z.2.1.1.1‖ < 1
    rw [norm_smul, Real.norm_of_nonneg z.1.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) z.1.2.2) (h2 z.2)
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _) _
    exact Continuous.smul (Continuous.div (by fun_prop) (by fun_prop) hc) (by fun_prop)
  · refine Subtype.ext (Subtype.ext (Prod.ext (zero_smul ℝ p.1.1.1) ?_))
    change ((1 - 0 * ‖p.1.1.1‖) * 0 / (1 - ‖p.1.1.1‖)) • p.1.1.2 = 0
    rw [mul_zero, zero_div, zero_smul]
  · refine Subtype.ext (Subtype.ext (Prod.ext (one_smul ℝ p.1.1.1) ?_))
    change ((1 - 1 * ‖p.1.1.1‖) * 1 / (1 - ‖p.1.1.1‖)) • p.1.1.2 = p.1.1.2
    rw [one_mul, mul_one, div_self (hc (1, p)), one_smul]

end Cover

section Map

variable (u : C(sphere (0 : E') 1, sphere (0 : F) 1)) (φ : C(sphere (0 : E) 1, sphere (0 : E') 1))

theorem coneMap_polarPoint {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : sphere (0 : E) 1) :
    ((polarPoint (u.comp φ) r x).1,
      sphereCone (fun y ↦ (φ y : E')) (polarPoint (u.comp φ) r x).2) = polarPoint u r (φ x) :=
  Prod.ext rfl (sphereCone_smul_coe (mul_nonneg (sub_nonneg.2 h1) h0) x)

/-- **The map of mapping cones** `S(F) ∪_{u ∘ φ} D(E) → S(F) ∪_u D(E')` which is the identity on
`S(F)` and the cone of `φ` on the cell. -/
def coneMap : C(cone (u.comp φ), cone u) where
  toFun p := ⟨(p.1.1, sphereCone (fun y ↦ (φ y : E')) p.1.2), by
    obtain ⟨p, ⟨a, rfl⟩ | ⟨r, x, h0, hr, rfl⟩⟩ := p
    · rw [sphereCone_zero]
      exact base_mem u a
    · rw [coneMap_polarPoint u φ h0 hr.le]
      exact polarPoint_mem u h0 hr.le _⟩
  continuous_toFun := by
    have h := continuous_sphereCone (f := fun y ↦ (φ y : E')) (by fun_prop) (c := 1)
      fun y ↦ (norm_eq_of_mem_sphere (φ y)).le
    fun_prop

theorem coneMap_base (a : sphere (0 : F) 1) : coneMap u φ (base _ a) = base u a :=
  Subtype.ext (Prod.ext rfl (sphereCone_zero _))

theorem mapsTo_coneMap_outer : MapsTo (coneMap u φ) (outer (u.comp φ)) (outer u) := fun _ h ↦ h

theorem mapsTo_coneMap_inner : MapsTo (coneMap u φ) (inner (u.comp φ)) (inner u) := fun _ h ↦ h

/-- On the intersection of the two parts the map of cones corresponds to `φ`. -/
theorem overlapMap_coneMap (p : (outer (u.comp φ) ∩ inner (u.comp φ) : Set (cone (u.comp φ)))) :
    overlapMap u (((mapsTo_coneMap_outer u φ).inter_inter (mapsTo_coneMap_inner u φ)).restrict
      _ _ _ p) = φ (overlapMap _ p) := by
  have h0 : 0 < ‖p.1.1.1‖ := norm_pos_iff.2 p.2.1
  have h1 : ‖p.1.1.1‖ < 1 := p.2.2
  have h := (congrArg (fun z : F × E ↦ (z.1, sphereCone (fun y ↦ (φ y : E')) z.2))
    (exists_eq_overlap _ p)).trans (coneMap_polarPoint u φ h0.le h1.le _)
  have h2 : (polarPoint u ‖p.1.1.1‖ (φ (overlapMap _ p))).1 = p.1.1.1 := (congrArg Prod.fst h).symm
  have h' : ((mapsTo_coneMap_outer u φ).inter_inter (mapsTo_coneMap_inner u φ)).restrict _ _ _ p =
      ⟨⟨polarPoint u ‖p.1.1.1‖ (φ (overlapMap _ p)), polarPoint_mem u h0.le h1.le _⟩,
        fun h3 ↦ p.2.1 (h2.symm.trans h3), (congrArg norm h2).trans_lt h1⟩ :=
          Subtype.ext (Subtype.ext h)
  rw [h']
  exact overlapMap_polarPoint u h0 h1 _ _

end Map

end TopComb.MooreSpace
