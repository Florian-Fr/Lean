module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The duality between points and hyperplanes that miss the origin

Let `E` be a Euclidean space of dimension `d`. The dual of a point `a ≠ 0` is the hyperplane
`{x | ⟪a, x⟫ = 1}`, and every hyperplane that does not contain `0` is the dual of exactly one point.
More generally the dual of a set `s` is the affine subspace of the points `y` with `⟪x, y⟫ = 1` for
all `x ∈ s`.

* `TopComb.dualHyperplane a`, `TopComb.mem_dualHyperplane`: the hyperplane `{x | ⟪a, x⟫ = 1}`; it is
  empty for `a = 0`. `TopComb.infDist_zero_dualHyperplane`: its distance from `0` is `‖a‖⁻¹`.
* `TopComb.IsHyperplaneMissingZero h`: `h` is an affine hyperplane with `0 ∉ h`;
  `TopComb.isHyperplaneMissingZero_iff`: **these are the duals of the points `a ≠ 0`**.
* `TopComb.dualPoint h`: the point `a` with `h = {x | ⟪a, x⟫ = 1}`.
  `TopComb.dualPoint_dualHyperplane`, `TopComb.dualHyperplane_dualPoint`: the two maps are inverse
  to each other; `TopComb.dualityEquiv` is the bijection.
* `TopComb.mem_iff_dualPoint_mem`: **`p ∈ h` if and only if the dual point of `h` belongs to the
  dual hyperplane of `p`**; `TopComb.mem_dualHalfspace_comm`: the same for the closed halfspaces
  that contain `0`, and `TopComb.mem_openDualHalfspace_comm` for the open ones.
* `TopComb.dualFlat s`: the dual of a set. `TopComb.dualFlat_dualFlat`: **an affine subspace that
  misses `0` is the dual of its dual**, and `TopComb.finrank_direction_dualFlat_add`: the dual of a
  subspace of dimension `k` has dimension `d - k - 1`. Inclusions are reversed
  (`TopComb.dualFlat_le_dualFlat_iff`).
* `TopComb.mem_dualFlat_iff_mem_orthogonal`: the dual of `f` in the hyperplanes at height `1` and
  `-1` of `E × ℝ`: a point `y` belongs to it if and only if `(y, -1)` is orthogonal to all `(x, 1)`,
  `x ∈ f`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.1.
-/

@[expose] public section

noncomputable section

open Module Set RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The dual of a set -/

/-- The dual of a set `s`: the affine subspace of all points `y` with `⟪x, y⟫ = 1` for `x ∈ s`. -/
def dualFlat (s : Set E) : AffineSubspace ℝ E where
  carrier := {y | ∀ x ∈ s, ⟪x, y⟫ = 1}
  smul_vsub_vadd_mem' c p q r hp hq hr x hx := by
    simp [inner_add_right, inner_smul_right, inner_sub_right, hp x hx, hq x hx, hr x hx]

variable {s t : Set E} {a b p x y : E} {f g h : AffineSubspace ℝ E}

theorem mem_dualFlat : y ∈ dualFlat s ↔ ∀ x ∈ s, ⟪x, y⟫ = 1 := Iff.rfl

theorem dualFlat_anti (h : s ⊆ t) : dualFlat t ≤ dualFlat s := fun _ hy _ hx => hy _ (h hx)

/-- The duality is symmetric: `t` is contained in the dual of `s` if and only if `s` is contained in
the dual of `t`. -/
theorem subset_dualFlat_comm : t ⊆ dualFlat s ↔ s ⊆ dualFlat t :=
  ⟨fun h x hx _ hy => (real_inner_comm _ _).trans (h hy x hx),
    fun h y hy _ hx => (real_inner_comm _ _).trans (h hx y hy)⟩

theorem subset_dualFlat_dualFlat (s : Set E) : s ⊆ dualFlat (dualFlat s : Set E) :=
  subset_dualFlat_comm.1 Subset.rfl

@[simp] theorem dualFlat_empty : dualFlat (∅ : Set E) = ⊤ := by
  ext y
  simp [mem_dualFlat]

theorem dualFlat_union (s t : Set E) : dualFlat (s ∪ t) = dualFlat s ⊓ dualFlat t := by
  ext y
  simp only [AffineSubspace.mem_inf_iff, mem_dualFlat, mem_union, or_imp, forall_and]

/-- The dual depends only on the affine hull. -/
@[simp] theorem dualFlat_affineSpan (s : Set E) :
    dualFlat (affineSpan ℝ s : Set E) = dualFlat s := by
  refine le_antisymm (dualFlat_anti (subset_affineSpan ℝ s)) fun y hy => ?_
  have h1 : s ⊆ dualFlat {y} := subset_dualFlat_comm.1 (singleton_subset_iff.2 hy)
  have h2 : affineSpan ℝ s ≤ dualFlat {y} := affineSpan_le.2 h1
  exact subset_dualFlat_comm.1 (show (affineSpan ℝ s : Set E) ⊆ dualFlat {y} from h2) rfl

/-- The dual of the affine hull of the union of two subspaces is the intersection of the duals. -/
theorem dualFlat_sup (f g : AffineSubspace ℝ E) :
    dualFlat ((f ⊔ g : AffineSubspace ℝ E) : Set E) = dualFlat f ⊓ dualFlat g := by
  rw [← dualFlat_union, ← dualFlat_affineSpan (_ ∪ _)]
  rfl

theorem dualFlat_eq_bot_of_zero_mem (h : (0 : E) ∈ s) : dualFlat s = ⊥ := by
  refine (dualFlat s).eq_bot_or_nonempty.resolve_right ?_
  rintro ⟨y, hy⟩
  simpa using hy 0 h

theorem zero_notMem_dualFlat (hs : s.Nonempty) : (0 : E) ∉ dualFlat s := fun h => by
  obtain ⟨x, hx⟩ := hs
  simpa using h x hx

/-! ### The dual hyperplane of a point -/

/-- The dual hyperplane `{x | ⟪a, x⟫ = 1}` of a point `a ≠ 0`; it is empty for `a = 0`. -/
def dualHyperplane (a : E) : AffineSubspace ℝ E := dualFlat {a}

@[simp] theorem mem_dualHyperplane : x ∈ dualHyperplane a ↔ ⟪a, x⟫ = 1 := by
  simp [dualHyperplane, mem_dualFlat]

/-- **Incidence is symmetric**: `x` lies on the dual hyperplane of `a` if and only if `a` lies on
the dual hyperplane of `x`. -/
theorem mem_dualHyperplane_comm : x ∈ dualHyperplane a ↔ a ∈ dualHyperplane x := by
  rw [mem_dualHyperplane, mem_dualHyperplane, real_inner_comm]

theorem zero_notMem_dualHyperplane (a : E) : (0 : E) ∉ dualHyperplane a := by simp

@[simp] theorem dualHyperplane_zero : dualHyperplane (0 : E) = ⊥ :=
  dualFlat_eq_bot_of_zero_mem rfl

theorem dualFlat_affineSpan_singleton (a : E) :
    dualFlat (affineSpan ℝ {a} : Set E) = dualHyperplane a := dualFlat_affineSpan _

/-- The point of the dual hyperplane that is nearest to `0`. -/
theorem inv_norm_sq_smul_mem_dualHyperplane (ha : a ≠ 0) :
    (‖a‖ ^ 2)⁻¹ • a ∈ dualHyperplane a := by
  rw [mem_dualHyperplane, inner_smul_right, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (by positivity)

theorem dualHyperplane_nonempty_iff : (dualHyperplane a : Set E).Nonempty ↔ a ≠ 0 := by
  refine ⟨?_, fun ha => ⟨_, inv_norm_sq_smul_mem_dualHyperplane ha⟩⟩
  rintro ⟨x, hx⟩ rfl
  simp at hx

/-- A point is determined by its dual hyperplane. -/
theorem dualHyperplane_injective : Function.Injective (dualHyperplane (E := E)) := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · by_contra hb
    have h1 := dualHyperplane_nonempty_iff.2 (Ne.symm hb)
    rw [← h, dualHyperplane_nonempty_iff] at h1
    exact h1 rfl
  have hb : b ≠ 0 := by
    rw [← dualHyperplane_nonempty_iff, ← h]
    exact dualHyperplane_nonempty_iff.2 ha
  have key : ∀ u v : E, v ≠ 0 → dualHyperplane v = dualHyperplane u → ⟪u, v⟫ = ‖v‖ ^ 2 := by
    intro u v hv huv
    have h1 := inv_norm_sq_smul_mem_dualHyperplane hv
    rw [huv, mem_dualHyperplane, inner_smul_right] at h1
    have h2 : ‖v‖ ^ 2 ≠ 0 := by positivity
    field_simp at h1
    exact h1
  have h1 := key a b hb h.symm
  have h2 := key b a ha h
  have h3 : ‖a - b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h1, ← h2, real_inner_comm, h1]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

@[simp] theorem dualHyperplane_inj : dualHyperplane a = dualHyperplane b ↔ a = b :=
  dualHyperplane_injective.eq_iff

/-- The dual hyperplane of `a` is perpendicular to `a`. -/
theorem direction_dualHyperplane (ha : a ≠ 0) : (dualHyperplane a).direction = (ℝ ∙ a)ᗮ := by
  have hp := inv_norm_sq_smul_mem_dualHyperplane ha
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← AffineSubspace.vadd_mem_iff_mem_direction v hp, mem_dualHyperplane, vadd_eq_add,
    inner_add_right, mem_dualHyperplane.1 hp]
  exact add_eq_right

/-- **The distance of the dual hyperplane of `a` from `0` is `‖a‖⁻¹`.** -/
theorem infDist_zero_dualHyperplane (ha : a ≠ 0) :
    Metric.infDist 0 (dualHyperplane a : Set E) = ‖a‖⁻¹ := by
  have hp := inv_norm_sq_smul_mem_dualHyperplane ha
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hp).trans_eq ?_)
    ((Metric.le_infDist ⟨_, hp⟩).2 fun x hx => ?_)
  · rw [dist_zero_left, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
  · rw [dist_zero_left, inv_le_iff_one_le_mul₀' ha', ← mem_dualHyperplane.1 hx]
    exact real_inner_le_norm a x

/-! ### Halfspaces -/

/-- The closed halfspace `{x | ⟪a, x⟫ ≤ 1}` that contains `0` and is bounded by the dual hyperplane
of `a ≠ 0`; for `a = 0` it is the whole space. -/
def dualHalfspace (a : E) : Set E := {x | ⟪a, x⟫ ≤ 1}

/-- The open halfspace `{x | ⟪a, x⟫ < 1}` that contains `0`. -/
def openDualHalfspace (a : E) : Set E := {x | ⟪a, x⟫ < 1}

@[simp] theorem mem_dualHalfspace : x ∈ dualHalfspace a ↔ ⟪a, x⟫ ≤ 1 := Iff.rfl

@[simp] theorem mem_openDualHalfspace : x ∈ openDualHalfspace a ↔ ⟪a, x⟫ < 1 := Iff.rfl

/-- **The side of `0` is preserved**: `x` lies in the closed halfspace of `a` if and only if `a`
lies in the closed halfspace of `x`. -/
theorem mem_dualHalfspace_comm : x ∈ dualHalfspace a ↔ a ∈ dualHalfspace x := by
  rw [mem_dualHalfspace, mem_dualHalfspace, real_inner_comm]

theorem mem_openDualHalfspace_comm : x ∈ openDualHalfspace a ↔ a ∈ openDualHalfspace x := by
  rw [mem_openDualHalfspace, mem_openDualHalfspace, real_inner_comm]

theorem zero_mem_openDualHalfspace (a : E) : (0 : E) ∈ openDualHalfspace a := by simp

theorem openDualHalfspace_subset (a : E) : openDualHalfspace a ⊆ dualHalfspace a :=
  fun _ hx => mem_dualHalfspace.2 (mem_openDualHalfspace.1 hx).le

/-- The closed halfspace is the union of the open halfspace and the hyperplane. -/
theorem openDualHalfspace_union_dualHyperplane (a : E) :
    openDualHalfspace a ∪ dualHyperplane a = dualHalfspace a := by
  ext x
  simp [le_iff_lt_or_eq]

theorem convex_dualHalfspace (a : E) : Convex ℝ (dualHalfspace a) :=
  convex_halfSpace_le (innerₛₗ ℝ a).isLinear 1

theorem isClosed_dualHalfspace (a : E) : IsClosed (dualHalfspace a) :=
  isClosed_le (by fun_prop) continuous_const

/-! ### Duals of affine subspaces -/

section FiniteDimensional

theorem exists_mem_dualFlat [FiniteDimensional ℝ E] (h0 : (0 : E) ∉ f) :
    ∃ y, y ∈ dualFlat (f : Set E) := by
  rcases f.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have hpd : p ∉ f.direction := fun h => by
    have h1 := AffineSubspace.vadd_mem_of_mem_direction (f.direction.neg_mem h) hp
    simp only [vadd_eq_add, neg_add_cancel] at h1
    exact h0 h1
  obtain ⟨u, hu, q, hq, rfl⟩ := f.direction.exists_add_mem_mem_orthogonal p
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hpd (by simpa using hu)
  refine ⟨(‖q‖ ^ 2)⁻¹ • q, fun x hx => ?_⟩
  have h1 : x - (u + q) ∈ f.direction := AffineSubspace.vsub_mem_direction hx hp
  have h2 : ⟪x, q⟫ = ‖q‖ ^ 2 := by
    have h3 := hq _ h1
    rw [inner_sub_left, inner_add_left, hq u hu, real_inner_self_eq_norm_sq] at h3
    linarith
  rw [inner_smul_right, h2, inv_mul_cancel₀ (by positivity)]

/-- The dual of a set that contains `p` has the directions that are orthogonal to the set. -/
theorem direction_dualFlat (hy : y ∈ dualFlat s) :
    (dualFlat s).direction = (Submodule.span ℝ s)ᗮ := by
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hy, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      have h1 := h x hx
      rw [vadd_eq_add, inner_add_right, hy x hx] at h1
      linarith
    | zero => simp
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  · intro h x hx
    rw [vadd_eq_add, inner_add_right, hy x hx, h x (Submodule.subset_span hx), zero_add]

/-- The linear hull of an affine subspace that misses `0` has one dimension more. -/
theorem finrank_span_of_zero_notMem [FiniteDimensional ℝ E] (hf : (f : Set E).Nonempty)
    (h0 : (0 : E) ∉ f) :
    finrank ℝ (Submodule.span ℝ (f : Set E)) = finrank ℝ f.direction + 1 := by
  obtain ⟨p, hp⟩ := hf
  have hpd : p ∉ f.direction := fun h => by
    have h1 := AffineSubspace.vadd_mem_of_mem_direction (f.direction.neg_mem h) hp
    simp only [vadd_eq_add, neg_add_cancel] at h1
    exact h0 h1
  have hps : p ∈ Submodule.span ℝ (f : Set E) := Submodule.subset_span hp
  have e : Submodule.span ℝ (f : Set E) = f.direction ⊔ ℝ ∙ p := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (sup_le (fun v hv => ?_) ?_)
    · have h1 : x - p ∈ f.direction := AffineSubspace.vsub_mem_direction hx hp
      simpa using Submodule.add_mem_sup h1 (Submodule.mem_span_singleton_self (R := ℝ) p)
    · have h1 : v + p ∈ f := AffineSubspace.vadd_mem_of_mem_direction hv hp
      simpa using sub_mem (Submodule.subset_span (R := ℝ) h1) hps
    · rwa [Submodule.span_singleton_le_iff_mem]
  rw [e, Submodule.finrank_sup_span_singleton hpd]

variable [FiniteDimensional ℝ E]

/-- **The dual of an affine subspace of dimension `k` that misses `0` has dimension
`d - k - 1`.** -/
theorem finrank_direction_dualFlat_add (hf : (f : Set E).Nonempty) (h0 : (0 : E) ∉ f) :
    finrank ℝ (dualFlat (f : Set E)).direction + finrank ℝ f.direction + 1 = finrank ℝ E := by
  obtain ⟨y, hy⟩ := exists_mem_dualFlat h0
  rw [direction_dualFlat hy, add_assoc, ← finrank_span_of_zero_notMem hf h0, add_comm]
  exact Submodule.finrank_add_finrank_orthogonal _

/-- **An affine subspace that misses `0` is the dual of its dual.** -/
theorem dualFlat_dualFlat (h0 : (0 : E) ∉ f) : dualFlat (dualFlat (f : Set E) : Set E) = f := by
  rcases f.eq_bot_or_nonempty with rfl | hf
  · rw [AffineSubspace.bot_coe, dualFlat_empty]
    exact dualFlat_eq_bot_of_zero_mem (AffineSubspace.mem_top _ _ _)
  have hne := exists_mem_dualFlat h0
  have h1 := finrank_direction_dualFlat_add hf h0
  have h2 := finrank_direction_dualFlat_add hne (zero_notMem_dualFlat hf)
  have hle : f ≤ dualFlat (dualFlat (f : Set E) : Set E) := subset_dualFlat_dualFlat _
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by omega)) hf hle).symm

/-- **The duality reverses inclusions.** -/
theorem dualFlat_le_dualFlat_iff (hf : (0 : E) ∉ f) (hg : (0 : E) ∉ g) :
    dualFlat (g : Set E) ≤ dualFlat (f : Set E) ↔ f ≤ g := by
  refine ⟨fun h => ?_, fun h => dualFlat_anti h⟩
  have := dualFlat_anti (show (dualFlat (g : Set E) : Set E) ⊆ dualFlat (f : Set E) from h)
  rwa [dualFlat_dualFlat hf, dualFlat_dualFlat hg] at this

/-! ### The dual point of a hyperplane -/

omit [FiniteDimensional ℝ E] in
/-- `h` is an affine hyperplane that does not contain `0`. -/
def IsHyperplaneMissingZero (h : AffineSubspace ℝ E) : Prop :=
  (h : Set E).Nonempty ∧ finrank ℝ h.direction + 1 = finrank ℝ E ∧ (0 : E) ∉ h

theorem isHyperplaneMissingZero_dualHyperplane (ha : a ≠ 0) :
    IsHyperplaneMissingZero (dualHyperplane a) := by
  refine ⟨dualHyperplane_nonempty_iff.2 ha, ?_, zero_notMem_dualHyperplane a⟩
  rw [direction_dualHyperplane ha, ← Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a),
    finrank_span_singleton ha, add_comm]

/-- A hyperplane that misses `0` and is contained in the dual hyperplane of `a` is equal to it. -/
theorem IsHyperplaneMissingZero.eq_dualHyperplane (hh : IsHyperplaneMissingZero h)
    (hle : h ≤ dualHyperplane a) : h = dualHyperplane a := by
  have ha : a ≠ 0 := dualHyperplane_nonempty_iff.1 (hh.1.mono hle)
  have h2 := (isHyperplaneMissingZero_dualHyperplane ha).2.1
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      (by have := hh.2.1; omega)) hh.1 hle

/-- **Every hyperplane that misses `0` is the dual of exactly one point.** -/
theorem IsHyperplaneMissingZero.existsUnique (hh : IsHyperplaneMissingZero h) :
    ∃! a, dualHyperplane a = h := by
  obtain ⟨a, ha⟩ := exists_mem_dualFlat hh.2.2
  have hle : h ≤ dualHyperplane a := fun x hx => by
    rw [mem_dualHyperplane, real_inner_comm]
    exact ha x hx
  have h1 := hh.eq_dualHyperplane hle
  exact ⟨a, h1.symm, fun b hb => dualHyperplane_injective (hb.trans h1)⟩

/-- The hyperplanes that miss `0` are the sets `{x | ⟪a, x⟫ = 1}` with `a ≠ 0`. -/
theorem isHyperplaneMissingZero_iff :
    IsHyperplaneMissingZero h ↔ ∃ a, a ≠ 0 ∧ dualHyperplane a = h := by
  constructor
  · intro hh
    obtain ⟨a, ha, -⟩ := hh.existsUnique
    refine ⟨a, ?_, ha⟩
    rw [← dualHyperplane_nonempty_iff, ha]
    exact hh.1
  · rintro ⟨a, ha, rfl⟩
    exact isHyperplaneMissingZero_dualHyperplane ha

open scoped Classical in
omit [FiniteDimensional ℝ E] in
/-- The dual point of a hyperplane `h` that misses `0`: the point `a` with `h = {x | ⟪a, x⟫ = 1}`.
The value is `0` for all other affine subspaces. -/
def dualPoint (h : AffineSubspace ℝ E) : E :=
  if H : ∃ a, dualHyperplane a = h then H.choose else 0

omit [FiniteDimensional ℝ E] in
/-- A point is the dual point of its dual hyperplane. -/
@[simp] theorem dualPoint_dualHyperplane (a : E) : dualPoint (dualHyperplane a) = a := by
  have H : ∃ b, dualHyperplane b = dualHyperplane a := ⟨a, rfl⟩
  rw [dualPoint, dite_eq_left H]
  exact dualHyperplane_injective H.choose_spec

/-- A hyperplane that misses `0` is the dual hyperplane of its dual point. -/
theorem dualHyperplane_dualPoint (hh : IsHyperplaneMissingZero h) :
    dualHyperplane (dualPoint h) = h := by
  obtain ⟨a, -, rfl⟩ := isHyperplaneMissingZero_iff.1 hh
  rw [dualPoint_dualHyperplane]

theorem dualPoint_ne_zero (hh : IsHyperplaneMissingZero h) : dualPoint h ≠ 0 := by
  rw [← dualHyperplane_nonempty_iff, dualHyperplane_dualPoint hh]
  exact hh.1

/-- The dual of a hyperplane as a set consists of its dual point. -/
theorem coe_dualFlat_eq_singleton (hh : IsHyperplaneMissingZero h) :
    (dualFlat (h : Set E) : Set E) = {dualPoint h} := by
  have h1 : dualFlat (h : Set E) = affineSpan ℝ {dualPoint h} := by
    have h2 : dualFlat (affineSpan ℝ {dualPoint h} : Set E) = h := by
      rw [dualFlat_affineSpan_singleton, dualHyperplane_dualPoint hh]
    nth_rw 1 [← h2]
    refine dualFlat_dualFlat fun h0 => dualPoint_ne_zero hh ?_
    rw [AffineSubspace.mem_affineSpan_singleton] at h0
    exact h0.symm
  rw [h1]
  ext x
  exact AffineSubspace.mem_affineSpan_singleton ℝ E

/-- **Points and hyperplanes in duality**: `a ↦ {x | ⟪a, x⟫ = 1}` is a bijection of the points
`a ≠ 0` with the hyperplanes that miss `0`. -/
def dualityEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    {a : E // a ≠ 0} ≃ {h : AffineSubspace ℝ E // IsHyperplaneMissingZero h} where
  toFun a := ⟨dualHyperplane a, isHyperplaneMissingZero_dualHyperplane a.2⟩
  invFun h := ⟨dualPoint h, dualPoint_ne_zero h.2⟩
  left_inv a := Subtype.ext (dualPoint_dualHyperplane a.1)
  right_inv h := Subtype.ext (dualHyperplane_dualPoint h.2)

/-- **The duality preserves incidence.** -/
theorem mem_iff_dualPoint_mem (hh : IsHyperplaneMissingZero h) :
    p ∈ h ↔ dualPoint h ∈ dualHyperplane p := by
  nth_rw 1 [← dualHyperplane_dualPoint hh]
  exact mem_dualHyperplane_comm

/-- A family of points lies on a hyperplane that misses `0` if and only if the dual hyperplanes have
a common point different from `0`. -/
theorem exists_hyperplane_forall_mem_iff {ι : Type*} {p : ι → E} :
    (∃ h, IsHyperplaneMissingZero h ∧ ∀ i, p i ∈ h) ↔ ∃ a ≠ 0, ∀ i, a ∈ dualHyperplane (p i) := by
  constructor
  · rintro ⟨h, hh, hp⟩
    exact ⟨dualPoint h, dualPoint_ne_zero hh, fun i => (mem_iff_dualPoint_mem hh).1 (hp i)⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨_, isHyperplaneMissingZero_dualHyperplane ha, fun i => mem_dualHyperplane_comm.1 (hp i)⟩

end FiniteDimensional

/-! ### The picture in one dimension more -/

/-- **The duality in `E × ℝ`**: the dual of `s` consists of the points `y` such that `(y, -1)` is
orthogonal to the vectors `(x, 1)`, `x ∈ s`. -/
theorem mem_dualFlat_iff_mem_orthogonal :
    y ∈ dualFlat s ↔ WithLp.toLp 2 (y, (-1 : ℝ)) ∈
      (Submodule.span ℝ ((fun x : E => WithLp.toLp 2 (x, (1 : ℝ))) '' s))ᗮ := by
  have key : ∀ x, ⟪WithLp.toLp 2 (x, (1 : ℝ)), WithLp.toLp 2 (y, (-1 : ℝ))⟫ = ⟪x, y⟫ - 1 := by
    intro x
    rw [WithLp.prod_inner_apply]
    simp [sub_eq_add_neg]
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      rw [key, h x hx, sub_self]
    | zero => simp
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  · intro h x hx
    have h1 := h _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    rw [key] at h1
    linarith

end TopComb
