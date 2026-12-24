module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Transvection.Basic
public import PaperLib.Analysis.BrouwerDegree.Sphere

/-!
# Maps of spheres with prescribed zeros and signs

Let `e` be a unit vector of an inner product space `V`, let `p_s`, `s ∈ S`, be finitely many
different points of the open unit ball which are orthogonal to `e`, and let `σ_s = ±1` be signs. The
vector field `F` constructed here has exactly the zeros `p_s`; near `p_s` it is the affine map with
linear part the identity on the orthogonal complement of `e` and `σ_s` on `e`. The normalized
restriction of `F` to the unit sphere of a subspace `U ∋ e` which is preserved by `F` has the degree
`∑ σ_s`, the sum over the points `p_s ∈ U`.

If a group acts orthogonally on `V`, fixes `e` and permutes the points and signs, then `F` is
equivariant, and `U` can be the fixed space of any subgroup. In this way the elements of the
Burnside ring are degree functions of self-maps of unit spheres (compare T. tom Dieck,
*Transformation Groups*, II §8 and II §10, p. 175).

* `TopComb.PinchData`: points and signs; `TopComb.PinchData.field`: the vector field;
* `TopComb.PinchData.sphereDegree_eq`: the degrees.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module
open scoped InnerProductSpace

namespace TopComb

/-- Finitely many different points in the open unit ball, orthogonal to a unit vector `e`, with
signs. The number `c` controls the size of disjoint neighbourhoods of the points. -/
structure PinchData (V S : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The unit vector. -/
  e : V
  /-- The points. -/
  pt : S → V
  /-- The signs. -/
  σ : S → ℤˣ
  /-- The scaling factor. -/
  c : ℝ
  norm_e : ‖e‖ = 1
  inner_pt : ∀ s, ⟪e, pt s⟫_ℝ = 0
  norm_pt : ∀ s, ‖pt s‖ < 1
  pos : 0 < c
  separated : ∀ s t, s ≠ t → 8 ≤ c * ‖pt s - pt t‖ ^ 2

namespace PinchData

variable {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- Finitely many different points are separated. -/
theorem exists_scale [Finite S] {p : S → V} (hp : Function.Injective p) :
    ∃ c : ℝ, 0 < c ∧ ∀ s t, s ≠ t → 8 ≤ c * ‖p s - p t‖ ^ 2 := by
  obtain ⟨M, hM⟩ := (finite_range fun q : S × S => 8 / ‖p q.1 - p q.2‖ ^ 2).bddAbove
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun s t hst => ?_⟩
  have h0 : 0 < ‖p s - p t‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hst))) 2
  exact (div_le_iff₀ h0).mp ((hM ⟨(s, t), rfl⟩).trans (le_max_left _ _))

variable (D : PinchData V S)

/-- The sign of `p_s` as a real number. -/
def sgn (s : S) : ℝ := ((D.σ s : ℤ) : ℝ)

/-- The orthogonal projection onto the complement of `e`. -/
def proj (x : V) : V := x - ⟪D.e, x⟫_ℝ • D.e

/-- The bump function at the point `p_s`. -/
def bump (s : S) (x : V) : ℝ := Real.smoothTransition (2 - D.c * ‖D.proj x - D.pt s‖ ^ 2)

/-- **The vector field** with zeros `p_s` and signs `σ_s`. -/
def field [Fintype S] (x : V) : V :=
  ∑ s, D.bump s x • (D.proj x - D.pt s) +
    (∑ s, D.bump s x * (D.sgn s * ⟪D.e, x⟫_ℝ) + 2 * (1 - ∑ s, D.bump s x)) • D.e

theorem inner_e_e : ⟪D.e, D.e⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, D.norm_e, one_pow]

theorem inner_proj (x : V) : ⟪D.e, D.proj x⟫_ℝ = 0 := by
  rw [proj, inner_sub_right, inner_smul_right, D.inner_e_e, mul_one, sub_self]

theorem proj_pt (s : S) : D.proj (D.pt s) = D.pt s := by
  rw [proj, D.inner_pt, zero_smul, sub_zero]

theorem continuous_proj : Continuous D.proj := by
  unfold proj
  fun_prop

theorem continuous_bump (s : S) : Continuous (D.bump s) := by
  have := D.continuous_proj
  exact Real.smoothTransition.continuous.comp (by fun_prop)

theorem continuous_field [Fintype S] : Continuous D.field := by
  have := D.continuous_proj
  have := D.continuous_bump
  unfold field
  fun_prop

/-- At most one bump function is different from zero. -/
theorem bump_eq_zero {s t : S} (hst : s ≠ t) {x : V} (h : D.bump s x ≠ 0) : D.bump t x = 0 := by
  by_contra h'
  have h1 {u : S} (hu : D.bump u x ≠ 0) : D.c * ‖D.proj x - D.pt u‖ ^ 2 < 2 := by
    by_contra hc
    exact hu (Real.smoothTransition.zero_of_nonpos (by linarith))
  have h2 := h1 h
  have h3 := h1 h'
  have h4 := D.separated s t hst
  have h5 := parallelogram_law_with_norm ℝ (D.proj x - D.pt s) (D.proj x - D.pt t)
  have h6 : (D.proj x - D.pt s) - (D.proj x - D.pt t) = -(D.pt s - D.pt t) := by abel
  rw [h6, norm_neg] at h5
  have h7 := mul_nonneg D.pos.le (mul_self_nonneg
    ‖(D.proj x - D.pt s) + (D.proj x - D.pt t)‖)
  have h8 := congrArg (D.c * ·) h5
  simp only [mul_add] at h8
  nlinarith

variable [Fintype S]

/-- The vector field at a point where the bump function of `p_s` does not vanish. -/
theorem field_eq {s : S} {x : V} (h : D.bump s x ≠ 0) :
    D.field x = D.bump s x • (D.proj x - D.pt s) +
      (D.bump s x * (D.sgn s * ⟪D.e, x⟫_ℝ) + 2 * (1 - D.bump s x)) • D.e := by
  have h1 (t : S) (ht : t ≠ s) : D.bump t x = 0 := D.bump_eq_zero (Ne.symm ht) h
  rw [field, Finset.sum_eq_single s (fun t _ ht => by rw [h1 t ht, zero_smul])
    fun h => (h (Finset.mem_univ s)).elim, Finset.sum_eq_single s
    (fun t _ ht => by rw [h1 t ht, zero_mul]) fun h => (h (Finset.mem_univ s)).elim,
    Finset.sum_eq_single s (fun t _ ht => h1 t ht) fun h => (h (Finset.mem_univ s)).elim]

omit [Fintype S] in
theorem sgn_ne_zero (s : S) : D.sgn s ≠ 0 := Int.cast_ne_zero.mpr (D.σ s).ne_zero

omit [Fintype S] in
/-- A combination of a vector orthogonal to `e` and `e` vanishes only if both parts vanish. -/
theorem eq_zero_of_add {y : V} (hy : ⟪D.e, y⟫_ℝ = 0) {r : ℝ} (h : y + r • D.e = 0) :
    y = 0 ∧ r = 0 := by
  have h1 := congrArg (fun z => ⟪D.e, z⟫_ℝ) h
  simp only [inner_add_right, inner_smul_right, D.inner_e_e, hy, inner_zero_right] at h1
  have hr : r = 0 := by linarith
  rw [hr, zero_smul, add_zero] at h
  exact ⟨h, hr⟩

/-- Near `p_s` the vector field is affine. -/
theorem field_eq_near {s : S} {x : V} (h : D.c * ‖D.proj x - D.pt s‖ ^ 2 ≤ 1) :
    D.field x = x + ((D.sgn s - 1) * ⟪D.e, x⟫_ℝ) • D.e - D.pt s := by
  have h1 : D.bump s x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [D.field_eq (h1.symm ▸ one_ne_zero), h1, proj]
  module

/-- **The zeros of the vector field** are the points `p_s`. -/
theorem field_eq_zero_iff (x : V) : D.field x = 0 ↔ ∃ s, D.pt s = x := by
  constructor
  · intro h
    by_cases hs : ∃ s, D.bump s x ≠ 0
    · obtain ⟨s, hs⟩ := hs
      rw [D.field_eq hs] at h
      obtain ⟨h1, h2⟩ := D.eq_zero_of_add (by
        rw [inner_smul_right, inner_sub_right, D.inner_proj, D.inner_pt, sub_zero, mul_zero]) h
      have h3 : D.proj x - D.pt s = 0 := (smul_eq_zero.mp h1).resolve_left hs
      have h4 : D.bump s x = 1 := by
        rw [bump, h3, norm_zero]
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      rw [h4] at h2
      have h5 : ⟪D.e, x⟫_ℝ = 0 := by
        have h6 : D.sgn s * ⟪D.e, x⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp h6).resolve_left (D.sgn_ne_zero s)
      refine ⟨s, ?_⟩
      rw [proj, h5, zero_smul, sub_zero] at h3
      exact (sub_eq_zero.mp h3).symm
    · push Not at hs
      have h1 : D.field x = 0 + (2 : ℝ) • D.e := by
        rw [field, Finset.sum_eq_zero fun s _ => by rw [hs s, zero_smul],
          Finset.sum_eq_zero fun s _ => by rw [hs s, zero_mul],
          Finset.sum_eq_zero fun s _ => hs s]
        norm_num
      rw [h1] at h
      exact absurd (D.eq_zero_of_add (inner_zero_right _) h).2 two_ne_zero
  · rintro ⟨s, rfl⟩
    rw [D.field_eq_near (s := s) (by rw [D.proj_pt, sub_self, norm_zero]; norm_num), D.inner_pt,
      mul_zero, zero_smul, add_zero, sub_self]

/-- The vector field has no zeros of norm one. -/
theorem field_ne_zero {x : V} (hx : ‖x‖ = 1) : D.field x ≠ 0 := fun h => by
  obtain ⟨s, rfl⟩ := (D.field_eq_zero_iff x).mp h
  exact (D.norm_pt s).ne hx

/-- **The degree of the normalized vector field** on the unit sphere of a subspace `U` is the sum of
the signs of the points in `U`. -/
theorem sphereDegree_eq (U : Submodule ℝ V) [FiniteDimensional ℝ U] [Nontrivial U] (he : D.e ∈ U)
    (hU : ∀ x ∈ U, D.field x ∈ U) [DecidablePred fun s => D.pt s ∈ U]
    (ψ : C(sphere (0 : U) 1, sphere (0 : U) 1))
    (hψ : ∀ x, ((ψ x : U) : V) = ‖D.field (x : U)‖⁻¹ • D.field (x : U)) :
    ψ.sphereDegree = ∑ s with D.pt s ∈ U, (D.σ s : ℤ) := by
  classical
  let f : U → U := fun x => ⟨D.field x, hU x x.2⟩
  have hf : Continuous f := (D.continuous_field.comp continuous_subtype_val).subtype_mk _
  have hf0 (x : U) (hx : x ∈ sphere (0 : U) 1) : f x ≠ 0 := fun h =>
    D.field_ne_zero (x := x) (mem_sphere_zero_iff_norm.mp hx) (congrArg Subtype.val h)
  let φ : U → U := fun x => ‖f x‖⁻¹ • f x
  have hφc : ContinuousOn φ (sphere (0 : U) 1) :=
    (hf.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr (hf0 x hx)).smul hf.continuousOn
  have hφm : MapsTo φ (sphere (0 : U) 1) (sphere (0 : U) 1) := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf0 x hx))]
  have h1 := BrouwerDegree.brouwerDegree_ball_eq_sphereDegree_of_norm_normalized_sub_lt
    (f := f) (φ := φ) one_pos hf.continuousOn hf0 hφc hφm fun x hx => by
      rw [mem_sphere_zero_iff_norm.mp hx, inv_one, one_smul, sub_self, norm_zero]
      exact two_pos
  have h2 : BrouwerDegree.sphereMapOfMapsTo φ hφc hφm = ψ :=
    ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (hψ x).symm)
  rw [h2] at h1
  let l : U →L[ℝ] ℝ := (innerSL ℝ D.e).comp U.subtypeL
  let eU : U := ⟨D.e, he⟩
  let L (s : S) : U →L[ℝ] U := .id ℝ U + ((D.sgn s - 1) • l).smulRight eU
  have hdet (s : S) : (L s).det = D.sgn s := by
    have h3 : ((L s : U →L[ℝ] U) : U →ₗ[ℝ] U) =
        LinearMap.transvection (((D.sgn s - 1) • l : U →L[ℝ] ℝ) : U →ₗ[ℝ] ℝ) eU := rfl
    rw [ContinuousLinearMap.det, h3, LinearMap.transvection.det]
    change 1 + (D.sgn s - 1) * ⟪D.e, D.e⟫_ℝ = _
    rw [D.inner_e_e]
    ring
  have hder (s : S) (hs : D.pt s ∈ U) : HasFDerivAt f (L s) ⟨D.pt s, hs⟩ := by
    have h3 : HasFDerivAt (fun x : U => L s x - ⟨D.pt s, hs⟩) (L s) ⟨D.pt s, hs⟩ :=
      (L s).hasFDerivAt.sub_const _
    refine h3.congr_of_eventuallyEq ?_
    have hc : Continuous fun x : U => D.c * ‖D.proj x - D.pt s‖ ^ 2 := by
      have := D.continuous_proj
      fun_prop
    have h4 : ∀ᶠ x : U in 𝓝 ⟨D.pt s, hs⟩, D.c * ‖D.proj x - D.pt s‖ ^ 2 < 1 := by
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      change D.c * ‖D.proj (D.pt s) - D.pt s‖ ^ 2 < 1
      rw [D.proj_pt, sub_self, norm_zero]
      norm_num
    filter_upwards [h4] with x hx
    exact Subtype.ext (D.field_eq_near hx.le)
  have hpt : Function.Injective D.pt := fun s t hst => by
    by_contra hne
    have := D.separated s t hne
    rw [hst, sub_self, norm_zero] at this
    norm_num at this
  let f' : U → U →L[ℝ] U := fun x => if h : ∃ s, D.pt s = x then L h.choose else 0
  have hf' (s : S) (hs : D.pt s ∈ U) : f' ⟨D.pt s, hs⟩ = L s := by
    have h : ∃ t, D.pt t = ((⟨D.pt s, hs⟩ : U) : V) := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (congrArg L (hpt h.choose_spec))
  have hz (x : U) (hx : f x = 0) : ∃ (s : S) (hs : D.pt s ∈ U), ⟨D.pt s, hs⟩ = x := by
    obtain ⟨s, hs⟩ := (D.field_eq_zero_iff (x : V)).mp (congrArg Subtype.val hx)
    exact ⟨s, hs ▸ x.2, Subtype.ext hs⟩
  have hp : (0 : U) ∉ f '' frontier (ball 0 1) := by
    rintro ⟨x, hx, hx0⟩
    exact hf0 x (frontier_ball_subset_sphere hx) hx0
  have hd1 : ∀ x ∈ ball (0 : U) 1, f x = 0 → HasFDerivAt f (f' x) x := fun x _ hx => by
    obtain ⟨s, hs, rfl⟩ := hz x hx
    rw [hf']
    exact hder s hs
  have hd2 : ∀ x ∈ ball (0 : U) 1, f x = 0 → (f' x).det ≠ 0 := fun x _ hx => by
    obtain ⟨s, hs, rfl⟩ := hz x hx
    rw [hf', hdet]
    exact D.sgn_ne_zero s
  rw [← h1, TauCeti.brouwerDegree_eq_sum_sign_det isOpen_ball isBounded_ball hf.continuousOn hp hd1
    hd2]
  symm
  refine Finset.sum_bij (fun s hs => ⟨D.pt s, (Finset.mem_filter.mp hs).2⟩) (fun s hs => ?_)
    (fun s _ t _ h => hpt (congrArg Subtype.val h)) (fun x hx => ?_) fun s hs => ?_
  · rw [Finite.mem_toFinset]
    exact ⟨mem_ball_zero_iff.mpr (D.norm_pt s),
      Subtype.ext ((D.field_eq_zero_iff _).mpr ⟨s, rfl⟩)⟩
  · obtain ⟨s, hs, rfl⟩ := hz x ((Finite.mem_toFinset _).mp hx).2
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, rfl⟩
  · rw [hf', hdet, sgn]
    rcases Int.units_eq_one_or (D.σ s) with h | h <;> rw [h] <;> simp

end PinchData

end TopComb
