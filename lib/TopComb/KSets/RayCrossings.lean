module

public import TopComb.KSets.Counting
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Simplices along a line and crossings of a ray

Let `T` be a set of `d` points of `ℝ^d` in general position and let the vector `v` not be parallel
to the hyperplane through these points. The projection along `v` maps the points of `T` to the
vertices of a simplex of dimension `d - 1`. The barycentric coordinates of the projection of a point
`x` are affine functions of `x` that are constant in the direction `v`.

A ray that starts at a point `a` meets the boundary of a simplex at most twice. If `a` lies in the
interior of the simplex, then a generic ray leaves the simplex through one facet. Otherwise it
misses the simplex, or it enters through one facet and leaves through another one. So the number of
exits exceeds the number of entries by one or zero, and this tells whether `a` lies in the simplex.

## Main results

* `TopComb.KSets.exists_simplexForms`: an equation of the hyperplane through `d` points and affine
  functions that extend the barycentric coordinates.
* `TopComb.KSets.projectedCoord`: **the barycentric coordinates after the projection along `v`**.
  `TopComb.KSets.projectedCoord_apply_point`, `TopComb.KSets.linear_projectedCoord_apply_self`,
  `TopComb.KSets.sum_projectedCoord`, `TopComb.KSets.exists_add_smul_eq_sum_projectedCoord` are
  their properties.
* `TopComb.KSets.ite_forall_pos_eq_sum_sign`: **exits and entries of a ray**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.3.
-/

@[expose] public section

noncomputable section

open Module Finset EuclideanSpace

namespace TopComb.KSets

variable {ι : Type*} {d : ℕ}

/-! ### Coordinates of a simplex -/

/-- The value of an affine form at a combination of points with sum of coefficients `1`. -/
theorem apply_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V →ᵃ[ℝ] ℝ) {T : Finset ι}
    {c : ι → ℝ} (hc : ∑ i ∈ T, c i = 1) (p : ι → V) :
    g (∑ i ∈ T, c i • p i) = ∑ i ∈ T, c i * g (p i) := by
  rw [← affineCombination_eq_linear_combination T p c hc, map_affineCombination T p c hc g,
    affineCombination_eq_linear_combination T _ c hc]
  simp

/-- **Forms of a simplex.** For a set `T` of `d` points in general position in `ℝ^d`, `d ≥ 1`, there
are an equation `f = 0` of the hyperplane through these points and affine functions `κ i`, `i ∈ T`,
whose values at a point of the hyperplane are the barycentric coordinates. -/
theorem exists_simplexForms (hd : 0 < d) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : InGeneralPosition p) {T : Finset ι} (hT : #T = d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (κ : ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      f.linear ≠ 0 ∧ (∀ i ∈ T, f (p i) = 0) ∧ (∀ i ∈ T, κ i (p i) = 1) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → κ i (p j) = 0) ∧
      (∀ x, f x = 0 → x ∈ affineSpan ℝ (p '' T)) ∧
      ∀ x, f x = 0 → ∑ i ∈ T, κ i x = 1 ∧ ∑ i ∈ T, κ i x • p i = x := by
  classical
  have hind : AffineIndependent ℝ fun i : T => p i := hp T (by omega)
  obtain ⟨f, hf, hf0⟩ := exists_sideForm hd hp hT
  obtain ⟨c, hc, hc1, hc2⟩ := hind.exists_continuousAffineMap_apply_affineCombination
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (hT.symm ▸ hd)
  let W := vectorSpan ℝ (Set.range fun i : T => p i)
  have h1 : W = LinearMap.ker f.linear := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change f.linear (p i -ᵥ p j) = 0
      rw [AffineMap.linear_apply_vsub, hf0 i i.2, hf0 j j.2, vsub_self]
    · have h2 := hind.finrank_vectorSpan (n := d - 1) (by rw [Fintype.card_coe]; omega)
      have h3 := f.linear.finrank_range_add_finrank_ker
      have h4 : 0 < finrank ℝ (LinearMap.range f.linear) := by
        refine finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 ?_)
        rwa [Ne, LinearMap.range_eq_bot]
      rw [finrank_euclideanSpace_fin] at h3
      change finrank ℝ _ ≤ finrank ℝ (vectorSpan ℝ (Set.range fun i : T => p i))
      omega
  have h2 : p '' T = Set.range fun i : T => p i := by
    ext x
    simp
  have h3 : ∀ x, f x = 0 → x ∈ affineSpan ℝ (Set.range fun i : T => p i) := fun x hx => by
    have h4 : x -ᵥ p i₀ ∈ W := by
      rw [h1, LinearMap.mem_ker, AffineMap.linear_apply_vsub, hx, hf0 i₀ hi₀, vsub_self]
    have h5 := AffineSubspace.vadd_mem_of_mem_direction
      (s := affineSpan ℝ (Set.range fun i : T => p i)) (by rwa [direction_affineSpan])
      (mem_affineSpan ℝ ⟨⟨i₀, hi₀⟩, rfl⟩)
    rwa [vsub_vadd] at h5
  let κ : ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := fun i =>
    if hi : i ∈ T then (c ⟨i, hi⟩).toAffineMap else 0
  have hκ : ∀ (i : T) x, κ i x = c i x := fun i x => by
    simp only [κ, i.2, dite_true]
    rfl
  refine ⟨f, κ, hf, hf0, fun i hi => (hκ ⟨i, hi⟩ _).trans (hc1 ⟨i, hi⟩),
    fun i hi j hj hij => (hκ ⟨i, hi⟩ _).trans (hc2 ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij ?_),
    h2 ▸ h3, fun x hx => ?_⟩
  · exact congrArg Subtype.val h
  · obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype (h3 x hx)
    have h4 : ∀ i : T, κ i (univ.affineCombination ℝ (fun i : T => p i) w) = w i := fun i =>
      (hκ i _).trans (hc w hw i)
    constructor
    · rw [← sum_coe_sort T, sum_congr rfl fun i _ => h4 i]
      exact hw
    · rw [← sum_coe_sort T, sum_congr rfl fun i _ => by rw [h4 i],
        affineCombination_eq_linear_combination _ _ _ hw]

/-! ### Coordinates after a projection -/

/-- **A barycentric coordinate after the projection along `v`**: the function `κ` on the hyperplane
`f = 0`, extended to a function that is constant in the direction `v`. -/
def projectedCoord (f κ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  κ - (κ.linear v / f.linear v) • f

section Projected

variable {f κ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} {v x : EuclideanSpace ℝ (Fin d)}

theorem projectedCoord_apply :
    projectedCoord f κ v x = κ x - κ.linear v / f.linear v * f x := by
  simp [projectedCoord]

/-- On the hyperplane `f = 0` the coordinate is not changed. -/
theorem projectedCoord_apply_point (hx : f x = 0) : projectedCoord f κ v x = κ x := by
  rw [projectedCoord_apply, hx, mul_zero, sub_zero]

/-- The coordinate is constant in the direction `v`. -/
theorem linear_projectedCoord_apply_self (hv : f.linear v ≠ 0) :
    (projectedCoord f κ v).linear v = 0 := by
  simp [projectedCoord, hv]

private theorem apply_add_smul (g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : g (x + t • w) = g x + t * g.linear w := by
  rw [add_comm x, ← vadd_eq_add, g.map_vadd, map_smul, vadd_eq_add, smul_eq_mul, add_comm]

/-- The coordinate is that of the point in which the line through `x` with the direction `v` meets
the hyperplane `f = 0`. -/
theorem projectedCoord_eq_apply_add_smul (hv : f.linear v ≠ 0) :
    f (x + (-(f x / f.linear v)) • v) = 0 ∧
      projectedCoord f κ v x = κ (x + (-(f x / f.linear v)) • v) := by
  rw [apply_add_smul, apply_add_smul, projectedCoord_apply]
  constructor <;> field_simp <;> ring

end Projected

section Simplex

variable {p : ι → EuclideanSpace ℝ (Fin d)} {T : Finset ι} {f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}
  {κ : ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ} {v : EuclideanSpace ℝ (Fin d)}

/-- The sum of the coordinates after the projection is `1`. -/
theorem sum_projectedCoord (h : ∀ x, f x = 0 → ∑ i ∈ T, κ i x = 1) (hv : f.linear v ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ i ∈ T, projectedCoord f (κ i) v x = 1 := by
  rw [sum_congr rfl fun i _ => (projectedCoord_eq_apply_add_smul hv).2]
  exact h _ (projectedCoord_eq_apply_add_smul (κ := f) hv).1

/-- Every point `x` agrees up to a multiple of `v` with the combination of the points of `T` with
the coordinates of `x`. -/
theorem exists_add_smul_eq_sum_projectedCoord (h : ∀ x, f x = 0 → ∑ i ∈ T, κ i x • p i = x)
    (hv : f.linear v ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ t : ℝ, x + t • v = ∑ i ∈ T, projectedCoord f (κ i) v x • p i := by
  refine ⟨-(f x / f.linear v), ?_⟩
  rw [sum_congr rfl fun i _ => by rw [(projectedCoord_eq_apply_add_smul hv).2]]
  exact (h _ (projectedCoord_eq_apply_add_smul (κ := f) hv).1).symm

end Simplex

/-! ### Exits and entries of a ray -/

section Ray

variable {T : Finset ι} {c μ : ι → ℝ}

/-- The ray `s ↦ (c i + s μ i)`, `s > 0`, in barycentric coordinates crosses the relative interior
of the facet opposite to the vertex `x`. -/
def CrossesFacet (T : Finset ι) (c μ : ι → ℝ) (x : ι) : Prop :=
  ∃ s > 0, c x + s * μ x = 0 ∧ ∀ i ∈ T, i ≠ x → 0 < c i + s * μ i

private theorem eq_of_exit {x y : ι} (hx : x ∈ T) (hy : y ∈ T) (hcx : 0 < c x) (hcy : 0 < c y)
    (h : CrossesFacet T c μ x) (h' : CrossesFacet T c μ y) : x = y := by
  obtain ⟨s, hs, h1, h2⟩ := h
  obtain ⟨t, ht, h3, h4⟩ := h'
  by_contra hne
  have h5 := h2 y hy (Ne.symm hne)
  have h6 := h4 x hx hne
  have h7 : μ x < 0 := by nlinarith
  have h8 : μ y < 0 := by nlinarith
  rcases le_total s t with h9 | h9 <;> nlinarith

private theorem eq_of_entry {x y : ι} (hx : x ∈ T) (hy : y ∈ T) (hcx : c x < 0) (hcy : c y < 0)
    (h : CrossesFacet T c μ x) (h' : CrossesFacet T c μ y) : x = y := by
  obtain ⟨s, hs, h1, h2⟩ := h
  obtain ⟨t, ht, h3, h4⟩ := h'
  by_contra hne
  have h5 := h2 y hy (Ne.symm hne)
  have h6 := h4 x hx hne
  have h7 : 0 < μ x := by nlinarith
  have h8 : 0 < μ y := by nlinarith
  rcases le_total s t with h9 | h9 <;> nlinarith

/-- A ray leaves the simplex after each point of the simplex. -/
private theorem exists_exit (hμ : ∑ i ∈ T, μ i = 0) (hne : ∃ i ∈ T, μ i ≠ 0)
    (hG : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c i * μ j ≠ c j * μ i) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ T, 0 < c i + t * μ i ∨ c i + t * μ i = 0 ∧ 0 < μ i) :
    ∃ x ∈ T, 0 < c x ∧ CrossesFacet T c μ x := by
  classical
  obtain ⟨i₀, hi₀, hi₀'⟩ : ∃ i ∈ T, μ i < 0 := by
    by_contra! h1
    obtain ⟨i, hi, hi'⟩ := hne
    exact hi' ((sum_eq_zero_iff_of_nonneg h1).1 hμ i hi)
  obtain ⟨x, hx, hmin⟩ := exists_min_image {i ∈ T | μ i < 0} (fun i => -c i / μ i)
    ⟨i₀, mem_filter.2 ⟨hi₀, hi₀'⟩⟩
  obtain ⟨hx, hx'⟩ := mem_filter.1 hx
  have h0 : c x + -c x / μ x * μ x = 0 := by
    rw [div_mul_cancel₀ _ hx'.ne]
    ring
  set s := -c x / μ x
  have hts : t < s := by
    rcases h x hx with h1 | h1
    · nlinarith
    · exact absurd h1.2 hx'.not_gt
  refine ⟨x, hx, by nlinarith, s, ht.trans_lt hts, h0, fun i hi hix => ?_⟩
  rcases lt_or_ge (μ i) 0 with h1 | h1
  · have h2 : s ≤ -c i / μ i := hmin i (mem_filter.2 ⟨hi, h1⟩)
    rw [le_div_iff_of_neg h1] at h2
    refine lt_of_le_of_ne (by linarith) fun h3 => hG i hi x hx hix ?_
    linear_combination μ x * h3.symm - μ i * h0
  · rcases h i hi with h2 | ⟨h2, h3⟩ <;> nlinarith

/-- If a ray leaves the simplex and does not start in the simplex, then it enters the simplex. -/
private theorem exists_entry (hG : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c i * μ j ≠ c j * μ i)
    (hc : ∀ i ∈ T, c i ≠ 0) {x : ι} (hcx : 0 < c x) (h : CrossesFacet T c μ x)
    (hneg : ∃ i ∈ T, c i < 0) : ∃ y ∈ T, c y < 0 ∧ CrossesFacet T c μ y := by
  classical
  obtain ⟨t, ht, h1, h2⟩ := h
  have hpos : ∀ i ∈ T, c i < 0 → 0 < c i + t * μ i ∧ 0 < μ i := fun i hi hi' => by
    have h3 := h2 i hi fun h => by rw [h] at hi'; exact lt_asymm hcx hi'
    exact ⟨h3, by nlinarith⟩
  obtain ⟨i₀, hi₀, hi₀'⟩ := hneg
  obtain ⟨y, hy, hmax⟩ := exists_max_image {i ∈ T | c i < 0} (fun i => -c i / μ i)
    ⟨i₀, mem_filter.2 ⟨hi₀, hi₀'⟩⟩
  obtain ⟨hy, hy'⟩ := mem_filter.1 hy
  obtain ⟨h3, h4⟩ := hpos y hy hy'
  have h0 : c y + -c y / μ y * μ y = 0 := by
    rw [div_mul_cancel₀ _ h4.ne']
    ring
  have hs : 0 < -c y / μ y := div_pos (neg_pos.2 hy') h4
  set s := -c y / μ y
  have hst : s < t := by nlinarith
  refine ⟨y, hy, hy', s, hs, h0, fun i hi hiy => ?_⟩
  rcases (hc i hi).lt_or_gt with h5 | h5
  · obtain ⟨-, h6⟩ := hpos i hi h5
    have h7 : -c i / μ i ≤ s := hmax i (mem_filter.2 ⟨hi, h5⟩)
    rw [div_le_iff₀ h6] at h7
    refine lt_of_le_of_ne (by linarith) fun h8 => hG i hi y hy hiy ?_
    linear_combination μ y * h8.symm - μ i * h0
  · have h6 : 0 ≤ c i + t * μ i := by
      rcases eq_or_ne i x with rfl | h7
      exacts [h1.ge, (h2 i hi h7).le]
    rcases le_or_gt 0 (μ i) with h7 | h7 <;> nlinarith

open scoped Classical in
/-- **Exits and entries of a ray.** Let a ray in the hyperplane `∑ i ∈ T, y i = 1` start at the
point `c` and have the direction `μ`. No coordinate of `c` is zero, and no two coordinates vanish at
the same point of the line of the ray. The point `c` is in the interior of the simplex if and only
if the number of facets through which the ray leaves the simplex is larger than the number of facets
through which it enters, and the difference is then `1`, otherwise `0`. The ray leaves the simplex
through the facet opposite to `x` if `c x > 0`, and it enters if `c x < 0`. -/
theorem ite_forall_pos_eq_sum_sign (hμ : ∑ i ∈ T, μ i = 0) (hne : ∃ i ∈ T, μ i ≠ 0)
    (hG : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c i * μ j ≠ c j * μ i) (hc : ∀ i ∈ T, c i ≠ 0) :
    (if ∀ i ∈ T, 0 < c i then 1 else 0 : ℤ) =
      ∑ x ∈ T with CrossesFacet T c μ x, ((SignType.sign (c x) : SignType) : ℤ) := by
  have h1 : ∑ x ∈ T with CrossesFacet T c μ x, ((SignType.sign (c x) : SignType) : ℤ) =
      (#{x ∈ T | CrossesFacet T c μ x ∧ 0 < c x} : ℤ) -
        #{x ∈ T | CrossesFacet T c μ x ∧ c x < 0} := by
    rw [card_filter, card_filter, sum_filter]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    by_cases h : CrossesFacet T c μ x
    · rcases (hc x hx).lt_or_gt with h1 | h1 <;> simp [h, h1, h1.not_gt]
    · simp [h]
  have h2 : #{x ∈ T | CrossesFacet T c μ x ∧ 0 < c x} ≤ 1 := card_le_one.2 fun x hx y hy => by
    obtain ⟨hx, h2, h3⟩ := mem_filter.1 hx
    obtain ⟨hy, h4, h5⟩ := mem_filter.1 hy
    exact eq_of_exit hx hy h3 h5 h2 h4
  have h3 : #{x ∈ T | CrossesFacet T c μ x ∧ c x < 0} ≤ 1 := card_le_one.2 fun x hx y hy => by
    obtain ⟨hx, h2, h3⟩ := mem_filter.1 hx
    obtain ⟨hy, h4, h5⟩ := mem_filter.1 hy
    exact eq_of_entry hx hy h3 h5 h2 h4
  rw [h1]
  split_ifs with h
  · obtain ⟨x, hx, h4, h5⟩ := exists_exit hμ hne hG le_rfl fun i hi => .inl (by simpa using h i hi)
    have h6 : 0 < #{x ∈ T | CrossesFacet T c μ x ∧ 0 < c x} :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, h5, h4⟩⟩
    have h7 : #{x ∈ T | CrossesFacet T c μ x ∧ c x < 0} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h8 => lt_asymm h8.2 (h x hx))
    omega
  · obtain ⟨i, hi, hi'⟩ : ∃ i ∈ T, c i < 0 := by
      by_contra! h4
      exact h fun i hi => lt_of_le_of_ne (h4 i hi) (hc i hi).symm
    have h4 : 0 < #{x ∈ T | CrossesFacet T c μ x ∧ 0 < c x} ↔
        0 < #{x ∈ T | CrossesFacet T c μ x ∧ c x < 0} := by
      constructor <;> intro h5 <;> obtain ⟨x, hx⟩ := card_pos.1 h5 <;>
        obtain ⟨hx, h6, h7⟩ := mem_filter.1 hx
      · obtain ⟨y, hy, h8, h9⟩ := exists_entry hG hc h7 h6 ⟨i, hi, hi'⟩
        exact card_pos.2 ⟨y, mem_filter.2 ⟨hy, h9, h8⟩⟩
      · obtain ⟨s, hs, h8, h9⟩ := h6
        obtain ⟨y, hy, h10, h11⟩ := exists_exit hμ hne hG hs.le fun j hj => by
          rcases eq_or_ne j x with rfl | hjx
          · exact .inr ⟨h8, by nlinarith⟩
          · exact .inl (h9 j hj hjx)
        exact card_pos.2 ⟨y, mem_filter.2 ⟨hy, h11, h10⟩⟩
    omega

end Ray

end TopComb.KSets
