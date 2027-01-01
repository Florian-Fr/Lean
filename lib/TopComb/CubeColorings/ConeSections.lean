module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination

/-!
# Positive cones of finite families of vectors

Hyperplane sections of the positive cone of finitely many vectors, and the position of a generic
point in such a cone for a family with one linear relation. The results are used for the radial
chains of H. Wu and N. Yang, arXiv:2607.19276, Section 5.3.

## Main results

* `TopComb.CubeColorings.hyperplane_inter_hull`,
  `TopComb.CubeColorings.image_convexHull_scaledGenerator`,
  `TopComb.CubeColorings.linearIndepOn_iff_affineIndependent`: Lemma 5.2 of arXiv:2607.19276, for
  every linear form that is positive on the generators.
* `TopComb.CubeColorings.exists_two_zero_coordinates`: a generic fibre of a linear map with a kernel
  of dimension one meets exactly two facets of the positive orthant.
* `TopComb.CubeColorings.exists_two_facets_of_mem_cone`: a generic point of the positive cone of a
  family with one linear relation lies in the cones of exactly two of the families that are obtained
  by leaving out one vector.
-/

@[expose] public section

open Module Set

namespace TopComb.CubeColorings

variable {I : Type*} [Finite I]

/-- An affine line that starts in the positive orthant leaves it in the positive direction if some
coordinate decreases. -/
private theorem exists_last (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (h : ∃ i, b i < 0) :
    ∃ q, 0 ≤ q ∧ (∃ i, b i < 0 ∧ a i + b i * q = 0) ∧
      ∀ i, b i < 0 → ∀ x, 0 ≤ a i + b i * x → x ≤ a i / -b i ∧ q ≤ a i / -b i := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => b i < 0)
    (fun i => a i / -b i) (let ⟨i, hi⟩ := h; ⟨i, by simpa using hi⟩)
  have hi : b i < 0 := by simpa using hi
  refine ⟨a i / -b i, div_nonneg (ha i) (by linarith), ⟨i, hi, ?_⟩, fun k hk x hx => ⟨?_, ?_⟩⟩
  · rw [mul_div_assoc', div_neg, mul_div_cancel_left₀ _ hi.ne, add_neg_cancel]
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · exact hm k (by simpa using hk)

/-- The part of the line `x ↦ a + x b` in the orthant is a segment that contains `x = 0`. A
coordinate that decreases is zero at the last point, and one that increases is zero at the first
point. -/
theorem exists_segment (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (h₁ : ∃ i, 0 < b i) (h₂ : ∃ i, b i < 0) :
    ∃ p q : ℝ, p ≤ 0 ∧ 0 ≤ q ∧ (∀ x, (∀ i, 0 ≤ a i + b i * x) ↔ p ≤ x ∧ x ≤ q) ∧
      (∃ k, 0 < b k ∧ a k + b k * p = 0) ∧ ∃ i, b i < 0 ∧ a i + b i * q = 0 := by
  obtain ⟨q, hq0, ⟨i, hi, hiq⟩, hq⟩ := exists_last a b ha h₂
  obtain ⟨p, hp0, ⟨k, hk, hkp⟩, hp⟩ := exists_last a (fun i => -b i) ha
    (h₁.imp fun i hi => neg_lt_zero.2 hi)
  refine ⟨-p, q, by linarith, hq0, fun x => ⟨fun hx => ⟨?_, ?_⟩, fun hx m => ?_⟩,
    ⟨k, by linarith, by linarith⟩, i, hi, hiq⟩
  · have := hx k
    nlinarith
  · have := hx i
    nlinarith
  · rcases lt_trichotomy (b m) 0 with h | h | h
    · have h3 := (hq m h 0 (by simpa using ha m)).2
      rw [le_div_iff₀ (by linarith)] at h3
      nlinarith
    · simpa [h] using ha m
    · have h3 := (hp m (by linarith) 0 (by simpa using ha m)).2
      rw [le_div_iff₀ (by linarith)] at h3
      nlinarith

/-- If the line starts in the interior of the orthant, then it meets the boundary of the orthant in
exactly two points of the orthant. -/
theorem exists_two_boundary_points (a b : I → ℝ) (ha : ∀ i, 0 < a i) (h₁ : ∃ i, 0 < b i)
    (h₂ : ∃ i, b i < 0) : ∃ p q : ℝ, p ≠ q ∧
      ∀ x, ((∀ i, 0 ≤ a i + b i * x) ∧ ∃ i, a i + b i * x = 0) ↔ x = p ∨ x = q := by
  obtain ⟨p, q, hp0, hq0, h, ⟨k, hk, hkp⟩, i, hi, hiq⟩ :=
    exists_segment a b (fun i => (ha i).le) h₁ h₂
  have hp : p < 0 := hp0.lt_of_ne fun h => by simp [h, (ha k).ne'] at hkp
  have hq : 0 < q := hq0.lt_of_ne fun h => by simp [← h, (ha i).ne'] at hiq
  refine ⟨p, q, (hp.trans hq).ne, fun x => ⟨fun ⟨hx, m, hm⟩ => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (h x).1 hx
    by_contra! h3
    have h4 := lt_of_le_of_ne h1 h3.1.symm
    have h5 := lt_of_le_of_ne h2 h3.2
    have h6 := (h p).2 ⟨le_rfl, by linarith⟩ m
    have h7 := (h q).2 ⟨by linarith, le_rfl⟩ m
    have h8 := ha m
    have h9 : b m = 0 := le_antisymm (by nlinarith) (by nlinarith)
    simp [h9, h8.ne'] at hm
  · rintro (rfl | rfl)
    · exact ⟨(h x).2 ⟨le_rfl, by linarith⟩, k, hkp⟩
    · exact ⟨(h x).2 ⟨by linarith, le_rfl⟩, i, hiq⟩

/-- **Generic fibres of a linear map with a kernel of dimension one.** Let `L` be a linear map on
`ℝᴵ` whose kernel is spanned by a vector with a positive and a negative coordinate. Let the vector
`y` be the image of a vector with nonnegative coordinates, and assume that no such vector in the
fibre of `y` has two coordinates zero. Then there are exactly two indices `m` such that the fibre
contains a vector with nonnegative coordinates and the coordinate `m` zero. -/
theorem exists_two_zero_coordinates {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : (I → ℝ) →ₗ[ℝ] M) {ξ : I → ℝ} (hξ : L ξ = 0) (hker : ∀ η, L η = 0 → ∃ x : ℝ, x • ξ = η)
    (h₁ : ∃ i, 0 < ξ i) (h₂ : ∃ i, ξ i < 0) {y : M} (hy : ∃ t, (∀ i, 0 ≤ t i) ∧ L t = y)
    (hg : ∀ t, (∀ i, 0 ≤ t i) → L t = y → ∀ i k, t i = 0 → t k = 0 → i = k) :
    ∃ i k, i ≠ k ∧ ∀ m, (∃ t, (∀ i, 0 ≤ t i) ∧ L t = y ∧ t m = 0) ↔ m = i ∨ m = k := by
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨p, q, hp0, hq0, h, ⟨k, hk, hkp⟩, i, hi, hiq⟩ := exists_segment c ξ hc h₁ h₂
  have hL : ∀ x : ℝ, L (c + x • ξ) = L c := fun x => by
    rw [map_add, map_smul, hξ, smul_zero, add_zero]
  have he : ∀ (x : ℝ) m, (c + x • ξ) m = c m + ξ m * x := fun x m => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hpm : ∀ m, 0 ≤ (c + p • ξ) m := fun m => he p m ▸ (h p).2 ⟨le_rfl, hp0.trans hq0⟩ m
  have hqm : ∀ m, 0 ≤ (c + q • ξ) m := fun m => he q m ▸ (h q).2 ⟨hp0.trans hq0, le_rfl⟩ m
  have hgp := fun m hm => hg _ hpm (hL p) m k hm (he p k ▸ hkp)
  have hgq := fun m hm => hg _ hqm (hL q) m i hm (he q i ▸ hiq)
  refine ⟨k, i, fun h => by rw [h] at hk; linarith, fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, hty, hm⟩
    obtain ⟨x, hx⟩ := hker (t - c) (by rw [map_sub, hty, sub_self])
    obtain rfl : t = c + x • ξ := by rw [hx, add_sub_cancel]
    obtain ⟨hpx, hxq⟩ := (h x).1 fun i => he x i ▸ ht i
    rw [he] at hm
    have h6 := he p m ▸ hpm m
    have h7 := he q m ▸ hqm m
    rcases hpx.eq_or_lt with rfl | hpx
    · exact Or.inl (hgp m (by rw [he, hm]))
    · refine Or.inr (hgq m ?_)
      rw [he]
      rcases hxq.eq_or_lt with rfl | hxq
      · exact hm
      · have h9 : ξ m = 0 := le_antisymm (by nlinarith) (by nlinarith)
        rw [h9] at hm ⊢
        simpa using hm
  · rintro (rfl | rfl)
    · exact ⟨_, hpm, hL p, he p m ▸ hkp⟩
    · exact ⟨_, hqm, hL q, he q m ▸ hiq⟩

section Cones

variable {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V] {v : κ → V}

/-- The positive cone of a finite family. -/
theorem mem_hull_range_iff {x : V} : x ∈ PointedCone.hull ℝ (range v) ↔
    ∃ c : κ → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ => ⟨fun i => c i, fun i => (c i).2, hc⟩,
    fun ⟨c, hc, h⟩ => ⟨fun i => ⟨c i, hc i⟩, h⟩⟩

/-- If `0` is not in the convex hull of the family, then a linear relation has a positive
coefficient. -/
theorem exists_pos_of_sum_smul_eq_zero (h0 : 0 ∉ convexHull ℝ (range v)) {ξ : κ → ℝ} (hξ : ξ ≠ 0)
    (h : ∑ i, ξ i • v i = 0) : ∃ i, 0 < ξ i := by
  by_contra! hneg
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hξ
  have hs : 0 < ∑ i, -ξ i := Finset.sum_pos' (fun i _ => neg_nonneg.2 (hneg i))
    ⟨m, Finset.mem_univ _, neg_pos.2 ((hneg m).lt_of_ne hm)⟩
  refine h0 ?_
  have h1 := (convex_convexHull ℝ (range v)).sum_mem (t := Finset.univ)
    (w := fun i => (∑ i, -ξ i)⁻¹ * -ξ i) (z := v)
    (fun i _ => mul_nonneg (inv_nonneg.2 hs.le) (neg_nonneg.2 (hneg i)))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne'])
    fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  simpa [mul_smul, ← Finset.smul_sum, h] using h1

/-- **Generic points of the cone of a family with one linear relation.** Let `0` be not in the
convex hull of the vectors `v i`, and let the rank of the family be smaller by one than their
number. Let `y` be a point of the positive cone of the family that is not a combination of the
vectors with nonnegative coefficients two of which are zero. Then `y` lies in the positive cones of
exactly two of the families that are obtained by leaving out one vector. -/
theorem exists_two_facets_of_mem_cone (hrank : finrank ℝ (Submodule.span ℝ (range v)) + 1 =
    Fintype.card κ) (h0 : 0 ∉ convexHull ℝ (range v)) {y : V}
    (hy : y ∈ PointedCone.hull ℝ (range v))
    (hg : ∀ t : κ → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i • v i = y → ∀ i k, t i = 0 → t k = 0 → i = k) :
    ∃ i k, i ≠ k ∧ ∀ m, (∃ t : κ → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i • v i = y ∧ t m = 0) ↔
      m = i ∨ m = k := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℝ v)
  rw [Fintype.range_linearCombination, finrank_fintype_fun_eq_card, ← hrank] at h1
  have h1 : finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ v)) = 1 := by omega
  obtain ⟨⟨ξ, hξ⟩, hξ0, hker⟩ := finrank_eq_one_iff'.1 h1
  have hξ1 : ξ ≠ 0 := fun h => hξ0 (Subtype.ext h)
  have hξ2 : ∑ i, ξ i • v i = 0 := hξ
  refine exists_two_zero_coordinates (Fintype.linearCombination ℝ v) hξ
    (fun η hη => (hker ⟨η, hη⟩).imp fun c hc => congrArg Subtype.val hc)
    (exists_pos_of_sum_smul_eq_zero h0 hξ1 hξ2) ?_ (mem_hull_range_iff.1 hy) hg
  exact (exists_pos_of_sum_smul_eq_zero h0 (neg_ne_zero.2 hξ1) (by simp [hξ2])).imp
    fun i hi => neg_pos.1 hi

/-! ### Sections of a positive cone -/

section Section

variable (v) (s : Set κ) (f : V →ₗ[ℝ] ℝ)

/-- The generators of a positive cone, scaled to the hyperplane where the linear form `f` is `1`. -/
noncomputable def scaledGenerator (i : κ) : V := (f (v i))⁻¹ • v i

variable {v s f}

omit [Fintype κ] in
theorem apply_scaledGenerator (hf : ∀ i, 0 < f (v i)) (i : κ) : f (scaledGenerator v f i) = 1 := by
  rw [scaledGenerator, map_smul, smul_eq_mul, inv_mul_cancel₀ (hf i).ne']

private theorem mem_hull_image_iff {x : V} : x ∈ PointedCone.hull ℝ (v '' s) ↔
    ∃ c : κ → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i ∉ s, c i = 0) ∧ ∑ i, c i • v i = x := by
  classical
  constructor
  · intro hx
    rw [image_eq_range, mem_hull_range_iff] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    refine ⟨fun i => if h : i ∈ s then c ⟨i, h⟩ else 0, fun i => ?_,
      fun i hi => dite_eq_right hi, ?_⟩
    · dsimp only
      split_ifs
      exacts [hc _, le_rfl]
    · rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s)]
      simp +contextual [Subtype.prop, Finset.sum_eq_zero]
  · rintro ⟨c, hc, hs, rfl⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ (⟨c i, hc i⟩ : NNReal) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
    · rw [hs i hi, zero_smul]
      exact zero_mem _

/-- **Hyperplane sections of a positive cone** (first part of Lemma 5.2 of arXiv:2607.19276). Let
the linear form `f` be positive on the vectors `v i`. For every set `s` of indices the hyperplane
`f = 1` meets the positive cone of the vectors `v i`, `i ∈ s`, in the convex hull of the vectors
`v i / f (v i)`, `i ∈ s`. -/
theorem hyperplane_inter_hull (hf : ∀ i, 0 < f (v i)) :
    {x | f x = 1} ∩ (PointedCone.hull ℝ (v '' s) : Set V) =
      convexHull ℝ (scaledGenerator v f '' s) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨c, hc, hs, rfl⟩ := mem_hull_image_iff.1 hx'
    have h1 : ∑ i, c i • v i = ∑ i ∈ Finset.univ.filter fun i => c i ≠ 0,
        (c i * f (v i)) • scaledGenerator v f i := by
      rw [Finset.sum_filter_of_ne]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [scaledGenerator, smul_smul, mul_assoc, mul_inv_cancel₀ (hf i).ne', mul_one]
      · rintro i - h h'
        exact h (by rw [h', zero_mul, zero_smul])
    rw [h1]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (hc i) (hf i).le) ?_ fun i hi =>
      subset_convexHull ℝ _ ⟨i, by_contra fun h => (Finset.mem_filter.1 hi).2 (hs i h), rfl⟩
    rw [Finset.sum_filter_of_ne (p := fun i => c i ≠ 0) fun i _ h h' => h (by rw [h', zero_mul])]
    simpa using hx
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨apply_scaledGenerator hf i, Submodule.smul_mem _ (⟨_, (inv_pos.2 (hf i)).le⟩ : NNReal)
      (PointedCone.subset_hull ⟨i, hi, rfl⟩)⟩
  · exact ((convex_singleton (1 : ℝ)).linear_preimage f).inter (PointedCone.convex _)

/-- **Sections of a positive cone by the unit sphere** (second part of Lemma 5.2 of
arXiv:2607.19276): the radial projection maps the convex hull of the vectors `v i / f (v i)`,
`i ∈ s`, onto the intersection of the unit sphere with the positive cone of the vectors `v i`,
`i ∈ s`. -/
theorem image_convexHull_scaledGenerator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : κ → V} {f : V →ₗ[ℝ] ℝ} (hf : ∀ i, 0 < f (v i)) :
    (fun y => ‖y‖⁻¹ • y) '' convexHull ℝ (scaledGenerator v f '' s) =
      Metric.sphere 0 1 ∩ (PointedCone.hull ℝ (v '' s) : Set V) := by
  rw [← hyperplane_inter_hull hf]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    have h0 : y ≠ 0 := by
      rintro rfl
      exact zero_ne_one ((map_zero f).symm.trans hy)
    exact ⟨by simp [norm_smul, h0], Submodule.smul_mem _ ⟨_, inv_nonneg.2 (norm_nonneg y)⟩ hy'⟩
  · rintro x ⟨hx, hx'⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    obtain ⟨c, hc, -, rfl⟩ := mem_hull_image_iff.1 hx'
    have hpos : 0 < f (∑ i, c i • v i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      refine (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hf i).le).lt_of_ne' fun h => ?_
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hc i) (hf i).le] at h
      rw [Finset.sum_eq_zero fun i hi => by
        rw [(mul_eq_zero.1 (h i hi)).resolve_right (hf i).ne', zero_smul], norm_zero] at hx1
      exact zero_ne_one hx1
    refine ⟨(f (∑ i, c i • v i))⁻¹ • ∑ i, c i • v i, ⟨?_, ?_⟩, ?_⟩
    · change f _ = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · exact Submodule.smul_mem _ ⟨_, (inv_pos.2 hpos).le⟩ hx'
    · simp only
      rw [norm_smul, hx1, mul_one, norm_inv, Real.norm_of_nonneg hpos.le, inv_inv, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]

omit [Fintype κ] in
/-- **Linear and affine independence** (third part of Lemma 5.2 of arXiv:2607.19276): the vectors
`v i`, `i ∈ s`, are linearly independent if and only if the points `v i / f (v i)`, `i ∈ s`, are
affinely independent. -/
theorem linearIndepOn_iff_affineIndependent (hf : ∀ i, 0 < f (v i)) :
    LinearIndepOn ℝ v s ↔ AffineIndependent ℝ fun i : s => scaledGenerator v f i := by
  have h1 : LinearIndepOn ℝ v s ↔ LinearIndependent ℝ fun i : s => scaledGenerator v f i :=
    (LinearIndependent.units_smul_iff
      (fun i : s => v i) fun i => Units.mk0 _ (inv_ne_zero (hf i).ne')).symm
  rw [h1]
  refine ⟨fun h => h.affineIndependent, fun h => ?_⟩
  rw [linearIndependent_iff']
  intro t c hc
  refine affineIndependent_iff.1 h t c ?_ hc
  have h2 := congrArg f hc
  simpa only [map_sum, map_smul, apply_scaledGenerator hf, smul_eq_mul, mul_one, map_zero] using h2

end Section

end Cones

end TopComb.CubeColorings
