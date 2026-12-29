module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Faces of the convex hull of points in general position

Let `p i`, `i ∈ S`, be finitely many points of a space of dimension `d`. A set `σ ⊆ S` is
*supported* if some linear functional has its maximum on the points at the points `p i`, `i ∈ σ`,
and is not constant on the points. It is *exact* if the maximum is attained only at these points.

Let `v ∈ S`. The faces of the hull of the points `p i`, `i ∈ S \\ {v}`, that are not faces of the
hull of all points are the faces that are visible from `p v`. If all sets of at most `k` indices are
exact and `d = 2 k`, then these visible faces with `k + 1` vertices are the missing faces with
`k + 1` vertices of the link of `v`. This is shown by looking at affine relations between at most
`2 k + 2` points.

* `TopComb.NearlyNeighborly.exists_small_relation`: an affine relation between more than `d + 2`
  points can be replaced by one with fewer points and the same signs.
* `TopComb.NearlyNeighborly.IsExactOn.insert_erase`: visible faces.
* `TopComb.NearlyNeighborly.isSupportedOn_erase_of_forall`: a set `s` with `k + 1` indices is
  visible or a face if `s \\ {i} ∪ {v}` is exact for all `i ∈ s`.
* `TopComb.NearlyNeighborly.isSupportedOn_of_forall_erase`: there are no missing faces with `k + 2`
  vertices.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 4.
-/

@[expose] public section

open Finset

namespace TopComb.NearlyNeighborly

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E} {S σ τ : Finset ι}

/-- Some linear functional has its maximum on the points `p i`, `i ∈ S`, at the points with indices
in `σ`, and is not constant on the points. -/
def IsSupportedOn (p : ι → E) (S σ : Finset ι) : Prop :=
  σ ⊆ S ∧ ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ i ∈ S, l (p i) ≤ c) ∧ (∀ i ∈ σ, l (p i) = c) ∧
    ∃ i ∈ S, l (p i) < c

/-- Some linear functional has its maximum on the points `p i`, `i ∈ S`, exactly at the points with
indices in `σ`. -/
def IsExactOn (p : ι → E) (S σ : Finset ι) : Prop :=
  σ ⊆ S ∧ ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ i ∈ σ, l (p i) = c) ∧ ∀ i ∈ S, i ∉ σ → l (p i) < c

/-- Any `d + 1` of the points are affinely independent. -/
def IsGenericOn (p : ι → E) (S : Finset ι) : Prop :=
  ∀ s ⊆ S, #s ≤ Module.finrank ℝ E + 1 → AffineIndependent ℝ fun i : s => p i

/-- An affine relation between the points `p i`, `i ∈ S`. -/
def IsRelationOn (p : ι → E) (S : Finset ι) (w : ι → ℝ) : Prop :=
  ∑ i ∈ S, w i = 0 ∧ ∑ i ∈ S, w i • p i = 0

theorem IsRelationOn.sum_mul_eq_zero {w : ι → ℝ} (h : IsRelationOn p S w) (l : StrongDual ℝ E)
    (c : ℝ) : ∑ i ∈ S, w i * (l (p i) - c) = 0 := by
  have h1 : ∑ i ∈ S, w i * l (p i) = 0 := by
    have h2 := congrArg l h.2
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, h1, ← sum_mul, h.1, zero_mul, sub_zero]

theorem IsRelationOn.neg {w : ι → ℝ} (h : IsRelationOn p S w) :
    IsRelationOn p S fun i => -w i := by
  refine ⟨?_, ?_⟩
  · rw [sum_neg_distrib, h.1, neg_zero]
  · simp_rw [neg_smul]
    rw [sum_neg_distrib, h.2, neg_zero]

/-- A relation whose positive coefficients belong to an exact set `σ` has all its nonzero
coefficients in `σ`. -/
theorem IsExactOn.mem_of_ne_zero {w : ι → ℝ} (hσ : IsExactOn p S σ) (h : IsRelationOn p S w)
    (hpos : ∀ i ∈ S, 0 < w i → i ∈ σ) {i : ι} (hi : i ∈ S) (hw : w i ≠ 0) : i ∈ σ := by
  obtain ⟨-, l, c, h0, h1⟩ := hσ
  by_contra hiσ
  have hle : ∀ j ∈ S, l (p j) - c ≤ 0 := fun j hj => by
    by_cases hjσ : j ∈ σ
    · exact (sub_eq_zero.2 (h0 j hjσ)).le
    · exact (sub_neg.2 (h1 j hj hjσ)).le
  have hterm : ∀ j ∈ S, 0 ≤ w j * (l (p j) - c) := fun j hj => by
    by_cases hjσ : j ∈ σ
    · rw [h0 j hjσ, sub_self, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 fun h2 => hjσ (hpos j hj h2)) (hle j hj)
  have h2 := (sum_eq_zero_iff_of_nonneg hterm).1 (h.sum_mul_eq_zero l c) i hi
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hw h3
  · exact (sub_neg.2 (h1 i hi hiσ)).ne h3

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem IsGenericOn.mono (h : IsGenericOn p S) (hτ : τ ⊆ S) : IsGenericOn p τ :=
  fun s hs => h s (hs.trans hτ)

omit [DecidableEq ι] in
/-- For points in general position a relation between at most `d + 1` points is trivial. -/
theorem IsGenericOn.eq_zero (hg : IsGenericOn p S) {w : ι → ℝ} (h : IsRelationOn p S w)
    (hτ : τ ⊆ S) (hc : #τ ≤ Module.finrank ℝ E + 1) (hw : ∀ i ∈ S, w i ≠ 0 → i ∈ τ) {i : ι}
    (hi : i ∈ S) : w i = 0 := by
  by_contra hne
  have h0 : ∀ i ∈ S, i ∉ τ → w i = 0 := fun j hj hjτ => by_contra fun h2 => hjτ (hw j hj h2)
  have h1 := affineIndependent_iff.1 (hg τ hτ hc) univ (fun i : τ => w i)
    (by rw [sum_coe_sort τ w, sum_subset hτ fun j hj hjτ => h0 j hj hjτ]; exact h.1)
    (by
      rw [sum_coe_sort τ fun i => w i • p i,
        sum_subset hτ fun j hj hjτ => by rw [h0 j hj hjτ, zero_smul]]
      exact h.2)
  exact hne (h1 ⟨i, hw i hi hne⟩ (mem_univ _))

omit [DecidableEq ι] in
/-- For points in general position a nontrivial relation cannot have its positive coefficients in an
exact set with at most `d + 1` elements. -/
theorem IsExactOn.false_of_pos (hσ : IsExactOn p S σ) (hg : IsGenericOn p S) {w : ι → ℝ}
    (h : IsRelationOn p S w) (hc : #σ ≤ Module.finrank ℝ E + 1)
    (hpos : ∀ i ∈ S, 0 < w i → i ∈ σ) (hne : ∃ i ∈ S, w i ≠ 0) : False := by
  obtain ⟨i, hi, hw⟩ := hne
  exact hw (hg.eq_zero h hσ.1 hc (fun j hj h2 => hσ.mem_of_ne_zero h hpos hj h2) hi)

/-- **Small relations.** From a nontrivial affine relation between points one can pass to a
nontrivial relation between at most `d + 2` of the points such that no coefficient gets the
opposite sign or becomes different from zero. -/
theorem exists_small_relation [FiniteDimensional ℝ E] {w : ι → ℝ} (h : IsRelationOn p S w)
    (hne : ∃ i ∈ S, w i ≠ 0) : ∃ w' : ι → ℝ, IsRelationOn p S w' ∧ (∃ i ∈ S, w' i ≠ 0) ∧
      (∀ i, 0 < w' i → 0 < w i) ∧ (∀ i, w' i < 0 → w i < 0) ∧
      #{i ∈ S | w' i ≠ 0} ≤ Module.finrank ℝ E + 2 := by
  induction hn : #{i ∈ S | w i ≠ 0} using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases hsmall : n ≤ Module.finrank ℝ E + 2
  · exact ⟨w, h, hne, fun _ h => h, fun _ h => h, hn.le.trans hsmall⟩
  set T : Finset ι := {i ∈ S | w i ≠ 0} with hT
  obtain ⟨e, heS, he⟩ := hne
  have heT : e ∈ T := mem_filter.2 ⟨heS, he⟩
  -- a relation without `e`
  obtain ⟨u, hu, hu0, hune⟩ : ∃ u : ι → ℝ, IsRelationOn p S u ∧ (∀ i, i ∉ T.erase e → u i = 0) ∧
      ∃ i ∈ T, 0 < w i * u i := by
    have h1 : ¬LinearIndependent ℝ fun i : T.erase e => (p i, (1 : ℝ)) := fun h1 => by
      have h2 := h1.fintype_card_le_finrank
      rw [Fintype.card_coe, card_erase_of_mem heT, Module.finrank_prod, Module.finrank_self,
        hn] at h2
      omega
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h1
    set u : ι → ℝ := fun j => if hj : j ∈ T.erase e then g ⟨j, hj⟩ else 0 with hu
    have hu0 : ∀ j, j ∉ T.erase e → u j = 0 := fun j hj => dite_eq_right hj
    have hug : ∀ j : T.erase e, u j = g j := fun j => dite_eq_left j.2
    have hTS : T.erase e ⊆ S := (erase_subset _ _).trans (filter_subset _ _)
    have h3 := Prod.ext_iff.1 hg
    rw [Prod.fst_sum, Prod.snd_sum] at h3
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h3
    have hrel : IsRelationOn p S u := by
      refine ⟨?_, ?_⟩
      · rw [← sum_subset hTS fun j _ hj => hu0 j hj, ← sum_coe_sort, ← h3.2]
        exact sum_congr rfl fun j _ => hug j
      · rw [← sum_subset hTS fun j _ hj => by rw [hu0 j hj, zero_smul],
          ← sum_coe_sort (T.erase e) fun j => u j • p j, ← h3.1]
        exact sum_congr rfl fun j _ => by rw [hug j]
    have hiT : (i : ι) ∈ T := mem_of_mem_erase i.2
    have hprod : w i * u i ≠ 0 := mul_ne_zero (mem_filter.1 hiT).2 (by rwa [hug i])
    rcases lt_or_gt_of_ne hprod with h4 | h4
    · refine ⟨fun j => -u j, hrel.neg, fun j hj => by simp only [hu0 j hj, neg_zero], i,
        hiT, ?_⟩
      rw [mul_neg]
      exact neg_pos.2 h4
    · exact ⟨u, hrel, hu0, i, hiT, h4⟩
  -- the smallest quotient
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image {i ∈ T | 0 < w i * u i} (fun i => w i / u i)
    (by obtain ⟨i, hi, h1⟩ := hune; exact ⟨i, mem_filter.2 ⟨hi, h1⟩⟩)
  obtain ⟨hi₀T, hi₀pos⟩ := mem_filter.1 hi₀
  have hu₀ : u i₀ ≠ 0 := right_ne_zero_of_mul hi₀pos.ne'
  set t := w i₀ / u i₀ with ht
  have htpos : 0 < t := by
    rw [ht, div_eq_mul_inv, ← mul_pos_iff_of_pos_right (pow_pos (abs_pos.2 hu₀) 2), sq_abs]
    calc (0 : ℝ) < w i₀ * u i₀ := hi₀pos
      _ = w i₀ * (u i₀)⁻¹ * u i₀ ^ 2 := by field_simp
  have hrel : IsRelationOn p S fun i => w i - t * u i := by
    refine ⟨?_, ?_⟩
    · rw [sum_sub_distrib, h.1, ← mul_sum, hu.1, mul_zero, sub_zero]
    · simp_rw [sub_smul, mul_smul]
      rw [sum_sub_distrib, h.2, ← smul_sum, hu.2, smul_zero, sub_zero]
  have hT0 : ∀ i, 0 < w i * u i → i ∈ T := fun i hi => by
    by_contra hiT
    rw [hu0 i fun h1 => hiT (mem_of_mem_erase h1), mul_zero] at hi
    exact lt_irrefl _ hi
  have hsign : ∀ i, 0 < u i → 0 < w i → t * u i ≤ w i := fun i h1 h2 =>
    (le_div_iff₀ h1).1 (hmin i (mem_filter.2 ⟨hT0 i (mul_pos h2 h1), mul_pos h2 h1⟩))
  have hsign' : ∀ i, u i < 0 → w i < 0 → w i ≤ t * u i := fun i h1 h2 => by
    have h3 := mul_pos_of_neg_of_neg h2 h1
    exact (le_div_iff_of_neg h1).1 (hmin i (mem_filter.2 ⟨hT0 i h3, h3⟩))
  have hp : ∀ i, 0 < w i - t * u i → 0 < w i := fun i hi => by
    by_contra! h1
    have h2 : u i < 0 := by
      by_contra! h2
      have := mul_nonneg htpos.le h2
      linarith
    rcases h1.lt_or_eq with h3 | h3
    · have := hsign' i h2 h3
      linarith
    · -- `w i = 0` implies `u i = 0`
      have h4 : i ∉ T.erase e := fun h4 => (mem_filter.1 (mem_of_mem_erase h4)).2 h3
      exact h2.ne (hu0 i h4)
  have hq : ∀ i, w i - t * u i < 0 → w i < 0 := fun i hi => by
    by_contra! h1
    have h2 : 0 < u i := by
      by_contra! h2
      have := mul_nonpos_of_nonneg_of_nonpos htpos.le h2
      linarith
    rcases h1.lt_or_eq with h3 | h3
    · have := hsign i h2 h3
      linarith
    · have h4 : i ∉ T.erase e := fun h4 => (mem_filter.1 (mem_of_mem_erase h4)).2 h3.symm
      exact h2.ne' (hu0 i h4)
  have hzero : w i₀ - t * u i₀ = 0 := by
    rw [ht, div_mul_cancel₀ _ hu₀, sub_self]
  have hlt : #{i ∈ S | w i - t * u i ≠ 0} < n := by
    rw [← hn]
    refine card_lt_card ((ssubset_iff_of_subset fun i hi => ?_).2 ⟨i₀, hi₀T, fun h1 => ?_⟩)
    · obtain ⟨hiS, hi⟩ := mem_filter.1 hi
      refine mem_filter.2 ⟨hiS, ?_⟩
      rcases lt_or_gt_of_ne hi with h1 | h1
      · exact (hq i h1).ne
      · exact (hp i h1).ne'
    · exact (mem_filter.1 h1).2 hzero
  obtain ⟨w', h1, h2, h3, h4, h5⟩ := ih _ hlt hrel ⟨e, heS, by
    rw [hu0 e (notMem_erase e T), mul_zero, sub_zero]
    exact he⟩ rfl
  exact ⟨w', h1, h2, fun i hi => hp i (h3 i hi), fun i hi => hq i (h4 i hi), h5⟩

/-! ### Visible faces -/

omit [DecidableEq ι] in
theorem isExactOn_empty (p : ι → E) (S : Finset ι) : IsExactOn p S ∅ :=
  ⟨empty_subset S, 0, 1, by simp, by simp⟩

theorem IsExactOn.isSupportedOn (h : IsExactOn p S σ) (hσ : ∃ i ∈ S, i ∉ σ) :
    IsSupportedOn p S σ := by
  obtain ⟨h1, l, c, h2, h3⟩ := h
  obtain ⟨i, hi, hiσ⟩ := hσ
  refine ⟨h1, l, c, fun j hj => ?_, h2, i, hi, h3 i hi hiσ⟩
  by_cases hjσ : j ∈ σ
  · exact (h2 j hjσ).le
  · exact (h3 j hj hjσ).le

omit [DecidableEq ι] in
theorem IsSupportedOn.mono (h : IsSupportedOn p S σ) (hτ : τ ⊆ σ) : IsSupportedOn p S τ := by
  obtain ⟨h1, l, c, h2, h3, h4⟩ := h
  exact ⟨hτ.trans h1, l, c, h2, fun i hi => h3 i (hτ hi), h4⟩

omit [DecidableEq ι] in
theorem IsExactOn.mono_left (h : IsExactOn p S σ) (hτ : τ ⊆ S) (hσ : σ ⊆ τ) :
    IsExactOn p τ σ := by
  obtain ⟨-, l, c, h2, h3⟩ := h
  exact ⟨hσ, l, c, h2, fun i hi => h3 i (hτ hi)⟩

/-- **Visible faces.** Let `s` be an exact set for the points without `p v` that is not supported
for all points. If `t ⊆ s` is exact for all points, then `t ∪ {v}` is supported. -/
theorem IsExactOn.insert_of_subset {v : ι} (hs : IsExactOn p (S.erase v) σ)
    (hσ : ¬IsSupportedOn p S σ) (hv : v ∈ S) (hne : ∃ i ∈ S.erase v, i ∉ σ) (hτσ : τ ⊆ σ)
    (hτ : IsExactOn p S τ) : IsSupportedOn p S (insert v τ) := by
  obtain ⟨h1, l, c, h2, h3⟩ := hs
  obtain ⟨-, g, b, h4, h5⟩ := hτ
  obtain ⟨j, hj, hjσ⟩ := hne
  have hvσ : v ∉ σ := fun h => notMem_erase v S (h1 h)
  have hle : ∀ i ∈ S.erase v, l (p i) ≤ c := fun i hi => by
    by_cases hiσ : i ∈ σ
    · exact (h2 i hiσ).le
    · exact (h3 i hi hiσ).le
  have hgle : ∀ i ∈ S, g (p i) ≤ b := fun i hi => by
    by_cases hiτ : i ∈ τ
    · exact (h4 i hiτ).le
    · exact (h5 i hi hiτ).le
  have hlv : c < l (p v) := by
    by_contra! h6
    refine hσ ⟨h1.trans (erase_subset _ _), l, c, fun i hi => ?_, h2, j, mem_of_mem_erase hj,
      h3 j hj hjσ⟩
    by_cases hiv : i = v
    · exact hiv ▸ h6
    · exact hle i (mem_erase.2 ⟨hiv, hi⟩)
  have hgv : g (p v) < b := h5 v hv fun h => hvσ (hτσ h)
  have hval : ∀ i, ((b - g (p v)) • l + (l (p v) - c) • g) (p i) =
      (b - g (p v)) * l (p i) + (l (p v) - c) * g (p i) := fun i => rfl
  have ha : 0 < b - g (p v) := sub_pos.2 hgv
  have hd : 0 < l (p v) - c := sub_pos.2 hlv
  refine ⟨insert_subset hv ((hτσ.trans h1).trans (erase_subset _ _)),
    (b - g (p v)) • l + (l (p v) - c) • g, (b - g (p v)) * c + (l (p v) - c) * b,
    fun i hi => ?_, fun i hi => ?_, j, mem_of_mem_erase hj, ?_⟩
  · rw [hval]
    by_cases hiv : i = v
    · rw [hiv]
      exact (by ring : _ = _).le
    · exact add_le_add (mul_le_mul_of_nonneg_left (hle i (mem_erase.2 ⟨hiv, hi⟩)) ha.le)
        (mul_le_mul_of_nonneg_left (hgle i hi) hd.le)
  · rw [hval]
    rcases mem_insert.1 hi with rfl | hi
    · ring
    · rw [h2 i (hτσ hi), h4 i hi]
  · rw [hval]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h3 j hj hjσ) ha)
      (mul_le_mul_of_nonneg_left (hgle j (mem_of_mem_erase hj)) hd.le)

/-! ### Sets that are not supported -/

/-- The points of the convex hull of finitely many points as weighted sums. -/
theorem exists_weights {x : E} (hx : x ∈ convexHull ℝ (p '' (S : Set ι))) :
    ∃ a : ι → ℝ, (∀ i ∈ S, 0 ≤ a i) ∧ ∑ i ∈ S, a i = 1 ∧ ∑ i ∈ S, a i • p i = x := by
  have h : convexHull ℝ (p '' (S : Set ι)) ⊆ {x | ∃ a : ι → ℝ, (∀ i ∈ S, 0 ≤ a i) ∧
      ∑ i ∈ S, a i = 1 ∧ ∑ i ∈ S, a i • p i = x} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j _ => by positivity, ?_, ?_⟩
      · rw [sum_ite_eq' S i, ite_eq_left (mem_coe.1 hi)]
      · simp_rw [ite_smul, one_smul, zero_smul]
        rw [sum_ite_eq' S i fun j => p j, ite_eq_left (mem_coe.1 hi)]
    · rintro x ⟨a, ha, ha1, rfl⟩ y ⟨b, hb, hb1, rfl⟩ s t hs ht hst
      refine ⟨fun i => s * a i + t * b i, fun i hi =>
        add_nonneg (mul_nonneg hs (ha i hi)) (mul_nonneg ht (hb i hi)), ?_, ?_⟩
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ha1, hb1, mul_one, mul_one, hst]
      · simp_rw [add_smul, mul_smul]
        rw [sum_add_distrib, ← smul_sum, ← smul_sum]
  exact h hx

variable [FiniteDimensional ℝ E]

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
/-- A point of the hull that is not an interior point is a maximum of a linear functional that is
not constant on the points. -/
theorem exists_support {x : E} (hint : (interior (convexHull ℝ (p '' (S : Set ι)))).Nonempty)
    (hx : x ∉ interior (convexHull ℝ (p '' (S : Set ι)))) :
    ∃ l : StrongDual ℝ E, (∀ i ∈ S, l (p i) ≤ l x) ∧ ∃ i ∈ S, l (p i) < l x := by
  set C := convexHull ℝ (p '' (S : Set ι))
  have hC : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hx
  have hle : ∀ y ∈ C, l y ≤ l x := fun y hy => by
    have h1 : y ∈ closure (interior C) := by
      rw [hC.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hy
    exact closure_minimal (t := {y | l y ≤ l x}) (fun z hz => (hl z hz).le)
      (isClosed_le l.continuous continuous_const) h1
  refine ⟨l, fun i hi => hle _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩), ?_⟩
  by_contra! h1
  obtain ⟨o, ho⟩ := hint
  have h2 : C ⊆ {y | l x ≤ l y} := convexHull_min
    (by rintro _ ⟨i, hi, rfl⟩; exact h1 i hi)
    ((convex_Ici (l x)).linear_preimage l.toLinearMap)
  exact (hl o ho).not_ge (h2 (interior_subset ho))

omit [FiniteDimensional ℝ E] in
/-- An interior point is a sum with positive weights at all points. -/
theorem exists_pos_weights (hS : S.Nonempty) {x : E}
    (hx : x ∈ interior (convexHull ℝ (p '' (S : Set ι)))) :
    ∃ a : ι → ℝ, (∀ i ∈ S, 0 < a i) ∧ ∑ i ∈ S, a i = 1 ∧ ∑ i ∈ S, a i • p i = x := by
  set C := convexHull ℝ (p '' (S : Set ι))
  have hn : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
  set y : E := ∑ i ∈ S, (#S : ℝ)⁻¹ • p i with hy
  have h1 : ∀ᶠ ε : ℝ in nhds 0, x + ε • (x - y) ∈ C := by
    have h2 : Filter.Tendsto (fun ε : ℝ => x + ε • (x - y)) (nhds 0)
        (nhds (x + (0 : ℝ) • (x - y))) :=
      Continuous.tendsto (by fun_prop) 0
    rw [zero_smul, add_zero] at h2
    exact h2.eventually (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨ε, hε, hε0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hε0 : (0 : ℝ) < ε := hε0
  obtain ⟨a, ha0, ha1, hax⟩ := exists_weights hε
  have h3 : (0 : ℝ) < 1 + ε := by linarith
  refine ⟨fun i => (1 + ε)⁻¹ * (a i + ε * (#S : ℝ)⁻¹), fun i hi => ?_, ?_, ?_⟩
  · have := ha0 i hi
    positivity
  · rw [← mul_sum, sum_add_distrib, ha1, sum_const, nsmul_eq_mul]
    field_simp
  · simp_rw [mul_smul, add_smul, mul_smul]
    rw [← smul_sum, sum_add_distrib, hax, ← smul_sum, ← hy]
    rw [inv_smul_eq_iff₀ h3.ne']
    module

/-- **There are no missing faces with `k + 2` vertices** in dimension `2 k` if all sets of at most
`k` indices are exact. -/
theorem isSupportedOn_of_forall_erase {k : ℕ} (hd : Module.finrank ℝ E = 2 * k)
    (hg : IsGenericOn p S) (hint : (interior (convexHull ℝ (p '' (S : Set ι)))).Nonempty)
    (hk : ∀ t ⊆ S, #t ≤ k → IsExactOn p S t) (hσS : σ ⊆ S) (hσ : #σ = k + 2)
    (hne : ∃ i ∈ S, i ∉ σ) (h : ∀ i ∈ σ, IsExactOn p S (σ.erase i)) : IsSupportedOn p S σ := by
  by_contra hns
  have hc : (0 : ℝ) < (#σ : ℝ)⁻¹ := by rw [hσ]; positivity
  set x : E := ∑ i ∈ σ, (#σ : ℝ)⁻¹ • p i with hx
  have hσne : σ.Nonempty := card_pos.1 (by omega)
  have hsum : ∑ _i ∈ σ, (#σ : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hσne.card_pos.ne')]
  have hxint : x ∈ interior (convexHull ℝ (p '' (S : Set ι))) := by
    by_contra h1
    obtain ⟨l, h2, h3⟩ := exists_support hint h1
    refine hns ⟨hσS, l, l x, h2, fun i hi => ?_, h3⟩
    have h4 : ∑ i ∈ σ, (#σ : ℝ)⁻¹ * (l x - l (p i)) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, one_mul, hx, map_sum]
      simp
    have h5 := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg hc.le (sub_nonneg.2 (h2 i (hσS hi)))).1 h4 i hi
    linarith [(mul_eq_zero.1 h5).resolve_left hc.ne']
  obtain ⟨a, ha0, ha1, hax⟩ := exists_pos_weights (hσne.mono hσS) hxint
  have hrel : IsRelationOn p S fun i => (if i ∈ σ then (#σ : ℝ)⁻¹ else 0) - a i := by
    refine ⟨?_, ?_⟩
    · rw [sum_sub_distrib, ha1, sum_ite_mem, inter_eq_right.2 hσS, hsum, sub_self]
    · simp_rw [sub_smul, ite_smul, zero_smul]
      rw [sum_sub_distrib, hax, sum_ite_mem, inter_eq_right.2 hσS, ← hx, sub_self]
  obtain ⟨j, hj, hjσ⟩ := hne
  obtain ⟨w, hw, hwne, hw1, hw2, hwc⟩ := exists_small_relation hrel ⟨j, hj, by
    rw [ite_eq_right hjσ, zero_sub]
    exact (neg_neg_of_pos (ha0 j hj)).ne⟩
  have hpos : ∀ i ∈ S, 0 < w i → i ∈ σ := fun i hi h1 => by
    by_contra h2
    have h3 := hw1 i h1
    rw [ite_eq_right h2] at h3
    linarith [ha0 i hi]
  by_cases hall : ∀ i ∈ σ, 0 < w i
  · -- at most `k` coefficients are negative
    have h1 : #{i ∈ S | w i < 0} ≤ k := by
      have h2 : Disjoint σ {i ∈ S | w i < 0} := disjoint_left.2 fun i hi h3 =>
        (hall i hi).not_gt (mem_filter.1 h3).2
      have h3 : σ ∪ {i ∈ S | w i < 0} ⊆ {i ∈ S | w i ≠ 0} := union_subset
        (fun i hi => mem_filter.2 ⟨hσS hi, (hall i hi).ne'⟩)
        fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.ne⟩
      have h4 := card_le_card h3
      rw [card_union_of_disjoint h2, hσ] at h4
      omega
    refine (hk _ (filter_subset _ _) h1).false_of_pos hg hw.neg (by omega) (fun i hi h2 => ?_) ?_
    · exact mem_filter.2 ⟨hi, neg_pos.1 h2⟩
    · obtain ⟨i, hi, h2⟩ := hwne
      exact ⟨i, hi, neg_ne_zero.2 h2⟩
  · push Not at hall
    obtain ⟨i, hi, h1⟩ := hall
    refine (h i hi).false_of_pos hg hw ?_ (fun j hj h2 => ?_) hwne
    · rw [card_erase_of_mem hi]
      omega
    · exact mem_erase.2 ⟨fun h3 => h1.not_gt (h3 ▸ h2), hpos j hj h2⟩

/-- **The missing faces with `k + 1` vertices of the link** of `v` in dimension `2 k` are faces of
the hull of the points without `p v`, if all sets of at most `k` indices are exact. -/
theorem isSupportedOn_erase_of_forall {k : ℕ} {v : ι} (hd : Module.finrank ℝ E = 2 * k)
    (hk1 : 1 ≤ k) (hg : IsGenericOn p S)
    (hint : (interior (convexHull ℝ (p '' (S.erase v : Finset ι)))).Nonempty)
    (hk : ∀ t ⊆ S, #t ≤ k → IsExactOn p S t) (hv : v ∈ S) (hσS : σ ⊆ S.erase v)
    (hσ : #σ = k + 1) (h : ∀ i ∈ σ, IsExactOn p S (insert v (σ.erase i))) :
    IsSupportedOn p (S.erase v) σ := by
  by_contra hns
  set W := S.erase v
  have hWS : W ⊆ S := erase_subset _ _
  have hvW : v ∉ W := notMem_erase v S
  have hvσ : v ∉ σ := fun h1 => hvW (hσS h1)
  set C := convexHull ℝ (p '' (W : Set ι))
  have hc : (0 : ℝ) < (#σ : ℝ)⁻¹ := by rw [hσ]; positivity
  set x : E := ∑ i ∈ σ, (#σ : ℝ)⁻¹ • p i with hx
  have hσne : σ.Nonempty := card_pos.1 (by omega)
  have hsum : ∑ _i ∈ σ, (#σ : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hσne.card_pos.ne')]
  have hxint : x ∈ interior C := by
    by_contra h1
    obtain ⟨l, h2, h3⟩ := exists_support hint h1
    refine hns ⟨hσS, l, l x, h2, fun i hi => ?_, h3⟩
    have h4 : ∑ i ∈ σ, (#σ : ℝ)⁻¹ * (l x - l (p i)) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, one_mul, hx, map_sum]
      simp
    have h5 := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg hc.le (sub_nonneg.2 (h2 i (hσS hi)))).1 h4 i hi
    linarith [(mul_eq_zero.1 h5).resolve_left hc.ne']
  -- the point `p v` is not in the hull of the others
  have hvC : p v ∉ C := by
    obtain ⟨-, l, c, h1, h2⟩ := hk {v} (singleton_subset_iff.2 hv) (by simpa using hk1)
    intro h3
    have h4 : C ⊆ {y | l y < c} := convexHull_min
      (by
        rintro _ ⟨i, hi, rfl⟩
        exact h2 i (hWS hi) fun h4 => hvW (mem_singleton.1 h4 ▸ hi))
      ((convex_Iio c).linear_preimage l.toLinearMap)
    exact (h4 h3).ne (h1 v (mem_singleton_self v))
  have hCc : IsClosed C := ((W.finite_toSet.image p).isCompact_convexHull ℝ).isClosed
  -- the point where the segment from `x` to `p v` leaves the hull
  obtain ⟨z, hz, hzC⟩ : (segment ℝ x (p v) ∩ frontier C).Nonempty := by
    rw [hCc.frontier_eq]
    by_contra h1
    obtain ⟨y, -, hy1, hy2⟩ := (convex_segment x (p v)).isPreconnected (interior C) Cᶜ
      isOpen_interior hCc.isOpen_compl
      (fun y hy => by
        by_cases h2 : y ∈ C
        · exact Or.inl (by_contra fun h3 => h1 ⟨y, hy, h2, h3⟩)
        · exact Or.inr h2)
      ⟨x, left_mem_segment ℝ x (p v), hxint⟩ ⟨p v, right_mem_segment ℝ x (p v), hvC⟩
    exact hy2 (interior_subset hy1)
  rw [hCc.frontier_eq] at hzC
  obtain ⟨s, t, hs, ht, hst, hzeq⟩ := hz
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht fun h1 => hzC.2 ?_
    have h2 : s = 1 := by linarith
    rw [← hzeq, ← h1, h2, one_smul, zero_smul, add_zero]
    exact hxint
  obtain ⟨l, hl1, hl2⟩ := exists_support hint hzC.2
  obtain ⟨b, hb0, hb1, hbz⟩ := exists_weights hzC.1
  have hbF : ∀ i ∈ W, b i ≠ 0 → l (p i) = l z := by
    have h4 : ∑ i ∈ W, b i * (l z - l (p i)) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hb1, one_mul, ← hbz, map_sum]
      simp
    intro i hi h1
    have h5 := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hb0 i hi) (sub_nonneg.2 (hl1 i hi))).1 h4 i hi
    linarith [(mul_eq_zero.1 h5).resolve_left h1]
  -- the relation
  have hSW : S = insert v W := (insert_erase hv).symm
  set w₀ : ι → ℝ := fun i =>
    if i = v then t else (if i ∈ σ then s * (#σ : ℝ)⁻¹ else 0) - b i with hw₀
  have hw₀W : ∀ i ∈ W, w₀ i = (if i ∈ σ then s * (#σ : ℝ)⁻¹ else 0) - b i := fun i hi =>
    ite_eq_right fun h1 : i = v => hvW (h1 ▸ hi)
  have hw₀v : w₀ v = t := ite_eq_left rfl
  have hrel : IsRelationOn p S w₀ := by
    refine ⟨?_, ?_⟩
    · rw [hSW, sum_insert hvW, hw₀v, sum_congr rfl hw₀W, sum_sub_distrib, hb1, sum_ite_mem,
        inter_eq_right.2 hσS, ← mul_sum, hsum]
      linarith
    · rw [hSW, sum_insert hvW, hw₀v, sum_congr rfl fun i hi => by rw [hw₀W i hi]]
      simp_rw [sub_smul, ite_smul, zero_smul]
      rw [sum_sub_distrib, hbz, sum_ite_mem, inter_eq_right.2 hσS, ← hzeq]
      simp_rw [mul_smul]
      rw [← smul_sum, ← hx]
      abel
  obtain ⟨w, hw, hwne, hw1, hw2, hwc⟩ := exists_small_relation hrel ⟨v, hv, by
    rw [hw₀v]
    exact ht0.ne'⟩
  have hposW : ∀ i ∈ W, 0 < w i → i ∈ σ := fun i hi h1 => by
    by_contra h2
    have h3 := hw1 i h1
    rw [hw₀W i hi, ite_eq_right h2] at h3
    linarith [hb0 i hi]
  have hnegW : ∀ i ∈ S, w i < 0 → i ∈ W ∧ l (p i) = l z := fun i hi h1 => by
    have h3 := hw2 i h1
    have hiW : i ∈ W := mem_erase.2 ⟨fun h2 => by
      rw [h2, hw₀v] at h3
      linarith, hi⟩
    refine ⟨hiW, hbF i hiW fun h4 => ?_⟩
    rw [hw₀W i hiW, h4, sub_zero] at h3
    split_ifs at h3
    · have := mul_nonneg hs hc.le
      linarith
    · exact lt_irrefl _ h3
  by_cases hall : ∀ i ∈ σ, 0 < w i
  · have h2 : Disjoint σ {i ∈ S | w i < 0} := disjoint_left.2 fun i hi h3 =>
      (hall i hi).not_gt (mem_filter.1 h3).2
    have h3 : σ ∪ {i ∈ S | w i < 0} ⊆ {i ∈ S | w i ≠ 0} := union_subset
      (fun i hi => mem_filter.2 ⟨hWS (hσS hi), (hall i hi).ne'⟩)
      fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.ne⟩
    by_cases hneg : #{i ∈ S | w i < 0} ≤ k
    · refine (hk _ (filter_subset _ _) hneg).false_of_pos hg hw.neg (by omega)
        (fun i hi h2 => ?_) ?_
      · exact mem_filter.2 ⟨hi, neg_pos.1 h2⟩
      · obtain ⟨i, hi, h2⟩ := hwne
        exact ⟨i, hi, neg_ne_zero.2 h2⟩
    · -- the coefficient of `v` is zero
      have hwv : w v = 0 := by
        by_contra h4
        have h5 : insert v (σ ∪ {i ∈ S | w i < 0}) ⊆ {i ∈ S | w i ≠ 0} :=
          insert_subset (mem_filter.2 ⟨hv, h4⟩) h3
        have h6 : v ∉ σ ∪ {i ∈ S | w i < 0} := fun h6 => by
          rcases mem_union.1 h6 with h7 | h7
          · exact hvσ h7
          · exact hvW (hnegW v hv (mem_filter.1 h7).2).1
        have h7 := card_le_card h5
        rw [card_insert_of_notMem h6, card_union_of_disjoint h2, hσ] at h7
        omega
      have h4 := hw.sum_mul_eq_zero l (l z)
      rw [hSW, sum_insert hvW, hwv, zero_mul, zero_add] at h4
      have h5 : ∀ i ∈ W, w i * (l (p i) - l z) ≤ 0 := fun i hi => by
        rcases lt_or_ge (w i) 0 with h6 | h6
        · rw [(hnegW i (hWS hi) h6).2, sub_self, mul_zero]
        · exact mul_nonpos_of_nonneg_of_nonpos h6 (sub_nonpos.2 (hl1 i hi))
      refine hns ⟨hσS, l, l z, hl1, fun i hi => ?_, hl2⟩
      have h6 := (sum_eq_zero_iff_of_nonpos h5).1 h4 i (hσS hi)
      linarith [(mul_eq_zero.1 h6).resolve_left (hall i hi).ne']
  · push Not at hall
    obtain ⟨i, hi, h1⟩ := hall
    refine (h i hi).false_of_pos hg hw ?_ (fun j hj h2 => ?_) hwne
    · rw [card_insert_of_notMem fun h3 => hvσ (mem_of_mem_erase h3), card_erase_of_mem hi]
      omega
    · by_cases hjv : j = v
      · exact hjv ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.2 ⟨fun h3 => h1.not_gt (h3 ▸ h2),
          hposW j (mem_erase.2 ⟨hjv, hj⟩) h2⟩)

end TopComb.NearlyNeighborly
