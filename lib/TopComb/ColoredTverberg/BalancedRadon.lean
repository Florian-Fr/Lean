module

public import TopComb.BorsukUlam

@[expose] public section

/-!
# Radon partitions with equally many points of every color

`exists_color_balanced_radon` is Theorem 5 of P. Soberón, *Equal coefficients and tolerance in
coloured Tverberg partitions*, Combinatorica 35 (2015), 235–252, arXiv:1204.1202: among `k + d + 2`
points of `ℝ^d`, each of one of `k` colors, there are two disjoint sets with intersecting convex
hulls that have the same number of points of every color. `exists_equal_card_radon` is the case `k =
1`.

In the paper the proof applies the ham sandwich theorem to the Gale transform. Here the space `L` of
affine dependences, of dimension at least `k + 1`, takes the place of the Gale transform: the
Borsuk–Ulam theorem for maps on the unit sphere of `L` that approximate the differences of the
numbers of positive and negative coefficients of every color gives an affine dependence that has,
for every color, at most half of its coefficients positive and at most half of them negative.
-/

noncomputable section

open Finset Module Filter Topology

namespace TopComb

namespace BalancedRadon

variable {ι : Type*} [Fintype ι]

/-- The odd piecewise linear function with values in `[-1, 1]` that is `±1` outside `(-1, 1)`. -/
def clamp (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem clamp_neg (t : ℝ) : clamp (-t) = -clamp t := by
  unfold clamp
  rcases le_total t 1 with h1 | h1 <;> rcases le_total (-1) t with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right h1, max_eq_left h2, min_eq_left (by linarith), max_eq_right (by linarith),
      neg_neg]
  · rw [min_eq_left h1, min_eq_right (by linarith : -t ≤ 1), max_eq_left (by linarith : -t ≤ -1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  · linarith

theorem neg_one_le_clamp (t : ℝ) : -1 ≤ clamp t := le_max_left _ _

theorem clamp_eq_one {t : ℝ} (h : 1 ≤ t) : clamp t = 1 := by
  rw [clamp, min_eq_left h, max_eq_right (by norm_num)]

/-- A space `L` of functions on `ι` of dimension greater than `k` contains a nonzero function that
is positive on at most half, and negative on at most half, of the points of each of `k` colors. -/
theorem exists_balanced_signs {k : ℕ} (col : ι → Fin k) (L : Submodule ℝ (ι → ℝ))
    (hL : k + 1 ≤ finrank ℝ L) :
    ∃ l ∈ L, l ≠ 0 ∧ ∀ c, 2 * #{i | col i = c ∧ 0 < l i} ≤ #{i | col i = c} ∧
      2 * #{i | col i = c ∧ l i < 0} ≤ #{i | col i = c} := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ L = m + 1 := ⟨finrank ℝ L - 1, by omega⟩
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] L := LinearEquiv.ofFinrankEq _ _ (by simp [hm])
  let ev : ι → EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ := fun i =>
    LinearMap.proj i ∘ₗ L.subtype ∘ₗ e.toLinearMap
  have hev : ∀ i, Continuous (ev i) := fun i => (ev i).continuous_of_finiteDimensional
  have hz : ∀ n : ℕ, ∃ v : Examples.Sphere m, ∀ c, ∑ i with col i = c,
      clamp ((n : ℝ) * ev i v) = 0 := by
    intro n
    obtain ⟨v, hv⟩ := BorsukUlam.exists_zero_of_odd (n := m) (k := k) (by omega)
      (f := fun v c => ∑ i with col i = c, clamp ((n : ℝ) * ev i v))
      (continuous_pi fun c => continuous_finsetSum _ fun i _ => by
        unfold clamp
        exact continuous_const.max (continuous_const.min (continuous_const.mul
          ((hev i).comp continuous_subtype_val))))
      (fun v => by
        funext c
        simp only [Pi.neg_apply, ← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← clamp_neg, ← mul_neg, ← map_neg]
        rfl)
    exact ⟨v, congrFun hv⟩
  choose v hv using hz
  obtain ⟨w, φ, hφ, hw⟩ := CompactSpace.tendsto_subseq v
  have hlim : ∀ i, Tendsto (fun n => ev i (v (φ n))) atTop (𝓝 (ev i w)) := fun i =>
    (((hev i).comp continuous_subtype_val).tendsto w).comp hw
  have hφ' : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hpos : ∀ i, 0 < ev i w → ∀ᶠ n in atTop, clamp ((φ n : ℝ) * ev i (v (φ n))) = 1 :=
    fun i hi => ((hφ'.atTop_mul_pos hi (hlim i)).eventually_ge_atTop 1).mono fun _ h =>
      clamp_eq_one h
  have hneg : ∀ i, ev i w < 0 → ∀ᶠ n in atTop, clamp ((φ n : ℝ) * ev i (v (φ n))) = -1 :=
    fun i hi => ((hφ'.atTop_mul_neg hi (hlim i)).eventually_le_atBot (-1)).mono fun _ h => by
      rw [← neg_neg (_ * _), clamp_neg, clamp_eq_one (by linarith)]
  obtain ⟨n, hn1, hn2⟩ := ((eventually_all.2 fun i => eventually_imp_distrib_left.2 (hpos i)).and
    (eventually_all.2 fun i => eventually_imp_distrib_left.2 (hneg i))).exists
  -- compare the sum of the approximate signs with the number of points
  have key : ∀ (s : ι → ℝ) (Q : ι → Prop) [DecidablePred Q], (∀ i, -1 ≤ s i) →
      (∀ i, Q i → s i = 1) →
      ∀ c, ∑ i with col i = c, s i = 0 → 2 * #{i | col i = c ∧ Q i} ≤ #{i | col i = c} := by
    intro s Q _ hs hQ c h0
    have h1 : (∑ i with col i = c, ((if Q i then (2 : ℝ) else 0) - 1)) ≤
        ∑ i with col i = c, s i := sum_le_sum fun i _ => by
      split_ifs with h
      · rw [hQ i h]; norm_num
      · linarith [hs i]
    rw [h0, sum_sub_distrib, ← sum_filter, filter_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one] at h1
    have : (2 : ℝ) * #{i | col i = c ∧ Q i} ≤ #{i | col i = c} := by linarith
    exact_mod_cast this
  have hl : ∀ i, (e w : ι → ℝ) i = ev i w := fun _ => rfl
  refine ⟨e w, (e w).2, fun h => ?_, fun c => ⟨?_, ?_⟩⟩
  · have h1 : e w = 0 := Subtype.ext h
    rw [map_eq_zero_iff e e.injective] at h1
    have h2 := mem_sphere_zero_iff_norm.1 w.2
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  · exact key (fun i => clamp ((φ n : ℝ) * ev i (v (φ n)))) _ (fun _ => neg_one_le_clamp _)
      (fun i hi => hn1 i hi) c (hv _ c)
  · refine key (fun i => -clamp ((φ n : ℝ) * ev i (v (φ n)))) _
      (fun i => by rw [← clamp_neg]; exact neg_one_le_clamp _)
      (fun i hi => by rw [hn2 i hi, neg_neg]) c ?_
    rw [sum_neg_distrib, hv _ c, neg_zero]

end BalancedRadon

open BalancedRadon

/-- **Theorem 5** of P. Soberón, *Equal coefficients and tolerance in coloured Tverberg partitions*
(2015), arXiv:1204.1202: given at least `k + d + 2` points in a real vector space of dimension `d`,
each of one of `k` colors, there are two disjoint sets of these points that have the same number of
points of every color and whose convex hulls intersect. -/
theorem exists_color_balanced_radon {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hn : k + finrank ℝ E + 2 ≤ Fintype.card ι)
    (x : ι → E) (col : ι → Fin k) :
    ∃ A B : Finset ι, Disjoint A B ∧ (∀ c, #{i ∈ A | col i = c} = #{i ∈ B | col i = c}) ∧
      (convexHull ℝ (x '' ↑A) ∩ convexHull ℝ (x '' ↑B)).Nonempty := by
  let T : (ι → ℝ) →ₗ[ℝ] ℝ × E :=
    (∑ i, LinearMap.proj i).prod (∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (x i))
  have hT : k + 1 ≤ finrank ℝ (LinearMap.ker T) := by
    have h1 := T.finrank_range_add_finrank_ker
    have h2 := (LinearMap.range T).finrank_le
    rw [finrank_prod, finrank_self] at h2
    rw [finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨l, hl, hl0, hbal⟩ := exists_balanced_signs col _ hT
  have hl' : T l = 0 := hl
  have h1 : ∑ i, l i = 0 := by simpa [T] using congrArg Prod.fst hl'
  have h2 : ∑ i, l i • x i = 0 := by simpa [T] using congrArg Prod.snd hl'
  -- color by color, choose the two sets
  have hc : ∀ c, ∃ A B : Finset ι, Disjoint A B ∧ #A = #B ∧ (∀ i ∈ A, col i = c) ∧
      (∀ i ∈ B, col i = c) ∧ (∀ i, col i = c → 0 < l i → i ∈ A) ∧
      ∀ i, col i = c → l i < 0 → i ∈ B := by
    intro c
    obtain ⟨hP, hQ⟩ := hbal c
    set K : Finset ι := {i | col i = c} with hK
    set P : Finset ι := {i | col i = c ∧ 0 < l i} with hPdef
    set Q : Finset ι := {i | col i = c ∧ l i < 0} with hQdef
    have hPK : P ⊆ K := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
    have hQK : Q ⊆ K := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
    have hPQ : Disjoint P Q := disjoint_left.2 fun i h h' =>
      lt_asymm (mem_filter.1 h).2.2 (mem_filter.1 h').2.2
    obtain ⟨A, hPA, hAK, hA⟩ := exists_subsuperset_card_eq (n := max #P #Q)
      (subset_sdiff.2 ⟨hPK, hPQ⟩) (le_max_left _ _) (by
        rw [card_sdiff_of_subset hQK]
        rcases max_cases #P #Q with h | h <;> omega)
    obtain ⟨hAK', hAQ⟩ := subset_sdiff.1 hAK
    obtain ⟨B, hQB, hBK, hB⟩ := exists_subsuperset_card_eq (n := max #P #Q)
      (subset_sdiff.2 ⟨hQK, hAQ.symm⟩) (le_max_right _ _) (by
        rw [card_sdiff_of_subset hAK', hA]
        rcases max_cases #P #Q with h | h <;> omega)
    obtain ⟨hBK', hBA⟩ := subset_sdiff.1 hBK
    exact ⟨A, B, hBA.symm, hA.trans hB.symm, fun i hi => (mem_filter.1 (hAK' hi)).2,
      fun i hi => (mem_filter.1 (hBK' hi)).2,
      fun i h h' => hPA (mem_filter.2 ⟨mem_univ _, h, h'⟩),
      fun i h h' => hQB (mem_filter.2 ⟨mem_univ _, h, h'⟩)⟩
  choose A B hAB hcard hA hB hpA hnB using hc
  set A' : Finset ι := {i | i ∈ A (col i)} with hA'
  set B' : Finset ι := {i | i ∈ B (col i)} with hB'
  have hAc : ∀ c, ({i ∈ A' | col i = c} : Finset ι) = A c := fun c => by
    ext i
    simp only [hA', mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h, h'⟩ => h' ▸ h, fun h => ⟨(hA c i h).symm ▸ h, hA c i h⟩⟩
  have hBc : ∀ c, ({i ∈ B' | col i = c} : Finset ι) = B c := fun c => by
    ext i
    simp only [hB', mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h, h'⟩ => h' ▸ h, fun h => ⟨(hB c i h).symm ▸ h, hB c i h⟩⟩
  have hdisj : Disjoint A' B' := disjoint_left.2 fun i h h' =>
    disjoint_left.1 (hAB (col i)) (mem_filter.1 h).2 (mem_filter.1 h').2
  have hAnn : ∀ i ∈ A', 0 ≤ l i := fun i hi => by
    by_contra h
    exact disjoint_left.1 hdisj hi (mem_filter.2 ⟨mem_univ _, hnB _ i rfl (not_le.1 h)⟩)
  have hBnn : ∀ i ∈ B', 0 ≤ -l i := fun i hi => by
    by_contra h
    exact disjoint_left.1 hdisj (mem_filter.2 ⟨mem_univ _, hpA _ i rfl (by linarith)⟩) hi
  have hzero : ∀ i, i ∉ A' → i ∉ B' → l i = 0 := fun i hi hi' => by
    rcases lt_trichotomy (l i) 0 with h | h | h
    · exact absurd (by simpa [hB'] using hnB _ i rfl h) hi'
    · exact h
    · exact absurd (by simpa [hA'] using hpA _ i rfl h) hi
  have hsplit : ∀ {M : Type _} [AddCommGroup M] (g : ι → M), (∀ i, l i = 0 → g i = 0) →
      ∑ i, g i = 0 → ∑ i ∈ A', g i = ∑ i ∈ B', -g i := by
    intro M _ g hg h
    rw [sum_neg_distrib, eq_neg_iff_add_eq_zero, ← sum_union hdisj, ← h]
    exact sum_subset (subset_univ _) fun i _ hi => hg i (hzero i
      (fun h => hi (mem_union_left _ h)) fun h => hi (mem_union_right _ h))
  refine ⟨A', B', hdisj, fun c => by rw [hAc, hBc, hcard], ?_⟩
  have hs1 : ∑ i ∈ A', l i = ∑ i ∈ B', -l i := by
    rw [sum_neg_distrib, eq_neg_iff_add_eq_zero, ← sum_union hdisj, ← h1]
    exact sum_subset (subset_univ _) fun i _ hi => hzero i
      (fun h => hi (mem_union_left _ h)) fun h => hi (mem_union_right _ h)
  have hs2 : ∑ i ∈ A', l i • x i = ∑ i ∈ B', (-l i) • x i := by
    simpa only [neg_smul] using hsplit (fun i => l i • x i) (fun i h => by rw [h, zero_smul]) h2
  have hspos : 0 < ∑ i ∈ A', l i := by
    refine lt_of_le_of_ne (sum_nonneg hAnn) fun h => hl0 (funext fun i => ?_)
    by_cases hi : i ∈ A'
    · exact (sum_eq_zero_iff_of_nonneg hAnn).1 h.symm i hi
    by_cases hi' : i ∈ B'
    · have := (sum_eq_zero_iff_of_nonneg hBnn).1 (hs1.symm.trans h.symm) i hi'
      simpa using this
    · exact hzero i hi hi'
  refine ⟨A'.centerMass l x, A'.centerMass_mem_convexHull hAnn hspos fun i hi => ⟨i, hi, rfl⟩, ?_⟩
  have : A'.centerMass l x = B'.centerMass (fun i => -l i) x := by
    simp only [centerMass, hs1, hs2]
  rw [this]
  exact B'.centerMass_mem_convexHull hBnn (hs1 ▸ hspos) fun i hi => ⟨i, hi, rfl⟩

/-- **Corollary 8** of P. Soberón, arXiv:1204.1202: among `d + 3` points in a real vector space of
dimension `d` there are two disjoint sets of the same size whose convex hulls intersect. -/
theorem exists_equal_card_radon {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] (hn : finrank ℝ E + 3 ≤ Fintype.card ι) (x : ι → E) :
    ∃ A B : Finset ι, Disjoint A B ∧ #A = #B ∧
      (convexHull ℝ (x '' ↑A) ∩ convexHull ℝ (x '' ↑B)).Nonempty := by
  obtain ⟨A, B, hd, hc, h⟩ := exists_color_balanced_radon (k := 1) (by omega) x fun _ => 0
  exact ⟨A, B, hd, by simpa using hc 0, h⟩

end TopComb
