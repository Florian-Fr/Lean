module

public import TopComb.ColoredTverberg.EqualCoefficients
public import TopComb.Convex.ColorfulKirchberger

@[expose] public section

/-!
# Tverberg centers

Let `V` be a real vector space of dimension `d`, and let a finite family of points `x i ∈ V`,
`i ∈ ι`, be divided into `r` parts by a coloring `c : ι → Fin r`. A set `J` of indices, not all of
`ι`, is a *Tverberg center* of the partition (`IsTverbergCenter`) if for every index `i` outside `J`
the points with indices in `J ∪ {i}` form a Tverberg partition: the convex hulls of its `r` parts
have a common point.

* `exists_isTverbergCenter`: more than `(r - 1)(d + 1)` points have a partition into `r` parts with
  a Tverberg center of size `(r - 1)(d + 1)`; `exists_partition_tverbergCenter` is the version for
  finite sets of points. For `(r - 1)(d + 1) + 1` points this is Tverberg's theorem.
* `exists_tolerant_tverberg`: the theorem of P. Soberón and R. Strausz: at least
  `(t + 1)(r - 1)(d + 1) + 1` points have a partition into `r` parts whose convex hulls have a
  common point after the removal of any `t` points; `exists_partition_tolerant_tverberg` is the
  version for finite sets of points.

The first theorem follows from Sarkaria's lift (`sarkariaLift`) and `exists_universal_center`: for a
point `x i` the `r` lifted points, one for each color, contain `0` in their convex hull. The theorem
chooses `(r - 1)(d + 1)` of the points and their colors, and every other point has a color for which
its lift captures `0` together with the chosen ones. The second theorem applies
`exists_shift_meetEqually` to the `r`-tuples with one entry `(x i, 1)` and all other entries `0`.

That the number `(r - 1)(d + 1)` in the first theorem cannot be replaced by a smaller one is proved
in `TopComb.Convex.TverbergCenterSharp`.

## References

* M. Kim, A. Lew, *Extensions of the colorful Helly theorem for d-collapsible and d-Leray
  complexes*, arXiv:2305.12360.
* P. Soberón, R. Strausz, *A generalisation of Tverberg's theorem*, Discrete Comput. Geom. 47
  (2012), 455–460.
-/

noncomputable section

open Finset Module

namespace TopComb

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The set `J` of indices is a **Tverberg center** of the partition of the points `x i` into the
color classes of `c : ι → Fin r` if `J` does not contain all indices and, for every index `i ∉ J`,
the convex hulls of the `r` color classes of the points with indices in `J ∪ {i}` have a common
point. -/
def IsTverbergCenter {r : ℕ} (x : ι → V) (c : ι → Fin r) (J : Finset ι) : Prop :=
  (∃ i, i ∉ J) ∧ ∀ i ∉ J,
    (⋂ j, convexHull ℝ (x '' {l | l ∈ insert i (J : Set ι) ∧ c l = j})).Nonempty

/-- **Tverberg centers** (M. Kim, A. Lew, Theorem 1.9 of arXiv:2305.12360). Let `r ≥ 1`, and let
more than `n = (r - 1)(dim V + 1)` points be given in a finite-dimensional real vector space `V`.
Then the points have a partition into `r` parts with a Tverberg center of size `n`. -/
theorem exists_isTverbergCenter [FiniteDimensional ℝ V] [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hι : (r - 1) * (finrank ℝ V + 1) < Fintype.card ι) (x : ι → V) :
    ∃ (c : ι → Fin r) (J : Finset ι), #J = (r - 1) * (finrank ℝ V + 1) ∧
      IsTverbergCenter x c J := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hdim : finrank ℝ (Fin m → V × ℝ) = (m + 1 - 1) * (finrank ℝ V + 1) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod]
  -- the lifts of a point in all colors
  obtain ⟨J, -, hJ, y, hy, h⟩ := exists_universal_center hdim.le (univ : Finset ι)
    (by rw [card_univ]; exact hι.le) (fun i => univ.image (sarkariaLift (m := m) (x i)))
    fun i => by
      refine convexHull_mono ?_ (zero_mem_convexHull_sarkariaLift (S := fun _ => {x i}) (p := x i)
        fun j => subset_convexHull ℝ _ rfl)
      rintro _ ⟨j, _, rfl, rfl⟩
      simp
  have hy' : ∀ i, ∃ j, sarkariaLift (x i) j = y i := fun i => by simpa using hy i
  choose c₀ hc₀ using hy'
  have h' : ∀ i ∉ J, ∃ j, (0 : Fin m → V × ℝ) ∈
      convexHull ℝ (insert (sarkariaLift (x i) j) (y '' ↑J)) := fun i hi => by
    obtain ⟨z, hz, h0⟩ := h i (mem_univ i) hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hz
    exact ⟨j, h0⟩
  choose! c₁ hc₁ using h'
  refine ⟨fun i => if i ∈ J then c₀ i else c₁ i, J, hJ, ?_, fun i hi => ?_⟩
  · by_contra! hall
    rw [(eq_univ_iff_forall.2 hall : J = univ), card_univ] at hJ
    exact hι.ne' hJ
  · have key := nonempty_iInter_convexHull_of_sarkariaLift (m := m)
      (z := fun l : (insert i J : Finset ι) => x l)
      (c := fun l : (insert i J : Finset ι) => if (l : ι) ∈ J then c₀ l else c₁ l)
      (convexHull_mono ?_ (hc₁ i hi))
    · refine key.mono (Set.iInter_mono fun j => convexHull_mono ?_)
      rintro _ ⟨⟨l, hl⟩, hlj, rfl⟩
      exact ⟨l, ⟨by simpa using hl, hlj⟩, rfl⟩
    · rintro _ (rfl | ⟨l, hl, rfl⟩)
      · exact ⟨⟨i, mem_insert_self i J⟩, by simp [hi]⟩
      · refine ⟨⟨l, mem_insert_of_mem hl⟩, ?_⟩
        simp only [ite_eq_left (mem_coe.1 hl), hc₀]

/-- **Tverberg centers for finite sets of points** (M. Kim, A. Lew, Theorem 1.9 of
arXiv:2305.12360). Let `r ≥ 1` and `n = (r - 1)(dim V + 1)`, and let `A` be a finite set of more
than `n` points of a finite-dimensional real vector space `V`. Then there are a partition of `A`
into `r` parts `P 0, …, P (r - 1)` and a set `B ⊆ A` of `n` points such that for every point `p` of
`A ∖ B` the convex hulls of the sets `(B ∪ {p}) ∩ P j` have a common point. -/
theorem exists_partition_tverbergCenter [FiniteDimensional ℝ V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (A : Finset V) (hA : (r - 1) * (finrank ℝ V + 1) < #A) :
    ∃ P : Fin r → Finset V, (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ univ.biUnion P = A ∧
      ∃ B ⊆ A, #B = (r - 1) * (finrank ℝ V + 1) ∧ ∀ p ∈ A \ B,
        (⋂ j, convexHull ℝ ((insert p B ∩ P j : Finset V) : Set V)).Nonempty := by
  classical
  obtain ⟨c, J, hJ, -, h⟩ := exists_isTverbergCenter (ι := A) hr (by simpa using hA)
    fun a => (a : V)
  refine ⟨fun j => (univ.filter fun a => c a = j).map (Function.Embedding.subtype _),
    fun i j hij => ?_, ?_, J.map (Function.Embedding.subtype _), fun a ha => ?_, by simpa using hJ,
    fun p hp => ?_⟩
  · rw [disjoint_map, disjoint_filter]
    exact fun a _ h1 h2 => hij (h1.symm.trans h2)
  · ext a
    simp
  · obtain ⟨b, -, rfl⟩ := mem_map.1 ha
    exact b.2
  · obtain ⟨hpA, hpJ⟩ := mem_sdiff.1 hp
    refine (h ⟨p, hpA⟩ fun h' => hpJ (mem_map.2 ⟨_, h', rfl⟩)).mono
      (Set.iInter_mono fun j => convexHull_mono ?_)
    rintro _ ⟨l, ⟨hl, hlj⟩, rfl⟩
    refine mem_coe.2 (mem_inter.2 ⟨?_, mem_map.2 ⟨l, mem_filter.2 ⟨mem_univ l, hlj⟩, rfl⟩⟩)
    rcases hl with rfl | hl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_map.2 ⟨l, hl, rfl⟩)

/-- **Tverberg partitions with tolerance** (P. Soberón, R. Strausz, *A generalisation of Tverberg's
theorem* (2012); Theorem 1.10 of arXiv:2305.12360). Let `r ≥ 2`, and let at least
`(t + 1)(r - 1)(dim V + 1) + 1` points be given in a real vector space `V` of finite dimension at
least `1`. Then the points have a partition into `r` parts such that, after the removal of any at
most `t` points, the convex hulls of the parts have a common point. -/
theorem exists_tolerant_tverberg [FiniteDimensional ℝ V] [Fintype ι] {r t : ℕ} (hr : 2 ≤ r)
    (hV : 1 ≤ finrank ℝ V) (hι : (t + 1) * (r - 1) * (finrank ℝ V + 1) + 1 ≤ Fintype.card ι)
    (x : ι → V) :
    ∃ c : ι → Fin r, ∀ C : Finset ι, #C ≤ t →
      (⋂ j, convexHull ℝ (x '' {i | i ∉ C ∧ c i = j})).Nonempty := by
  classical
  have : NeZero r := ⟨by omega⟩
  have hdim : finrank ℝ (V × ℝ) = finrank ℝ V + 1 := by simp [Module.finrank_prod]
  obtain ⟨s, hs⟩ := exists_shift_meetEqually (k := r) (r := t) (fun _ => by
      rw [hdim]
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      rw [show m + 2 - 1 = m + 1 by omega]
      nlinarith) (by rw [hdim, ← mul_assoc]; exact hι)
    fun i j => if j = 0 then (x i, (1 : ℝ)) else 0
  refine ⟨fun i => -s i, fun C hC => ?_⟩
  obtain ⟨w, hw0, hwC, hw1, hw⟩ := hs C hC
  -- the weighted sums of the vectors `(x i, 1)` over the parts agree
  have hsum : ∀ j, ∑ i, w i • (if j + s i = 0 then (x i, (1 : ℝ)) else 0) =
      ∑ i with -s i = j, w i • (x i, (1 : ℝ)) := fun j => by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_ite, smul_zero]
    exact if_congr (by rw [add_eq_zero_iff_eq_neg, eq_comm]) rfl rfl
  have key : ∀ j, ∑ i with -s i = j, w i • (x i, (1 : ℝ)) =
      ∑ i with -s i = 0, w i • (x i, (1 : ℝ)) := fun j => by
    rw [← hsum, ← hsum]
    exact hw j 0
  set a := ∑ i with -s i = 0, w i
  set q := ∑ i with -s i = 0, w i • x i
  have key1 : ∀ j, ∑ i with -s i = j, w i = a := fun j => by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one] using congrArg Prod.snd (key j)
  have key2 : ∀ j, ∑ i with -s i = j, w i • x i = q := fun j => by
    simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst (key j)
  have ha : 0 < a := by
    have h1 : ∑ j : Fin r, ∑ i with -s i = j, w i = 1 := by
      rw [Finset.sum_fiberwise]
      exact hw1
    simp only [key1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hw0 i) fun h => ?_
    rw [← h, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨a⁻¹ • q, Set.mem_iInter.2 fun j => ?_⟩
  have hsub : ∀ i ∈ univ.filter (fun i => -s i = j),
      i ∉ (univ.filter fun i => -s i = j).filter (· ∉ C) → w i = 0 := fun i hi hi' =>
    hwC i (by_contra fun h => hi' (mem_filter.2 ⟨hi, h⟩))
  rw [← key2 j, smul_sum, ← sum_subset (filter_subset (· ∉ C) _) fun i hi hi' => by
    rw [hsub i hi hi', zero_smul, smul_zero]]
  simp only [smul_smul]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_nonneg.2 ha.le) (hw0 i)) ?_
    fun i hi => subset_convexHull ℝ _ ⟨i, ⟨(mem_filter.1 hi).2,
      (mem_filter.1 (mem_filter.1 hi).1).2⟩, rfl⟩
  rw [← mul_sum, sum_subset (filter_subset _ _) hsub, key1, inv_mul_cancel₀ ha.ne']

/-- **Tverberg partitions with tolerance for finite sets of points** (P. Soberón, R. Strausz, *A
generalisation of Tverberg's theorem* (2012); Theorem 1.10 of arXiv:2305.12360). Let `r ≥ 2`, and
let `A` be a set of at least `(t + 1)(r - 1)(dim V + 1) + 1` points of a real vector space `V` of
finite dimension at least `1`. Then `A` has a partition into `r` parts `P 0, …, P (r - 1)` such that
for every set `C` of at most `t` points the convex hulls of the sets `P j ∖ C` have a common
point. -/
theorem exists_partition_tolerant_tverberg [FiniteDimensional ℝ V] [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) (hV : 1 ≤ finrank ℝ V) (A : Finset V)
    (hA : (t + 1) * (r - 1) * (finrank ℝ V + 1) + 1 ≤ #A) :
    ∃ P : Fin r → Finset V, (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ univ.biUnion P = A ∧
      ∀ C : Finset V, #C ≤ t → (⋂ j, convexHull ℝ ((P j \ C : Finset V) : Set V)).Nonempty := by
  classical
  obtain ⟨c, h⟩ := exists_tolerant_tverberg (ι := A) (t := t) hr hV (by simpa using hA)
    fun a => (a : V)
  refine ⟨fun j => (univ.filter fun a => c a = j).map (Function.Embedding.subtype _),
    fun i j hij => ?_, ?_, fun C hC => ?_⟩
  · rw [disjoint_map, disjoint_filter]
    exact fun a _ h1 h2 => hij (h1.symm.trans h2)
  · ext a
    simp
  · have hC' : #(C.subtype (· ∈ A)) ≤ t :=
      (card_subtype _ _).trans_le ((card_filter_le _ _).trans hC)
    refine (h _ hC').mono (Set.iInter_mono fun j => convexHull_mono ?_)
    rintro _ ⟨l, ⟨hl, hlj⟩, rfl⟩
    exact mem_coe.2 (mem_sdiff.2 ⟨mem_map.2 ⟨l, mem_filter.2 ⟨mem_univ l, hlj⟩, rfl⟩,
      fun h' => hl (mem_subtype.2 h')⟩)

end TopComb
