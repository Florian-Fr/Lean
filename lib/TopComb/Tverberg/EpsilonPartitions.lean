module

public import TopComb.ColorfulCaratheodory.EpsilonTransversals
public import TopComb.Tverberg.PlusMinus.Sarkaria

/-!
# Tverberg partitions as weak epsilon-nets

A partition of a finite set of points into `r` parts is a *Tverberg partition* if the convex hulls
of the parts have a common point. For `m` partitions of a set `X ⊆ ℝ^d` into `r` parts consider the
property that for every `Y ⊆ X` with at least `ε |X|` points one of the partitions induces a
Tverberg partition of `Y`.

* `TopComb.isLeast_card_epsilon_tverberg`: for `r, d ≥ 1` and `0 < ε ≤ 1` the least number `m` such
  that every sufficiently large set `X ⊆ ℝ^d` has `m` partitions with this property is
  `⌊log (1 / ε) / log (r / (r - 1))⌋ + 1`. It does not depend on `d`.
* `TopComb.exists_epsilon_tverberg`: the partitions for `((r - 1) / r) ^ m < ε`, for families of
  points.
* `TopComb.exists_subset_forall_iInter_convexHull_eq_empty`: for any `m` partitions of any set `X`
  some subset with at least `((r - 1) / r) ^ m |X|` points has no induced Tverberg partition.
* `TopComb.exists_epsilon_colorful_tverberg`: the colored version. For `N` sets of `r` points
  consider the partitions into `r` parts with one point of every set. If `p` is the probability that
  a random permutation of `r` elements has a fixed point, then for large `N` there are
  `⌊log ε / log (1 - p)⌋ + 1` such partitions, one of which induces a Tverberg partition on any at
  least `ε N` of the sets.

The partitions correspond to transversals of the sets of the `r` lifts of the points in Sarkaria's
proof of Tverberg's theorem, so that the statements follow from
`TopComb.exists_epsilon_transversals` and `TopComb.exists_epsilon_colorful_transversals`.

## References

* P. Soberón, *Tverberg partitions as weak epsilon-nets*, Combinatorica 39 (2019), 447–458,
  arXiv:1711.11496.
-/

@[expose] public section

open Finset Module

namespace TopComb

open PlusMinus

/-! ### Lifts of the points -/

/-- If `0` lies in the convex hull of the lifts of the points `y k` for the classes `c k`, then the
convex hulls of the classes have a common point. -/
theorem nonempty_iInter_convexHull_of_zero_mem {κ E : Type*} [Fintype κ] [AddCommGroup E]
    [Module ℝ E] {l : ℕ} {y : κ → E} {c : κ → Fin (l + 1)}
    (h : (0 : Fin l → E × ℝ) ∈
      convexHull ℝ (Set.range fun k => classLift (m := l) (y k, (1 : ℝ)) (c k))) :
    (⋂ j, convexHull ℝ (y '' {k | c k = j})).Nonempty := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, w, hw0, hw1, hw⟩ := h
  rw [s.affineCombination_eq_linear_combination _ _ hw1] at hw
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : κ → ℝ, (∀ k, 0 ≤ δ k) ∧ ∑ k, δ k = 1 ∧
      ∑ k, δ k • classLift (m := l) (y k, (1 : ℝ)) (c k) = 0 := by
    refine ⟨fun k => if k ∈ s then w k else 0, fun k => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hk
      exacts [hw0 k hk, le_rfl]
    · rw [← hw1, sum_ite_mem, univ_inter]
    · rw [← hw]
      simp only [ite_smul, zero_smul, sum_ite_mem, univ_inter]
  rw [sum_smul_classLift_eq_zero_iff (fun k => (y k, (1 : ℝ))) c δ] at hδ
  set γ := ∑ k with c k = 0, δ k with hγ
  have h1 : ∀ j, ∑ k with c k = j, δ k = γ := fun j => by
    simpa [Prod.snd_sum] using congrArg Prod.snd (hδ j)
  have h2 : ∀ j, ∑ k with c k = j, δ k • y k = ∑ k with c k = 0, δ k • y k := fun j => by
    simpa [Prod.fst_sum] using congrArg Prod.fst (hδ j)
  have hγ0 : 0 < γ := by
    refine lt_of_le_of_ne (sum_nonneg fun k _ => hδ0 k) fun h0 => ?_
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := c) fun _ _ => mem_univ _] at hδ1
    simp [h1, ← h0] at hδ1
  refine ⟨γ⁻¹ • ∑ k with c k = 0, δ k • y k, Set.mem_iInter.2 fun j => ?_⟩
  rw [← h2 j, smul_sum]
  simp only [← mul_smul]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => mul_nonneg (inv_pos.2 hγ0).le (hδ0 k)) ?_
    fun k hk => subset_convexHull ℝ _ ⟨k, (mem_filter.1 hk).2, rfl⟩
  rw [← mul_sum, h1, inv_mul_cancel₀ hγ0.ne']

/-! ### Partitions of point sets -/

/-- **Tverberg partitions as weak nets, for families of points.** Let `((r - 1) / r) ^ m < ε`. If
`N` is large, then every family of `N` points in a space of dimension `d` has `m` partitions into
`r` classes such that for every subfamily `G` of at least `ε N` points the convex hulls of the parts
that one of the partitions induces on `G` have a common point. This is the upper bound in Theorem
1.3 of P. Soberón, *Tverberg partitions as weak epsilon-nets*, arXiv:1711.11496. -/
theorem exists_epsilon_tverberg {r m : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : (((r : ℝ) - 1) / r) ^ m < ε) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
      N₀ ≤ Fintype.card ι → finrank ℝ E = d → ∀ a : ι → E,
      ∃ P : Fin m → ι → Fin r, ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, (⋂ j, convexHull ℝ (a '' {i | i ∈ G ∧ P k i = j})).Nonempty := by
  obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, by omega⟩
  obtain ⟨N₀, hN₀⟩ := exists_epsilon_transversals hr hε (l * (d + 1))
  refine ⟨N₀, fun {ι E} _ _ _ _ hι hE a => ?_⟩
  obtain ⟨p, hp⟩ := hN₀ (W := Fin l → E × ℝ) hι (by
      rw [finrank_pi_fintype, finrank_prod, hE, finrank_self, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul])
    (fun i => classLift (a i, (1 : ℝ))) fun i => zero_mem_convexHull_range_classLift _
  refine ⟨p, fun G hG => (hp G hG).imp fun k hk => ?_⟩
  have h1 := nonempty_iInter_convexHull_of_zero_mem (y := fun i : G => a i) (c := fun i => p k i)
    (by
      rw [Set.image_eq_range] at hk
      exact hk)
  refine h1.mono (Set.iInter_mono fun j => convexHull_mono ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, ⟨i.2, hi⟩, rfl⟩

/-- **The lower bound for the number of partitions.** For any `m` partitions of a finite set `X`
into `r` parts there is a subset with at least `((r - 1) / r) ^ m |X|` points on which none of the
partitions induces a Tverberg partition, since each of the partitions has a part without points of
the subset. This is the lower bound in Theorem 1.3 of P. Soberón, *Tverberg partitions as weak
epsilon-nets*, arXiv:1711.11496. -/
theorem exists_subset_forall_iInter_convexHull_eq_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r m : ℕ} (hr : 1 ≤ r) (X : Finset E) (P : Fin m → E → Fin r) :
    ∃ Y ⊆ X, (((r : ℝ) - 1) / r) ^ m * #X ≤ #Y ∧
      ∀ k, ⋂ j, convexHull ℝ {y | y ∈ Y ∧ P k y = j} = ∅ := by
  obtain ⟨Y, hYX, hY, h⟩ := exists_subset_forall_exists_color_ne hr X P
  refine ⟨Y, hYX, hY, fun k => ?_⟩
  obtain ⟨j, hj⟩ := h k
  have h1 : {y | y ∈ Y ∧ P k y = j} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun y hy => hj y hy.1 hy.2
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have h2 := Set.mem_iInter.1 hx j
  rw [h1, convexHull_empty] at h2
  exact h2

/-- **Tverberg partitions as weak nets.** Let `r, d ≥ 1` and `0 < ε ≤ 1`. The number
`⌊log (1 / ε) / log (r / (r - 1))⌋ + 1` is the least `m` such that every sufficiently large finite
set `X ⊆ ℝ^d` has `m` partitions into `r` parts with the following property: for every `Y ⊆ X` with
at least `ε |X|` points, one of the partitions induces a Tverberg partition of `Y`. This is
Theorem 1.3 of P. Soberón, *Tverberg partitions as weak epsilon-nets*, arXiv:1711.11496. -/
theorem isLeast_card_epsilon_tverberg {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    IsLeast {m : ℕ | ∃ N₀ : ℕ, ∀ X : Finset (Fin d → ℝ), N₀ ≤ #X →
      ∃ P : Fin m → (Fin d → ℝ) → Fin r, ∀ Y ⊆ X, ε * #X ≤ #Y →
        ∃ k, (⋂ j, convexHull ℝ {y | y ∈ Y ∧ P k y = j}).Nonempty}
      (⌊Real.log (1 / ε) / Real.log (r / ((r : ℝ) - 1))⌋₊ + 1) := by
  classical
  refine ⟨?_, fun m ⟨N₀, hN₀⟩ => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := exists_epsilon_tverberg hr
      ((sub_one_div_pow_lt_iff hr hε hε1 _).2 le_rfl) d
    refine ⟨N₀, fun X hX => ?_⟩
    obtain ⟨P, hP⟩ := hN₀ (ι := X) (by rwa [Fintype.card_coe]) (finrank_fin_fun ℝ) (↑)
    refine ⟨fun k x => if h : x ∈ X then P k ⟨x, h⟩ else ⟨0, hr⟩, fun Y hYX hY => ?_⟩
    obtain ⟨k, hk⟩ := hP {x | x.1 ∈ Y} (by
      rw [Fintype.card_coe]
      refine hY.trans (Nat.cast_le.2 (card_le_card_of_surjOn Subtype.val fun y hy => ?_))
      exact ⟨⟨y, hYX hy⟩, by simpa using hy, rfl⟩)
    refine ⟨k, hk.mono (Set.iInter_mono fun j => convexHull_mono ?_)⟩
    rintro _ ⟨x, ⟨hx, hj⟩, rfl⟩
    exact ⟨by simpa using hx, by simpa using hj⟩
  · rw [← sub_one_div_pow_lt_iff hr hε hε1]
    by_contra! hlt
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq (Fin d → ℝ) N₀
    obtain ⟨P, hP⟩ := hN₀ X hX.ge
    obtain ⟨Y, hYX, hY, h⟩ := exists_subset_forall_iInter_convexHull_eq_empty hr X P
    obtain ⟨k, hk⟩ := hP Y hYX
      ((mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg _)).trans hY)
    exact hk.ne_empty (h k)

/-! ### The colored version -/

/-- The probability that a random permutation of `r` elements has a fixed point. -/
noncomputable def fixedPointProbability (r : ℕ) : ℝ :=
  #{σ : Equiv.Perm (Fin r) | ∃ i, σ i = i} / r.factorial

/-- The probability that a random permutation of `r` elements has no fixed point. -/
theorem one_sub_fixedPointProbability (r : ℕ) :
    1 - fixedPointProbability r = numDerangements r / r.factorial := by
  have h1 : #{σ : Equiv.Perm (Fin r) | ∃ i, σ i = i} + numDerangements r = r.factorial := by
    rw [← card_derangements_fin_eq_numDerangements]
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm (Fin r))))
      fun σ => ∃ i, σ i = i
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h2
    rw [← h2, Nat.add_left_cancel_iff, Fintype.card_subtype]
    congr 1
    ext σ
    refine (mem_filter_univ σ).trans (Iff.trans ?_ (mem_filter_univ σ).symm)
    exact not_exists.symm
  rw [fixedPointProbability, eq_div_iff (by positivity), sub_mul, one_mul,
    div_mul_cancel₀ _ (by positivity), ← h1]
  push_cast
  ring

/-- **The colorful version, for a given number of partitions.** Let `(1 - p) ^ m < ε`, where `p` is
the probability that a random permutation of `r` elements has a fixed point. If `N` is large, then
for `N` families `F i` of `r` points in a space of dimension `d` there are `m` colorful partitions
into the sets `{F i (σ k i j) | i}`, `j < r`, given by permutations `σ k i`, such that for every set
`G` of at least `ε N` indices the convex hulls of the `r` sets `{F i (σ k i j) | i ∈ G}` have a
common point for some `k`. -/
theorem exists_epsilon_colorful_tverberg_of_pow_lt {r m : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : (1 - fixedPointProbability r) ^ m < ε) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
      N₀ ≤ Fintype.card ι → finrank ℝ E = d → ∀ F : ι → Fin r → E,
      ∃ σ : Fin m → ι → Equiv.Perm (Fin r), ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
        ∃ k, (⋂ j, convexHull ℝ ((fun i => F i (σ k i j)) '' G)).Nonempty := by
  obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, by omega⟩
  rw [one_sub_fixedPointProbability] at hε
  obtain ⟨N₀, hN₀⟩ := exists_epsilon_colorful_transversals hε (l * (d + 1))
  refine ⟨N₀, fun {ι E} _ _ _ _ hι hE F => ?_⟩
  obtain ⟨σ, hσ⟩ := hN₀ (W := Fin l → E × ℝ) hι (by
      rw [finrank_pi_fintype, finrank_prod, hE, finrank_self, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul])
    (fun i a c => classLift (F i c, (1 : ℝ)) a) fun i c => zero_mem_convexHull_range_classLift _
  refine ⟨fun k i => (σ k i).symm, fun G hG => (hσ G hG).imp fun k hk => ?_⟩
  have h1 := nonempty_iInter_convexHull_of_zero_mem (y := fun x : G × Fin (l + 1) => F x.1 x.2)
    (c := fun x => σ k x.1 x.2) (by
      refine convexHull_mono ?_ hk
      rintro _ ⟨i, hi, c, rfl⟩
      exact ⟨(⟨i, hi⟩, c), rfl⟩)
  refine h1.mono (Set.iInter_mono fun j => convexHull_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x.1, x.1.2, ?_⟩
  dsimp only
  rw [← show σ k x.1 x.2 = j from hx, Equiv.symm_apply_apply]

/-- **Colorful Tverberg partitions as weak nets.** Let `ε > 0`, `r ≥ 1`, and let `p` be the
probability that a random permutation of `r` elements has a fixed point. If `N` is large, then for
`N` families `F i` of `r` points in a space of dimension `d` there are `⌊log ε / log (1 - p)⌋ + 1`
colorful partitions into the sets `{F i (σ k i j) | i}`, `j < r`, such that for every set `G` of at
least `ε N` indices one of the partitions induces a Tverberg partition of the points of the families
`F i`, `i ∈ G`. This is Theorem 4.2 of P. Soberón, *Tverberg partitions as weak epsilon-nets*,
arXiv:1711.11496. -/
theorem exists_epsilon_colorful_tverberg {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
      N₀ ≤ Fintype.card ι → finrank ℝ E = d → ∀ F : ι → Fin r → E,
      ∃ σ : Fin (⌊Real.log ε / Real.log (1 - fixedPointProbability r)⌋₊ + 1) → ι →
          Equiv.Perm (Fin r),
        ∀ G : Finset ι, ε * Fintype.card ι ≤ #G →
          ∃ k, (⋂ j, convexHull ℝ ((fun i => F i (σ k i j)) '' G)).Nonempty := by
  have h0 : 0 ≤ 1 - fixedPointProbability r := by
    rw [one_sub_fixedPointProbability]
    positivity
  have h1 : 1 - fixedPointProbability r < 1 := by
    rw [one_sub_fixedPointProbability, div_lt_one (by positivity)]
    exact_mod_cast numDerangements_lt_factorial hr
  refine exists_epsilon_colorful_tverberg_of_pow_lt hr ?_ d
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact (pow_lt_iff_floor_log_div_log_lt h0 h1 hε hε1 _).2 (Nat.lt_succ_self _)
  · exact (pow_lt_one₀ h0 h1 (Nat.succ_ne_zero _)).trans hε1

end TopComb
