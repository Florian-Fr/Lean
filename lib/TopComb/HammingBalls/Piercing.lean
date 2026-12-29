module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Cast
public import TopComb.HammingBalls.PointPairs
public import TopComb.Piercing.ManyNets

/-!
# Fractional Helly and `(p, q)` theorems for Hamming balls

Consider Hamming balls of radius `t` in `X^n`. The bounds of this module do not depend on `n`.

* `TopComb.HammingBalls.exists_sq_mul_le_card_ball`: if `X` is finite and an `α`-fraction of the
  pairs of balls intersect, then some point is in an `α² / (2 C(4 t, t) |X|^t)`-fraction of the
  balls;
* `TopComb.HammingBalls.exists_mul_le_card_ball`: if an `α`-fraction of the `(t + 2)`-tuples of
  balls intersect, then some point is in an `α / (e (t + 1))^{t + 1}`-fraction of the balls;
* `TopComb.HammingBalls.exists_piercing_of_finite`: if `X` is finite, `2 ≤ q ≤ t + 1`, and among any
  `p` balls some `q` intersect, then `p^q q^t |X|^{t + 2 - q} 2^{7 t}` points meet all balls;
* `TopComb.HammingBalls.exists_piercing`: if among any `p` balls some `t + 2` intersect, then
  `3 e^{2 t} p^{t + 1}` points meet all balls;
* `TopComb.HammingBalls.exists_forall_card_ball_le`: for infinite `X` the number `t + 2` cannot be
  replaced by `t + 1` in the two theorems for arbitrary `X`.

## Implementation notes

For a finite set `P` of centers let `W(P)` (`candidates t P`) be the set of the points in the balls
around the elements of `P` that agree in every coordinate with some element of `P`. It has at most
`(e |P|)^t` elements. Suppose that the balls around `a_1, …, a_r` have the common point `w`, and let
`F_i` be the set of coordinates in which `w` differs from all of `a_1, …, a_i`. If `W(a_1, …, a_i)`
does not meet the ball around `a_{i + 1}`, then `F_{i + 1} ≠ F_i`. Since `|F_1| ≤ t`, this happens
for at most `t` indices.

## References

* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset

namespace TopComb.HammingBalls

variable {X ι κ : Type*} [DecidableEq X] {n t : ℕ}

/-! ### Candidates -/

section Candidates

/-- The points in all balls of radius `t` around the elements of `P` that agree in every coordinate
with some element of `P`. -/
def candidates (t : ℕ) (P : Finset (Fin n → X)) : Finset (Fin n → X) :=
  {w ∈ Fintype.piFinset fun k => P.image fun p => p k | ∀ p ∈ P, hammingDist p w ≤ t}

theorem mem_candidates {P : Finset (Fin n → X)} {w : Fin n → X} :
    w ∈ candidates t P ↔ (∀ k, ∃ p ∈ P, p k = w k) ∧ ∀ p ∈ P, hammingDist p w ≤ t := by
  simp [candidates]

/-- The coordinates in which `w` differs from all elements of `P`. -/
private def freeCoordinates (P : Finset (Fin n → X)) (w : Fin n → X) : Finset (Fin n) :=
  {k | ∀ p ∈ P, p k ≠ w k}

private theorem mem_freeCoordinates {P : Finset (Fin n → X)} {w : Fin n → X} {k : Fin n} :
    k ∈ freeCoordinates P w ↔ ∀ p ∈ P, p k ≠ w k := by
  simp [freeCoordinates]

/-- A common point of the balls can be changed to an element of `W(P)`. -/
private theorem exists_mem_candidates {P : Finset (Fin n → X)} (hP : P.Nonempty) {w : Fin n → X}
    (hw : ∀ p ∈ P, hammingDist p w ≤ t) :
    ∃ w' ∈ candidates t P, (∀ x, hammingDist x w' ≤ hammingDist x w + #(freeCoordinates P w)) ∧
      ∀ x, (∀ k ∈ freeCoordinates P w, x k ≠ w k) → hammingDist x w' ≤ hammingDist x w := by
  obtain ⟨p₀, hp₀⟩ := hP
  let w' : Fin n → X := fun k => if k ∈ freeCoordinates P w then p₀ k else w k
  have h1 : ∀ k ∈ freeCoordinates P w, w' k = p₀ k := fun k hk => ite_eq_left hk
  have h2 : ∀ k ∉ freeCoordinates P w, w' k = w k := fun k hk => ite_eq_right hk
  have h3 : ∀ x, (∀ k ∈ freeCoordinates P w, x k ≠ w k) → hammingDist x w' ≤ hammingDist x w := by
    refine fun x hx => card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases hkF : k ∈ freeCoordinates P w
    · exact hx k hkF
    · rw [← h2 k hkF]
      exact (mem_filter.1 hk).2
  refine ⟨w', mem_candidates.2 ⟨fun k => ?_, fun p hp => (h3 p fun k hk =>
    (mem_filter.1 hk).2 p hp).trans (hw p hp)⟩, fun x => ?_, h3⟩
  · by_cases hkF : k ∈ freeCoordinates P w
    · exact ⟨p₀, hp₀, (h1 k hkF).symm⟩
    · rw [h2 k hkF]
      by_contra hcon
      push Not at hcon
      exact hkF (mem_filter.2 ⟨mem_univ _, hcon⟩)
  · refine le_trans (card_le_card fun k hk => ?_) (card_union_le _ _)
    by_cases hkF : k ∈ freeCoordinates P w
    · exact mem_union_right _ hkF
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [← h2 k hkF]
      exact (mem_filter.1 hk).2

/-- If `W(P)` does not meet the ball around `x`, then `x` agrees with a common point `w` of the
balls in a coordinate in which `w` differs from all elements of `P`. -/
private theorem exists_mem_freeCoordinates {P : Finset (Fin n → X)} (hP : P.Nonempty)
    {w x : Fin n → X} (hw : ∀ p ∈ P, hammingDist p w ≤ t) (hx : hammingDist x w ≤ t)
    (hno : ∀ w' ∈ candidates t P, t < hammingDist x w') :
    ∃ k ∈ freeCoordinates P w, x k = w k := by
  obtain ⟨w', hw', -, h⟩ := exists_mem_candidates hP hw
  by_contra hcon
  push Not at hcon
  exact absurd ((h x hcon).trans hx) (not_le.2 (hno w' hw'))

/-- The number of the coordinates in which a common point `w` differs from all points of a sequence
decreases as long as the sets `W` of the initial segments do not meet the next ball. -/
private theorem card_freeCoordinates_add_card_le [LinearOrder κ] (b : κ → Fin n → X)
    {w : Fin n → X} (J : Finset κ) (hJ : J.Nonempty) (hw : ∀ j ∈ J, hammingDist (b j) w ≤ t)
    (hno : ∀ i ∈ J, {j ∈ J | j < i}.Nonempty →
      ∀ w' ∈ candidates t ({j ∈ J | j < i}.image b), t < hammingDist (b i) w') :
    #(freeCoordinates (J.image b) w) + #J ≤ t + 1 := by
  induction J using Finset.induction_on_max with
  | empty => exact absurd hJ (by simp)
  | insert i J hi ih =>
    have hiJ : i ∉ J := fun h => lt_irrefl _ (hi i h)
    have hlt : {j ∈ insert i J | j < i} = J := by
      ext j
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2.ne, fun h => ⟨.inr h, hi j h⟩⟩
    rw [card_insert_of_notMem hiJ]
    rcases J.eq_empty_or_nonempty with rfl | hJ'
    · have h1 : #(freeCoordinates (({i} : Finset κ).image b) w) ≤ hammingDist (b i) w :=
        card_le_card fun k hk => mem_filter.2 ⟨mem_univ _,
          (mem_filter.1 hk).2 (b i) (by simp)⟩
      have h2 := hw i (by simp)
      simpa using h1.trans h2
    · have h1 := ih hJ' (fun j hj => hw j (mem_insert_of_mem hj)) fun j hj => by
        have h2 : {l ∈ insert i J | l < j} = {l ∈ J | l < j} := by
          rw [filter_insert, ite_eq_right (hi j hj).asymm]
        have h3 := hno j (mem_insert_of_mem hj)
        rwa [h2] at h3
      have h2 := hno i (mem_insert_self i J)
      rw [hlt] at h2
      obtain ⟨k, hk, hki⟩ := exists_mem_freeCoordinates (hJ'.image b)
        (fun p hp => by
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          exact hw j (mem_insert_of_mem hj)) (hw i (mem_insert_self i J)) (h2 hJ')
      have h3 : freeCoordinates ((insert i J).image b) w ⊂ freeCoordinates (J.image b) w := by
        refine (ssubset_iff_of_subset fun l hl => mem_freeCoordinates.2 fun p hp =>
          mem_freeCoordinates.1 hl p (image_subset_image (subset_insert i J) hp)).2
            ⟨k, hk, fun h => ?_⟩
        exact mem_freeCoordinates.1 h (b i) (mem_image_of_mem b (mem_insert_self i J)) hki
      have := card_lt_card h3
      omega

/-- **Lemma 4.6 (1) of N. Alon, Z. Jin and B. Sudakov**, arXiv:2405.10275: the set `W(P)` has at
most `(e |P|)^t` elements. -/
theorem card_candidates_le {P : Finset (Fin n → X)} (hP : P.Nonempty) :
    (#(candidates t P) : ℝ) ≤ (Real.exp 1 * #P) ^ t := by
  rcases (candidates t P).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p₀, hp₀⟩ := hP
  have hw := mem_candidates.1 hw₀
  let D (k : Fin n) : Finset X := (P.image fun p => p k).erase (p₀ k)
  let U : Finset (Σ _ : Fin n, X) := univ.sigma D
  have hU : #U ≤ #P * t := by
    have h1 : ∀ k, #(D k) ≤ #{p ∈ P | p k ≠ w₀ k} := by
      intro k
      have h2 : p₀ k ∈ P.image fun p => p k := mem_image_of_mem _ hp₀
      have h3 : w₀ k ∈ P.image fun p => p k := by
        obtain ⟨p, hp, hpk⟩ := hw.1 k
        exact mem_image.2 ⟨p, hp, hpk⟩
      rw [card_erase_of_mem h2, ← card_erase_of_mem h3]
      refine (card_le_card fun x hx => ?_).trans (card_image_le (f := fun p => p k))
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_of_mem_erase hx)
      exact mem_image_of_mem (fun p : Fin n → X => p k)
        (mem_filter.2 ⟨hp, ne_of_mem_erase hx⟩)
    rw [card_sigma]
    refine (sum_le_sum fun k _ => h1 k).trans ?_
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    exact (sum_le_card_nsmul P _ t fun p hp => hw.2 p hp).trans (by simp)
  -- an element is determined by the coordinates in which it differs from `p₀`
  let φ (w : Fin n → X) : Finset (Σ _ : Fin n, X) :=
    ({k | p₀ k ≠ w k} : Finset (Fin n)).image fun k => ⟨k, w k⟩
  have hφ : ∀ w k, (⟨k, w k⟩ : Σ _ : Fin n, X) ∈ φ w ↔ p₀ k ≠ w k := by
    intro w k
    constructor
    · intro h
      obtain ⟨l, hl, h2⟩ := mem_image.1 h
      obtain rfl : l = k := congrArg Sigma.fst h2
      exact (mem_filter.1 hl).2
    · exact fun h => mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
  have h1 : #(candidates t P) ≤ #((Iic t).biUnion fun i => U.powersetCard i) := by
    refine card_le_card_of_injOn φ (fun w hw => ?_) fun w _ w' _ h => ?_
    · have hw := mem_candidates.1 (mem_coe.1 hw)
      refine mem_coe.2 (mem_biUnion.2 ⟨#(φ w), mem_Iic.2 (card_image_le.trans (hw.2 p₀ hp₀)),
        mem_powersetCard.2 ⟨fun s hs => ?_, rfl⟩⟩)
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hs
      refine mem_sigma.2 ⟨mem_univ _, mem_erase.2 ⟨(mem_filter.1 hk).2.symm, ?_⟩⟩
      obtain ⟨p, hp, hpk⟩ := hw.1 k
      exact mem_image.2 ⟨p, hp, hpk⟩
    · funext k
      have key : ∀ v v' : Fin n → X, φ v = φ v' → p₀ k ≠ v k → v k = v' k := by
        intro v v' h hk
        have h2 := (hφ v k).2 hk
        rw [h] at h2
        obtain ⟨l, -, h3⟩ := mem_image.1 h2
        obtain rfl : l = k := congrArg Sigma.fst h3
        simpa using h3.symm
      by_cases h2 : p₀ k = w k
      · by_cases h3 : p₀ k = w' k
        · exact h2.symm.trans h3
        · exact (key w' w h.symm h3).symm
      · exact key w w' h h2
  have h2 : #(candidates t P) ≤ ∑ i ∈ Iic t, (#P * t).choose i := by
    refine h1.trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
    rw [card_powersetCard]
    exact Nat.choose_le_choose i hU
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h3 : #(candidates 0 P) ≤ 1 := by simpa using h2
    simpa using (by exact_mod_cast h3 : (#(candidates 0 P) : ℝ) ≤ 1)
  · have hP1 : 1 ≤ #P := card_pos.2 ⟨p₀, hp₀⟩
    have h3 := Piercing.sum_choose_le_exp_mul_div_pow (n := #P * t) ht
      (Nat.le_mul_of_pos_left t hP1)
    refine (by exact_mod_cast h2 : (#(candidates t P) : ℝ) ≤ _).trans (h3.trans (le_of_eq ?_))
    have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp

end Candidates

/-! ### Points near two given points -/

section Covering

/-- **Lemma 4.3 of N. Alon, Z. Jin and B. Sudakov**, arXiv:2405.10275. For `δ ≤ t` and two points
`a` and `b` there are `C(4 t - δ, t - δ) |X|^{t - δ}` points that meet all balls of radius `t` with
a center `p` at distance at most `min (dist(a, b), 2 t - δ)` from `a` and at most `2 t` from `b`. -/
theorem exists_covering_by_distance [Fintype X] [Nonempty X] {δ : ℕ} (hδ : δ ≤ t)
    (a b : Fin n → X) :
    ∃ Y : Finset (Fin n → X), #Y ≤ (4 * t - δ).choose (t - δ) * Fintype.card X ^ (t - δ) ∧
      ∀ p, hammingDist a p ≤ hammingDist a b → hammingDist a p ≤ 2 * t - δ →
        hammingDist b p ≤ 2 * t → ∃ y ∈ Y, hammingDist p y ≤ t := by
  classical
  by_cases hab : hammingDist a b ≤ t
  · refine ⟨{a}, ?_, fun p hp _ _ => ⟨a, mem_singleton_self a, ?_⟩⟩
    · rw [card_singleton]
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos Fintype.card_pos)
    · rw [hammingDist_comm]
      exact hp.trans hab
  by_cases hab' : hammingDist a b ≤ 4 * t - δ
  swap
  · refine ⟨∅, by simp, fun p _ hp hp' => absurd ?_ hab'⟩
    have := hammingDist_triangle a p b
    rw [hammingDist_comm p b] at this
    omega
  let D : Finset (Fin n) := {k | a k ≠ b k}
  have hD : #D = hammingDist a b := rfl
  refine ⟨(D.powersetCard (t - δ)).biUnion fun T =>
    Fintype.piFinset fun k => if k ∈ T then univ else {a k}, ?_, fun p hp hp' hbp => ?_⟩
  · refine (card_biUnion_le_card_mul _ _ (Fintype.card X ^ (t - δ)) fun T hT => ?_).trans ?_
    · rw [Fintype.card_piFinset]
      have h1 : ∀ k, #(if k ∈ T then (univ : Finset X) else {a k}) =
          if k ∈ T then Fintype.card X else 1 := fun k => by split_ifs <;> simp
      simp only [h1]
      rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter,
        (mem_powersetCard.1 hT).2]
    · rw [card_powersetCard, hD]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hab')
  · let E : Finset (Fin n) := {k | a k ≠ p k}
    have hE : #E = hammingDist a p := rfl
    have h1 : #(E \ D) ≤ t := by
      have h2 : #(E \ D) + #(D \ E) ≤ hammingDist b p := by
        rw [← card_union_of_disjoint (disjoint_left.2 fun k hk hk' =>
          (mem_sdiff.1 hk).2 (mem_sdiff.1 hk').1)]
        refine card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [D, E, mem_union, mem_sdiff, mem_filter, mem_univ, true_and, not_not] at hk
        rcases hk with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rwa [← h4]
        · rw [← h4]
          exact h3.symm
      have h3 := card_sdiff_add_card_inter E D
      have h4 := card_sdiff_add_card_inter D E
      rw [inter_comm] at h4
      omega
    obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq (min_le_left #(E ∩ D) (t - δ))
    obtain ⟨T, hIT, hTD, hT⟩ := exists_subsuperset_card_eq (hI.trans inter_subset_right)
      (by omega : #I ≤ t - δ) (by omega : t - δ ≤ #D)
    refine ⟨fun k => if k ∈ T then p k else a k, mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨hTD, hT⟩,
      Fintype.mem_piFinset.2 fun k => ?_⟩, ?_⟩
    · split_ifs <;> simp
    · have h2 : hammingDist p (fun k => if k ∈ T then p k else a k) ≤ #(E \ I) := by
        refine card_le_card fun k hk => ?_
        have h3 : p k ≠ if k ∈ T then p k else a k := (mem_filter.1 hk).2
        by_cases hkT : k ∈ T
        · rw [ite_eq_left hkT] at h3
          exact absurd rfl h3
        · rw [ite_eq_right hkT] at h3
          exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h3.symm⟩, fun h => hkT (hIT h)⟩
      refine h2.trans ?_
      rw [card_sdiff_of_subset (hI.trans inter_subset_left)]
      have h3 := card_sdiff_add_card_inter E D
      omega

end Covering

/-! ### Fractional Helly theorems -/

section Fractional

variable [Fintype ι]

private theorem exists_max_card (a : ι → Fin n → X) (hι : Nonempty ι) :
    ∃ w, (∀ w', #{i | hammingDist (a i) w' ≤ t} ≤ #{i | hammingDist (a i) w ≤ t}) ∧
      1 ≤ #{i | hammingDist (a i) w ≤ t} := by
  obtain ⟨i₀⟩ := hι
  let f (w : Fin n → X) : ℕ := #{i | hammingDist (a i) w ≤ t}
  have h1 : (Set.range f).Finite := (Set.finite_Iic (Fintype.card ι)).subset (by
    rintro _ ⟨w, rfl⟩
    exact card_le_univ _)
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h1.exists_maximal ⟨f (a i₀), Set.mem_range_self _⟩
  have h2 : ∀ w', f w' ≤ f w := fun w' => by
    rcases le_total (f w') (f w) with h | h
    · exact h
    · exact hw ⟨w', rfl⟩ h
  exact ⟨w, h2, (card_pos.2 ⟨i₀, by simp⟩ : 0 < f (a i₀)).trans_le (h2 _)⟩

/-- A set of `N` points that meets all balls with indices in `Z` gives `|Z| ≤ N H`, where `H` is the
largest number of balls with a common point. -/
private theorem card_le_mul_of_hit {a : ι → Fin n → X} {w : Fin n → X}
    (hw : ∀ w', #{i | hammingDist (a i) w' ≤ t} ≤ #{i | hammingDist (a i) w ≤ t}) {Z : Finset ι}
    {Y : Finset (Fin n → X)} (h : ∀ i ∈ Z, ∃ y ∈ Y, hammingDist (a i) y ≤ t) :
    #Z ≤ #Y * #{i | hammingDist (a i) w ≤ t} := by
  classical
  refine (card_le_card fun i hi => ?_).trans
    (card_biUnion_le_card_mul Y (fun y => {i | hammingDist (a i) y ≤ t}) _ fun y _ => hw y)
  obtain ⟨y, hy, hiy⟩ := h i hi
  exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨mem_univ _, hiy⟩⟩

/-- Every set with `r` elements comes from `r!` sequences. -/
private theorem factorial_mul_card_le [DecidableEq ι] {r : ℕ} {𝒢 : Finset (Finset ι)}
    (h𝒢 : ∀ S ∈ 𝒢, #S = r) :
    r.factorial * #𝒢 ≤ #{g : Fin r → ι | Function.Injective g ∧ univ.image g ∈ 𝒢} := by
  have h1 : ∀ S ∈ 𝒢, ∃ e : Fin r → ι, Function.Injective e ∧ univ.image e = S := by
    intro S hS
    let e := (S.equivFinOfCardEq (h𝒢 S hS)).symm
    refine ⟨fun i => e i, fun i j h => e.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  have : Nonempty (Fin r → ι) := (h1 S₀ hS₀).nonempty
  choose! e he using h1
  have h2 : #(𝒢 ×ˢ (univ : Finset (Equiv.Perm (Fin r)))) = r.factorial * #𝒢 := by
    rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
  rw [← h2]
  have h3 : ∀ S (σ : Equiv.Perm (Fin r)), univ.image (e S ∘ σ) = univ.image (e S) := by
    intro S σ
    rw [← image_image, image_univ_of_surjective σ.surjective]
  refine card_le_card_of_injOn (fun p => e p.1 ∘ p.2) (fun p hp => ?_) fun p hp p' hp' h => ?_
  · have hp1 := (mem_product.1 (mem_coe.1 hp)).1
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, (he _ hp1).1.comp p.2.injective, ?_⟩)
    rw [h3, (he _ hp1).2]
    exact hp1
  · have hp1 := (mem_product.1 (mem_coe.1 hp)).1
    have hp1' := (mem_product.1 (mem_coe.1 hp')).1
    have h4 : p.1 = p'.1 := by
      rw [← (he _ hp1).2, ← (he _ hp1').2, ← h3 _ p.2, ← h3 _ p'.2]
      exact congrArg (fun g => univ.image g) h
    refine Prod.ext h4 (Equiv.ext fun i => (he _ hp1).1 ?_)
    have h5 := congrFun h i
    simp only [Function.comp_apply] at h5
    rw [h5, h4]

open scoped Classical in
/-- **Theorem 4.1 (1) of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. Let `m` Hamming balls of radius `t` in `X^n` with a finite set
`X` be given. If at least `α C(m, 2)` pairs of the balls intersect, then some point is in at least
`α² m / (2 C(4 t, t) |X|^t)` balls. -/
theorem exists_sq_mul_le_card_ball [Nonempty ι] [Fintype X] [Nonempty X]
    (a : ι → Fin n → X) (t : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : α * (Fintype.card ι).choose 2 ≤
      #{S ∈ powersetCard 2 (univ : Finset ι) | ∃ w, ∀ i ∈ S, hammingDist (a i) w ≤ t}) :
    ∃ w, α ^ 2 / (2 * (4 * t).choose t * Fintype.card X ^ t) * Fintype.card ι ≤
      (#{i | hammingDist (a i) w ≤ t} : ℝ) := by
  obtain ⟨w, hw, -⟩ := exists_max_card (t := t) a inferInstance
  refine ⟨w, ?_⟩
  set H := #{i | hammingDist (a i) w ≤ t}
  set m := Fintype.card ι with hm
  have hm1 : 1 ≤ m := Fintype.card_pos
  let N (v : ι) : Finset ι := {u | hammingDist (a u) (a v) ≤ 2 * t}
  -- the number of the pairs of near centers
  have hpairs : α * m ^ 2 ≤ ∑ v, (#(N v) : ℝ) := by
    set 𝒢 := {S ∈ powersetCard 2 (univ : Finset ι) | ∃ w, ∀ i ∈ S, hammingDist (a i) w ≤ t}
    have h1 := factorial_mul_card_le (r := 2) (𝒢 := 𝒢) fun S hS =>
      (mem_powersetCard.1 (mem_filter.1 hS).1).2
    have h2 : #{g : Fin 2 → ι | Function.Injective g ∧ univ.image g ∈ 𝒢} + m ≤
        ∑ v, #(N v) := by
      rw [← card_sigma, hm, ← card_univ, ← card_map ⟨fun i : ι => (⟨i, i⟩ : Σ _ : ι, ι),
        fun i j h => congrArg Sigma.fst h⟩]
      have h3 : #{g : Fin 2 → ι | Function.Injective g ∧ univ.image g ∈ 𝒢} =
          #(({g : Fin 2 → ι | Function.Injective g ∧ univ.image g ∈ 𝒢} : Finset _).image
            fun g => (⟨g 0, g 1⟩ : Σ _ : ι, ι)) := by
        refine (card_image_of_injective _ fun g g' h => funext fun i => ?_).symm
        fin_cases i
        · exact congrArg Sigma.fst h
        · exact congrArg (fun s : Σ _ : ι, ι => s.2) h
      rw [h3, ← card_union_of_disjoint]
      · refine card_le_card fun s hs => mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        rcases mem_union.1 hs with hs | hs
        · obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
          obtain ⟨v, hv⟩ := (mem_filter.1 (mem_filter.1 hg).2.2).2
          have h4 := hv (g 0) (mem_image_of_mem g (mem_univ 0))
          have h5 := hv (g 1) (mem_image_of_mem g (mem_univ 1))
          have h6 := hammingDist_triangle (a (g 1)) v (a (g 0))
          rw [hammingDist_comm v] at h6
          exact h6.trans (by omega)
        · obtain ⟨i, -, rfl⟩ := mem_map.1 hs
          exact (hammingDist_self _).le.trans (Nat.zero_le _)
      · refine disjoint_left.2 fun s hs hs' => ?_
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
        obtain ⟨i, -, hi⟩ := mem_map.1 hs'
        have h4 : i = g 0 := congrArg Sigma.fst hi
        have h5 : i = g 1 := congrArg (fun s : Σ _ : ι, ι => s.2) hi
        exact absurd ((mem_filter.1 hg).2.1 (h4.symm.trans h5)) (by simp)
    have h3 : 2 * #𝒢 + m ≤ ∑ v, #(N v) := (Nat.add_le_add_right h1 m).trans h2
    have h4 : (2 : ℝ) * #𝒢 + m ≤ ∑ v, (#(N v) : ℝ) := by exact_mod_cast h3
    rw [Nat.cast_choose_two] at h
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith [mul_nonneg (sub_nonneg.2 hα1) (zero_le_one.trans hm0)]
  -- triples `(x, y, z)` for which `z` is near `x` and `y`
  let Z (p : ι × ι) : Finset ι := {z | hammingDist (a p.1) (a z) ≤ hammingDist (a p.1) (a p.2) ∧
    hammingDist (a p.1) (a z) ≤ 2 * t ∧ hammingDist (a p.2) (a z) ≤ 2 * t}
  have hZ : ∀ p, #(Z p) ≤ (4 * t).choose t * Fintype.card X ^ t * H := by
    intro p
    obtain ⟨Y, hY, hYZ⟩ := exists_covering_by_distance (Nat.zero_le t) (a p.1) (a p.2)
    refine (card_le_mul_of_hit hw fun z hz => ?_).trans (Nat.mul_le_mul_right H hY)
    have h1 := (mem_filter.1 hz).2
    exact hYZ (a z) h1.1 h1.2.1 h1.2.2
  have htriples : ∑ v, #(N v) ^ 2 ≤ 2 * ∑ p, #(Z p) := by
    let T : Finset (Σ _ : ι, ι × ι) := univ.sigma fun v => N v ×ˢ N v
    have h1 : #T = ∑ v, #(N v) ^ 2 := by
      rw [card_sigma]
      exact sum_congr rfl fun v _ => by rw [card_product, sq]
    let A (s : Σ _ : ι, ι × ι) : Prop :=
      hammingDist (a s.2.1) (a s.1) ≤ hammingDist (a s.2.1) (a s.2.2)
    have hT : ∀ s ∈ T, hammingDist (a s.2.1) (a s.1) ≤ 2 * t ∧
        hammingDist (a s.2.2) (a s.1) ≤ 2 * t := fun s hs => by
      have h2 := mem_product.1 (mem_sigma.1 hs).2
      exact ⟨(mem_filter.1 h2.1).2, (mem_filter.1 h2.2).2⟩
    rw [← h1, ← card_filter_add_card_filter_not A, two_mul, ← card_sigma]
    refine Nat.add_le_add ?_ ?_
    · refine card_le_card_of_injOn (fun s => ⟨(s.2.1, s.2.2), s.1⟩) (fun s hs => ?_) ?_
      · have h2 := mem_filter.1 (mem_coe.1 hs)
        exact mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h2.2, hT s h2.1⟩⟩)
      · rintro ⟨v, u, u'⟩ - ⟨x, y, y'⟩ - h
        simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl
    · refine card_le_card_of_injOn (fun s => ⟨(s.2.1, s.1), s.2.2⟩) (fun s hs => ?_) ?_
      · have h2 := mem_filter.1 (mem_coe.1 hs)
        have h3 := (not_le.1 h2.2).le
        have h4 := hT s h2.1
        refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2
          ⟨mem_univ _, h3, h3.trans h4.1, ?_⟩⟩)
        rw [hammingDist_comm]
        exact h4.2
      · rintro ⟨v, u, u'⟩ - ⟨x, y, y'⟩ - h
        simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl
  set K : ℝ := (4 * t).choose t * Fintype.card X ^ t with hK
  have hK0 : 0 < K := by
    have h1 : 0 < (4 * t).choose t := Nat.choose_pos (by omega)
    have h2 : 0 < Fintype.card X := Fintype.card_pos
    positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : ∑ v, (#(N v) : ℝ) ^ 2 ≤ 2 * (m ^ 2 * (K * H)) := by
    have h2 : ∑ p, #(Z p) ≤ m ^ 2 * ((4 * t).choose t * Fintype.card X ^ t * H) := by
      refine (sum_le_card_nsmul univ _ _ fun p _ => hZ p).trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_prod, smul_eq_mul, sq]
    have h3 := htriples.trans (Nat.mul_le_mul_left 2 h2)
    rw [hK]
    exact_mod_cast h3
  have h2 : (∑ v, (#(N v) : ℝ)) ^ 2 ≤ m * ∑ v, (#(N v) : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun v => (#(N v) : ℝ))
    rwa [card_univ] at this
  have h3 : (α * m ^ 2) ^ 2 ≤ (∑ v, (#(N v) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpairs 2
  have h4 : m ^ 3 * (α ^ 2 * m) ≤ m ^ 3 * (2 * K * H) := by
    have h5 := mul_le_mul_of_nonneg_left h1 hm0.le
    nlinarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  rw [mul_assoc 2, ← hK, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

open scoped Classical in
/-- **Theorem 4.1 (2) of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. Let `m` Hamming balls of radius `t` in `X^n` be given. If at
least `α C(m, t + 2)` of the sets of `t + 2` balls have a common point, then some point is in at
least `α m / (e (t + 1))^{t + 1}` balls. -/
theorem exists_mul_le_card_ball [Nonempty ι] (a : ι → Fin n → X) (t : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : α * (Fintype.card ι).choose (t + 2) ≤
      #{S ∈ powersetCard (t + 2) (univ : Finset ι) | ∃ w, ∀ i ∈ S, hammingDist (a i) w ≤ t}) :
    ∃ w, α / (Real.exp 1 * (t + 1)) ^ (t + 1) * Fintype.card ι ≤
      (#{i | hammingDist (a i) w ≤ t} : ℝ) := by
  obtain ⟨w, hw, hw1⟩ := exists_max_card (t := t) a inferInstance
  refine ⟨w, ?_⟩
  set H := #{i | hammingDist (a i) w ≤ t}
  set m := Fintype.card ι with hm
  set y : ℝ := Real.exp 1 * (t + 1) with hy
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hy2 : 2 * ((t : ℝ) + 1) ≤ y := mul_le_mul_of_nonneg_right he (by linarith)
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hyt : 1 ≤ y ^ t := one_le_pow₀ hy1
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hw1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rcases lt_or_ge m (2 * (t + 1)) with hsmall | hlarge
  · -- one ball is enough
    have h1 : (m : ℝ) ≤ 2 * (t + 1) := by exact_mod_cast hsmall.le
    have h2 : y ≤ y ^ (t + 1) := le_self_pow₀ hy1 (by omega)
    have h3 : α * m ≤ m := mul_le_of_le_one_left hm0 hα1
    have h4 : y ^ (t + 1) ≤ H * y ^ (t + 1) := le_mul_of_one_le_left (by positivity) hH1
    linarith
  set 𝒢 := {S ∈ powersetCard (t + 2) (univ : Finset ι) | ∃ w, ∀ i ∈ S, hammingDist (a i) w ≤ t}
  have h1 := factorial_mul_card_le (r := t + 2) (𝒢 := 𝒢) fun S hS =>
    (mem_powersetCard.1 (mem_filter.1 hS).1).2
  -- in every sequence some ball meets the set `W` of the balls before it
  let P (j : Fin (t + 2)) (g : Fin (t + 2) → ι) : Finset (Fin n → X) :=
    ({i | i < j} : Finset (Fin (t + 2))).image fun i => a (g i)
  let G (j : Fin (t + 2)) : Finset (Fin (t + 2) → ι) :=
    {g | Function.Injective g ∧ (P j g).Nonempty ∧
      ∃ w' ∈ candidates t (P j g), hammingDist (a (g j)) w' ≤ t}
  have h2 : ({g : Fin (t + 2) → ι | Function.Injective g ∧ univ.image g ∈ 𝒢} : Finset _) ⊆
      ({j | j ≠ 0} : Finset (Fin (t + 2))).biUnion G := by
    intro g hg
    obtain ⟨hinj, hg⟩ := (mem_filter.1 hg).2
    obtain ⟨v, hv⟩ := (mem_filter.1 hg).2
    by_contra hcon
    have h3 := card_freeCoordinates_add_card_le (t := t) (fun i => a (g i)) (w := v) univ
      univ_nonempty (fun i _ => hv _ (mem_image_of_mem g (mem_univ i)))
      (fun j _ hj w' hw' => by
        by_contra hle
        refine hcon (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2
          ⟨mem_univ _, hinj, hj.image _, w', hw', not_lt.1 hle⟩⟩)
        rintro rfl
        obtain ⟨i, hi⟩ := hj
        exact absurd (mem_filter.1 hi).2 (Fin.not_lt_zero i))
    rw [card_univ, Fintype.card_fin] at h3
    omega
  have hinj : #{f : Fin (t + 1) → ι | Function.Injective f} = m.descFactorial (t + 1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin]
  have h3 : ∀ j, (#(G j) : ℝ) ≤ y ^ t * H * m.descFactorial (t + 1) := by
    intro j
    have h4 : ∀ f ∈ (G j).image fun g => g ∘ j.succAbove,
        #{g ∈ G j | g ∘ j.succAbove = f} ≤ ⌊y ^ t⌋₊ * H := by
      intro f hf
      obtain ⟨g₀, hg₀, rfl⟩ := mem_image.1 hf
      have hPg : ∀ g : Fin (t + 2) → ι, g ∘ j.succAbove = g₀ ∘ j.succAbove → P j g = P j g₀ := by
        refine fun g hg => image_congr fun i hi => ?_
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (mem_filter.1 (mem_coe.1 hi)).2.ne
        exact congrArg a (congrFun hg l)
      have h5 : #{g ∈ G j | g ∘ j.succAbove = g₀ ∘ j.succAbove} ≤
          #{i | ∃ w' ∈ candidates t (P j g₀), hammingDist (a i) w' ≤ t} := by
        refine card_le_card_of_injOn (fun g => g j) (fun g hg => ?_) fun g hg g' hg' h => ?_
        · have h6 := mem_filter.1 (mem_coe.1 hg)
          have h7 := (mem_filter.1 h6.1).2.2.2
          rw [hPg g h6.2] at h7
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h7⟩)
        · have h6 := (mem_filter.1 (mem_coe.1 hg)).2.trans (mem_filter.1 (mem_coe.1 hg')).2.symm
          funext i
          rcases eq_or_ne i j with rfl | hij
          · exact h
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
            exact congrFun h6 l
      refine h5.trans ((card_le_mul_of_hit hw fun i hi => (mem_filter.1 hi).2).trans
        (Nat.mul_le_mul_right H (Nat.le_floor ?_)))
      refine (card_candidates_le (mem_filter.1 hg₀).2.2.1).trans ?_
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) t
      have h6 : #(P j g₀) ≤ t + 1 := by
        refine card_image_le.trans ?_
        rw [filter_gt_eq_Iio, Fin.card_Iio]
        have := j.2
        omega
      exact_mod_cast h6
    have h5 := card_le_mul_card_image (f := fun g => g ∘ j.succAbove) (G j) _ h4
    have h6 : #((G j).image fun g => g ∘ j.succAbove) ≤ m.descFactorial (t + 1) := by
      rw [← hinj]
      refine card_le_card fun f hf => ?_
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.1.comp Fin.succAbove_right_injective⟩
    calc (#(G j) : ℝ) ≤ ((⌊y ^ t⌋₊ * H * m.descFactorial (t + 1) : ℕ) : ℝ) := by
          exact_mod_cast h5.trans (Nat.mul_le_mul_left _ h6)
      _ = ⌊y ^ t⌋₊ * H * m.descFactorial (t + 1) := by push_cast; ring
      _ ≤ _ := by
          have := Nat.floor_le (by positivity : 0 ≤ y ^ t)
          gcongr
  -- the two estimates of the number of sequences
  have h4 : ((t + 2).factorial * #𝒢 : ℝ) ≤ (t + 1) * (y ^ t * H * m.descFactorial (t + 1)) := by
    have h5 : ((t + 2).factorial * #𝒢 : ℝ) ≤ ∑ j ∈ ({j | j ≠ 0} : Finset (Fin (t + 2))),
        (#(G j) : ℝ) := by
      exact_mod_cast h1.trans ((card_le_card h2).trans card_biUnion_le)
    refine h5.trans ((sum_le_card_nsmul _ _ _ fun j _ => h3 j).trans (le_of_eq ?_))
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h5 : α * m.descFactorial (t + 2) ≤ (t + 2).factorial * #𝒢 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (t + 2).factorial : (0 : ℝ) ≤ _)]
  have h6 : (0 : ℝ) < m.descFactorial (t + 1) := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  rw [Nat.descFactorial_succ] at h5
  push_cast [Nat.cast_sub (by omega : t + 1 ≤ m)] at h5
  have h7 : α * (m - (t + 1)) ≤ (t + 1) * (y ^ t * H) := by
    refine le_of_mul_le_mul_right ?_ h6
    linarith
  have h8 : 2 * ((t : ℝ) + 1) ≤ m := by exact_mod_cast hlarge
  have h9 : α * m ≤ 2 * (α * (m - (t + 1))) := by nlinarith
  calc α * m ≤ 2 * (t + 1) * (y ^ t * H) := by linarith
    _ ≤ y * (y ^ t * H) := mul_le_mul_of_nonneg_right hy2 (by positivity)
    _ = H * y ^ (t + 1) := by ring

end Fractional

/-! ### Theorems of `(p, q)` type -/

section Piercing

/-- Elements of `Z` that are pairwise not related such that every element is related to an element
of `Z` with at least the same value of `d`. -/
private theorem exists_net (d : ι → ℕ) (R : ι → ι → Prop) (hR : ∀ i, R i i) (A : Finset ι) :
    ∃ Z ⊆ A, (∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ¬ R i j ∨ ¬ R j i) ∧
      ∀ i ∈ A, ∃ z ∈ Z, R i z ∧ d i ≤ d z := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    obtain ⟨z, hz, hmax⟩ := exists_max_image A d hA
    obtain ⟨Z, hZ, hZ1, hZ2⟩ := ih {i ∈ A | ¬ R i z}
      ((filter_ssubset).2 ⟨z, hz, fun h => h (hR z)⟩)
    have hZz : ∀ i ∈ Z, ¬ R i z := fun i hi => (mem_filter.1 (hZ hi)).2
    refine ⟨insert z Z, insert_subset hz (hZ.trans (filter_subset _ _)), ?_, fun i hi => ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hj with rfl | hj'
      · exact absurd rfl hij
      · exact .inr (hZz j hj')
      · exact .inl (hZz i hi')
      · exact hZ1 i hi' j hj' hij
    · by_cases h : R i z
      · exact ⟨z, mem_insert_self z Z, h, hmax i hi⟩
      · obtain ⟨z', hz', h'⟩ := hZ2 i (mem_filter.2 ⟨hi, h⟩)
        exact ⟨z', mem_insert_of_mem hz', h'⟩

variable {p q : ℕ}

/-- A longest sequence of indices such that the sets `W` for fewer than `q` members do not meet the
later balls, and such that no `q` balls have a common point. -/
private theorem exists_sequence [Nonempty ι] (a : ι → Fin n → X) (hq : 2 ≤ q)
    (h : ∀ S : Finset ι, #S = p → ∃ Q ⊆ S, #Q = q ∧ ∃ w, ∀ i ∈ Q, hammingDist (a i) w ≤ t) :
    ∃ l < p, ∃ x : ℕ → ι, ∀ i : ι,
      (∃ J ⊆ range l, J.Nonempty ∧ #J ≤ q - 1 ∧
        ∃ w ∈ candidates t (J.image fun j => a (x j)), hammingDist (a i) w ≤ t) ∨
      ∃ J ⊆ range l, #J = q - 1 ∧ ∃ w, (∀ j ∈ J, hammingDist (a (x j)) w ≤ t) ∧
        hammingDist (a i) w ≤ t ∧ #(freeCoordinates (J.image fun j => a (x j)) w) + #J ≤ t + 1 ∧
          ∀ w' ∈ candidates t (J.image fun j => a (x j)), t < hammingDist (a i) w' := by
  classical
  let Q (l : ℕ) (x : ℕ → ι) : Prop := ∀ i < l, (∀ J ⊆ range i, J.Nonempty → #J ≤ q - 1 →
    ∀ w ∈ candidates t (J.image fun j => a (x j)), t < hammingDist (a (x i)) w) ∧
      ∀ J ⊆ range i, #J = q - 1 →
        ¬ ∃ w, (∀ j ∈ J, hammingDist (a (x j)) w ≤ t) ∧ hammingDist (a (x i)) w ≤ t
  have hQp : ∀ l x, Q l x → l < p := by
    intro l x hQ
    by_contra hlp
    have hinj : ∀ i < l, ∀ j < i, x i ≠ x j := by
      intro i hi j hj hij
      have h1 := (hQ i hi).1 {j} (by simpa using hj) (singleton_nonempty j) (by simp; omega)
        (a (x j)) (mem_candidates.2 ⟨fun k => ⟨a (x j), by simp, rfl⟩, by simp⟩)
      rw [hij, hammingDist_self] at h1
      omega
    have hinj' : Set.InjOn x (range p) := by
      intro i hi j hj hij
      have hi' := mem_range.1 (mem_coe.1 hi)
      have hj' := mem_range.1 (mem_coe.1 hj)
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd hij.symm (hinj j (by omega) i h1)
      · exact h1
      · exact absurd hij (hinj i (by omega) j h1)
    obtain ⟨T, hT, hTq, w, hw⟩ := h ((range p).image x) (by
      rw [card_image_of_injOn hinj', card_range])
    obtain ⟨J, hJ, rfl⟩ := subset_image_iff.1 hT
    rw [card_image_of_injOn (hinj'.mono (coe_subset.2 hJ))] at hTq
    have hJ0 : J.Nonempty := card_pos.1 (by omega)
    have hmax := J.max'_mem hJ0
    refine (hQ (J.max' hJ0) (by have := mem_range.1 (hJ hmax); omega)).2 (J.erase (J.max' hJ0))
      (fun j hj => mem_range.2 (lt_of_le_of_ne (J.le_max' j (mem_of_mem_erase hj))
        (ne_of_mem_erase hj))) (by rw [card_erase_of_mem hmax, hTq])
      ⟨w, fun j hj => hw _ (mem_image_of_mem x (mem_of_mem_erase hj)),
        hw _ (mem_image_of_mem x hmax)⟩
  -- a longest sequence
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (ℕ → ι))
  have h0 : ∃ x, Q 0 x := ⟨x₀, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨x, hx⟩ := Nat.findGreatest_spec (P := fun l => ∃ x, Q l x) (Nat.zero_le p) h0
  set l := Nat.findGreatest (fun l => ∃ x, Q l x) p with hl
  refine ⟨l, hQp l x hx, x, fun i => ?_⟩
  by_contra hcon
  push Not at hcon
  -- the sequence can be extended by `i`
  have h1 : Q (l + 1) (Function.update x l i) := by
    have hupd : ∀ j ≤ l, ∀ J ⊆ range j, ∀ s ∈ J, Function.update x l i s = x s :=
      fun j hj J hJ s hs => Function.update_of_ne (by have := mem_range.1 (hJ hs); omega) _ _
    have himg : ∀ j ≤ l, ∀ J ⊆ range j, (J.image fun s => a (Function.update x l i s)) =
        J.image fun s => a (x s) := fun j hj J hJ =>
      image_congr fun s hs => congrArg a (hupd j hj J hJ s hs)
    intro j hj
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
    · refine ⟨fun J hJ hJ0 hJq => ?_, fun J hJ hJq ⟨w, hw, hw'⟩ => ?_⟩
      · rw [himg j hj'.le J hJ, Function.update_of_ne hj'.ne]
        exact (hx j hj').1 J hJ hJ0 hJq
      · refine (hx j hj').2 J hJ hJq ⟨w, fun s hs => ?_, ?_⟩
        · have := hw s hs
          rwa [hupd j hj'.le J hJ s hs] at this
        · rwa [Function.update_of_ne hj'.ne] at hw'
    · refine ⟨fun J hJ hJ0 hJq => ?_, fun J hJ hJq ⟨w, hw, hw'⟩ => ?_⟩
      · rw [himg l le_rfl J hJ, Function.update_self]
        exact hcon.1 J hJ hJ0 hJq
      · rw [Function.update_self] at hw'
        have hw2 : ∀ s ∈ J, hammingDist (a (x s)) w ≤ t := fun s hs => by
          have := hw s hs
          rwa [hupd l le_rfl J hJ s hs] at this
        have hJ0 : J.Nonempty := card_pos.1 (by omega)
        obtain ⟨w', hw3, hw4⟩ := hcon.2 J hJ hJq w hw2 hw'
          (card_freeCoordinates_add_card_le (fun s => a (x s)) J hJ0 hw2 fun s hs hs0 => by
            refine (hx s (mem_range.1 (hJ hs))).1 _
              (fun r hr => mem_range.2 (mem_filter.1 hr).2) hs0
              ((card_le_card (filter_subset _ _)).trans hJq.le))
        exact absurd (hcon.1 J hJ hJ0 hJq.le w' hw3) (not_lt.2 hw4)
  have h2 := Nat.le_findGreatest (P := fun l => ∃ x, Q l x) (hQp _ _ h1).le ⟨_, h1⟩
  omega

private theorem sum_choose_le_pow (l r : ℕ) : ∑ i ∈ Iic r, l.choose i ≤ (l + 1) ^ r := by
  rw [add_pow, show Iic r = range (r + 1) by ext; simp]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact (Nat.choose_le_pow l i).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hi))))

/-- The union of the sets `W` for at most `r` members of a sequence. -/
private theorem exists_union_candidates (b : ℕ → Fin n → X) (l r : ℕ) :
    ∃ Y : Finset (Fin n → X),
      (#Y : ℝ) ≤ (∑ i ∈ Iic r, l.choose i : ℕ) * (Real.exp 1 * r) ^ t ∧
        ∀ J ⊆ range l, J.Nonempty → #J ≤ r → candidates t (J.image b) ⊆ Y := by
  classical
  obtain ⟨𝒥, h𝒥⟩ : ∃ 𝒥 : Finset (Finset ℕ), ∀ J, J ∈ 𝒥 ↔ J ⊆ range l ∧ J.Nonempty ∧ #J ≤ r :=
    ⟨{J ∈ (range l).powerset | J.Nonempty ∧ #J ≤ r}, fun J => by rw [mem_filter, mem_powerset]⟩
  refine ⟨𝒥.biUnion fun J => candidates t (J.image b), ?_, fun J hJ hJ0 hJr w hw =>
    mem_biUnion.2 ⟨J, (h𝒥 J).2 ⟨hJ, hJ0, hJr⟩, hw⟩⟩
  have h1 : #𝒥 ≤ ∑ i ∈ Iic r, l.choose i := by
    refine (card_le_card (t := (Iic r).biUnion fun i => (range l).powersetCard i)
      fun J hJ => ?_).trans (card_biUnion_le.trans (by simp))
    have h2 := (h𝒥 J).1 hJ
    exact mem_biUnion.2 ⟨#J, mem_Iic.2 h2.2.2, mem_powersetCard.2 ⟨h2.1, rfl⟩⟩
  calc (#(𝒥.biUnion fun J => candidates t (J.image b)) : ℝ) ≤
        ∑ J ∈ 𝒥, (#(candidates t (J.image b)) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ J ∈ 𝒥, (Real.exp 1 * r) ^ t := by
        refine sum_le_sum fun J hJ => ?_
        have h2 := ((h𝒥 J).1 hJ).2
        refine (card_candidates_le (h2.1.image b)).trans
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) t)
        exact_mod_cast card_image_le.trans h2.2
    _ = #𝒥 * (Real.exp 1 * r) ^ t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)

/-- **Theorem 4.2 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275, the case `q = t + 2`. If among any `p` balls of a family of
Hamming balls of radius `t` in `X^n` some `t + 2` have a common point, then there are at most
`3 e^{2 t} p^{t + 1}` points that meet all balls. -/
theorem exists_piercing (a : ι → Fin n → X) (hp : t + 2 ≤ p)
    (h : ∀ S : Finset ι, #S = p →
      ∃ Q ⊆ S, #Q = t + 2 ∧ ∃ w, ∀ i ∈ Q, hammingDist (a i) w ≤ t) :
    ∃ Y : Finset (Fin n → X), (#Y : ℝ) ≤ 3 * Real.exp (2 * t) * p ^ (t + 1) ∧
      ∀ i, ∃ y ∈ Y, hammingDist (a i) y ≤ t := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun i => (hι.false i).elim⟩
  obtain ⟨l, hl, x, hx⟩ := exists_sequence a (by omega) h
  obtain ⟨Y, hY, hY'⟩ := exists_union_candidates (t := t) (fun j => a (x j)) l (t + 1)
  refine ⟨Y, hY.trans ?_, fun i => ?_⟩
  · have h1 : ((∑ i ∈ Iic (t + 1), l.choose i : ℕ) : ℝ) ≤
        (Real.exp 1 * p / (t + 1 : ℕ)) ^ (t + 1) := by
      refine le_trans ?_ (Piercing.sum_choose_le_exp_mul_div_pow (by omega) (by omega))
      exact_mod_cast sum_le_sum fun i _ => Nat.choose_le_choose i hl.le
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    have h2 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
    set r : ℝ := ((t + 1 : ℕ) : ℝ)
    have hr : 0 < r := by linarith
    have h3 : (Real.exp 1 * p / r) ^ (t + 1) * (Real.exp 1 * r) ^ t =
        Real.exp 1 * (Real.exp 1 ^ t * Real.exp 1 ^ t) * p ^ (t + 1) / r := by
      rw [div_pow, mul_pow, mul_pow, pow_succ r]
      field_simp
      ring
    have h4 : Real.exp 1 ^ t * Real.exp 1 ^ t = Real.exp (2 * t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [h3, h4]
    refine (div_le_self (by positivity) h2).trans ?_
    have h5 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    gcongr
  · rcases hx i with ⟨J, hJ, hJ0, hJq, w, hw, hiw⟩ | ⟨J, -, hJq, w, hw, hiw, hF, hno⟩
    · exact ⟨w, hY' J hJ hJ0 hJq hw, hiw⟩
    · -- the second case does not occur
      have hJ0 : J.Nonempty := card_pos.1 (by omega)
      obtain ⟨k, hk, -⟩ := exists_mem_freeCoordinates (hJ0.image fun j => a (x j)) (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
        exact hw j hj) hiw hno
      have := card_pos.2 ⟨k, hk⟩
      omega

/-- **Theorem 4.2 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275, for a finite set `X`. Let `2 ≤ q ≤ t + 1`. If among any `p` of
finitely many Hamming balls of radius `t` in `X^n` some `q` have a common point, then there are at
most `p^q q^t |X|^{t + 2 - q} 2^{7 t}` points that meet all balls. -/
theorem exists_piercing_of_finite [Fintype ι] [Fintype X] [Nonempty X] (a : ι → Fin n → X)
    (hq : 2 ≤ q) (hqt : q ≤ t + 1)
    (h : ∀ S : Finset ι, #S = p → ∃ Q ⊆ S, #Q = q ∧ ∃ w, ∀ i ∈ Q, hammingDist (a i) w ≤ t) :
    ∃ Y : Finset (Fin n → X),
      (#Y : ℝ) ≤ p ^ q * q ^ t * Fintype.card X ^ (t + 2 - q) * 2 ^ (7 * t) ∧
        ∀ i, ∃ y ∈ Y, hammingDist (a i) y ≤ t := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun i => (hι.false i).elim⟩
  obtain ⟨l, hl, x, hx⟩ := exists_sequence a hq h
  obtain ⟨Y₁, hY₁, hY₁'⟩ := exists_union_candidates (t := t) (fun j => a (x j)) l (q - 1)
  set δ := q - 2 with hδ
  set K := (4 * t - δ).choose (t - δ) * Fintype.card X ^ (t - δ) with hK
  choose Y₂ hY₂ hY₂' using fun u v : Fin n → X =>
    exists_covering_by_distance (t := t) (δ := δ) (by omega) u v
  -- the points for a set `J` with `q - 1` elements
  have key : ∀ J : Finset ℕ, ∃ Y : Finset (Fin n → X), J.Nonempty →
      #Y ≤ #(candidates t (J.image fun j => a (x j))) * (p * K) ∧
        ∀ i, (∃ w ∈ candidates t (J.image fun j => a (x j)), hammingDist w (a i) ≤ 2 * t - δ) →
          ∃ y ∈ Y, hammingDist (a i) y ≤ t := by
    intro J
    set W := candidates t (J.image fun j => a (x j))
    rcases W.eq_empty_or_nonempty with hW | hW
    · exact ⟨∅, fun _ => ⟨by simp, fun i ⟨w, hw, _⟩ => by simp [hW] at hw⟩⟩
    let d (i : ι) : ℕ := W.inf' hW fun w => hammingDist w (a i)
    obtain ⟨Z, -, hZ1, hZ2⟩ := exists_net d (fun i j => hammingDist (a i) (a j) ≤ 2 * t)
      (fun i => by simp) univ
    have hZp : #Z ≤ p := by
      by_contra hcon
      obtain ⟨T, hTZ, hT⟩ := exists_subset_card_eq (not_le.1 hcon).le
      obtain ⟨Q, hQ, hQq, w, hw⟩ := h T hT
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < #Q)
      have h1 := hammingDist_triangle (a i) w (a j)
      have h2 := hw i hi
      have h3 := hw j hj
      rw [hammingDist_comm w] at h1
      have h4 := hammingDist_comm (a i) (a j)
      rcases hZ1 i (hTZ (hQ hi)) j (hTZ (hQ hj)) hij with h5 | h5 <;> omega
    refine ⟨(W ×ˢ Z).biUnion fun s => Y₂ s.1 (a s.2), fun _ => ⟨?_, fun i ⟨w, hw, hwi⟩ => ?_⟩⟩
    · refine (card_biUnion_le_card_mul _ _ K fun s _ => hY₂ _ _).trans ?_
      rw [card_product, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right K hZp)
    · obtain ⟨z, hz, hiz, hdz⟩ := hZ2 i (mem_univ i)
      obtain ⟨w', hw', hdw'⟩ := exists_mem_eq_inf' hW fun w => hammingDist w (a i)
      have h1 : hammingDist w' (a i) ≤ hammingDist w' (a z) :=
        (hdw'.symm.le.trans hdz).trans (inf'_le _ hw')
      have h2 : hammingDist w' (a i) ≤ 2 * t - δ := (hdw'.symm.le.trans (inf'_le _ hw)).trans hwi
      obtain ⟨y, hy, hiy⟩ := hY₂' w' (a z) (a i) h1 h2 (by rw [hammingDist_comm]; exact hiz)
      exact ⟨y, mem_biUnion.2 ⟨(w', z), mem_product.2 ⟨hw', hz⟩, hy⟩, hiy⟩
  choose Y₃ hY₃ using key
  refine ⟨Y₁ ∪ ((range l).powersetCard (q - 1)).biUnion Y₃, ?_, fun i => ?_⟩
  · -- the number of points
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    set E : ℝ := (Real.exp 1 * q) ^ t with hE
    have hE0 : 0 ≤ E := by positivity
    have hq1 : (Real.exp 1 * (q - 1 : ℕ)) ^ t ≤ E :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.sub_le q 1) (by positivity)) t
    have h1 : (#Y₁ : ℝ) ≤ p ^ (q - 1) * E := by
      refine hY₁.trans (mul_le_mul ?_ hq1 (by positivity) (by positivity))
      exact_mod_cast (sum_choose_le_pow l (q - 1)).trans (Nat.pow_le_pow_left hl _)
    have h2 : (#(((range l).powersetCard (q - 1)).biUnion Y₃) : ℝ) ≤
        p ^ (q - 1) * (E * (p * K)) := by
      calc (#(((range l).powersetCard (q - 1)).biUnion Y₃) : ℝ) ≤
            ∑ J ∈ (range l).powersetCard (q - 1), (#(Y₃ J) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ J ∈ (range l).powersetCard (q - 1), E * (p * K) := by
            refine sum_le_sum fun J hJ => ?_
            have hJq := (mem_powersetCard.1 hJ).2
            have hJ0 : J.Nonempty := card_pos.1 (by omega)
            have h3 : (#(candidates t (J.image fun j => a (x j))) : ℝ) ≤ E := by
              refine (card_candidates_le (hJ0.image _)).trans (le_trans ?_ hq1)
              refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_
                (by positivity)) t
              exact_mod_cast card_image_le.trans hJq.le
            have h4 : (#(Y₃ J) : ℝ) ≤ #(candidates t (J.image fun j => a (x j))) * (p * K) := by
              exact_mod_cast (hY₃ J hJ0).1
            exact h4.trans <| mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (l.choose (q - 1) : ℝ) * (E * (p * K)) := by
            rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Nat.choose_le_pow l (q - 1)).trans (Nat.pow_le_pow_left hl.le _)
    have h3 : (#(Y₁ ∪ ((range l).powersetCard (q - 1)).biUnion Y₃) : ℝ) ≤
        p ^ (q - 1) * E + p ^ (q - 1) * (E * (p * K)) :=
      (by exact_mod_cast card_union_le _ _ :
        (#(Y₁ ∪ ((range l).powersetCard (q - 1)).biUnion Y₃) : ℝ) ≤ _).trans (add_le_add h1 h2)
    refine h3.trans ?_
    have hX : (1 : ℝ) ≤ (Fintype.card X : ℝ) ^ (t - δ) :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    have hKle : (K : ℝ) ≤ 2 ^ (4 * t) * Fintype.card X ^ (t - δ) := by
      rw [hK]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))
    set M : ℝ := 2 ^ (4 * t) * Fintype.card X ^ (t - δ) with hM
    have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hX
    have h4 : E * 2 ≤ q ^ t * 2 ^ (3 * t) := by
      have h5 : Real.exp 1 ^ t * 2 ≤ 2 ^ (3 * t) := by
        have h6 : Real.exp 1 ^ t ≤ 4 ^ t :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) t
        have h7 : (2 : ℝ) ≤ 2 ^ t := le_self_pow₀ one_le_two (by omega)
        calc Real.exp 1 ^ t * 2 ≤ 4 ^ t * 2 ^ t := mul_le_mul h6 h7 (by norm_num) (by positivity)
          _ = 2 ^ (3 * t) := by rw [← mul_pow, pow_mul]; norm_num
      rw [hE, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ t)]
    have h5 : (p : ℝ) ^ q = p ^ (q - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h6 : (1 : ℝ) + p * K ≤ 2 * (p * M) := by
      have h7 := mul_le_mul_of_nonneg_left hKle (zero_le_one.trans hp1)
      have h8 : 1 ≤ p * M := one_le_mul_of_one_le_of_one_le hp1 hM1
      linarith
    calc (p : ℝ) ^ (q - 1) * E + p ^ (q - 1) * (E * (p * K)) =
          p ^ (q - 1) * E * (1 + p * K) := by ring
      _ ≤ p ^ (q - 1) * E * (2 * (p * M)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = p ^ q * M * (E * 2) := by rw [h5]; ring
      _ ≤ p ^ q * M * (q ^ t * 2 ^ (3 * t)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by
          rw [hM, show t - δ = t + 2 - q by omega, show 7 * t = 4 * t + 3 * t by ring, pow_add]
          ring
  · rcases hx i with ⟨J, hJ, hJ0, hJq, w, hw, hiw⟩ | ⟨J, hJ, hJq, w, hw, hiw, hF, -⟩
    · exact ⟨w, mem_union_left _ (hY₁' J hJ hJ0 hJq hw), hiw⟩
    · have hJ0 : J.Nonempty := card_pos.1 (by omega)
      obtain ⟨w', hw', h1, -⟩ := exists_mem_candidates (hJ0.image fun j => a (x j)) (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
        exact hw j hj)
      obtain ⟨y, hy, hiy⟩ := (hY₃ J hJ0).2 i ⟨w', hw', by
        rw [hammingDist_comm]
        exact (h1 (a i)).trans (by omega)⟩
      exact ⟨y, mem_union_right _ (mem_biUnion.2 ⟨J, mem_powersetCard.2 ⟨hJ, hJq⟩, hy⟩), hiy⟩

/-- **Sharpness of the number `t + 2`** in Theorems 4.1 (2) and 4.2 of N. Alon, Z. Jin and
B. Sudakov, arXiv:2405.10275. For an infinite set `X` and every `m` there are `m` Hamming balls of
radius `t` in `X^{t + 1}` such that any `t + 1` of them have a common point and no point is in more
than `t + 1` of them. -/
theorem exists_forall_card_ball_le (X : Type*) [DecidableEq X] [Infinite X] (t m : ℕ) :
    ∃ a : Fin m → Fin (t + 1) → X,
      (∀ S : Finset (Fin m), #S ≤ t + 1 → ∃ w, ∀ i ∈ S, hammingDist (a i) w ≤ t) ∧
        ∀ w, #{i | hammingDist (a i) w ≤ t} ≤ t + 1 := by
  classical
  let g : ℕ ↪ X := Infinite.natEmbedding X
  have key : ∀ (i : Fin m) (w : Fin (t + 1) → X),
      hammingDist (fun _ => g i) w ≤ t ↔ ∃ k, g i = w k := by
    intro i w
    refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
    · by_contra hcon
      push Not at hcon
      have h1 : hammingDist (fun _ => g i) w = t + 1 := by
        simp [hammingDist, filter_true_of_mem fun k _ => hcon k]
      omega
    · refine Nat.lt_succ_iff.1 ((card_lt_card (t := univ) ?_).trans_eq (by simp))
      exact (ssubset_iff_of_subset (subset_univ _)).2 ⟨k, mem_univ _, by simpa using hk⟩
  refine ⟨fun i _ => g i, fun S hS => ?_, fun w => ?_⟩
  · refine ⟨fun k => if h : (k : ℕ) < #S then g (S.equivFin.symm ⟨k, h⟩ : Fin m) else g 0,
      fun i hi => (key i _).2 ⟨⟨S.equivFin ⟨i, hi⟩, (S.equivFin ⟨i, hi⟩).2.trans_le hS⟩, ?_⟩⟩
    simp
  · have h1 : #(univ.image w) ≤ t + 1 := card_image_le.trans (by simp)
    refine (card_le_card_of_injOn (fun i : Fin m => g i) (fun i hi => ?_)
      fun i _ j _ h => Fin.ext (g.injective h)).trans h1
    obtain ⟨k, hk⟩ := (key i w).1 (mem_filter.1 (mem_coe.1 hi)).2
    exact mem_coe.2 (mem_image.2 ⟨k, mem_univ _, hk.symm⟩)

end Piercing

end TopComb.HammingBalls
