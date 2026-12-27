module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Perm
public import TopComb.Piercing.RandomBoxes
public import TopComb.Piercing.RectangleFamilies

@[expose] public section

/-!
# Random points and disjoint rectangles

Let a finitely supported probability measure in the plane give mass at least `1 / r` to every member
of a family of axis-parallel rectangles.

* `TopComb.Piercing.Rectangles.sum_productWeight_missed_le`: **the lemma on random samples**. For
  `m` independent random points, the probability that the members without a chosen point contain `s`
  pairwise disjoint ones is at most `(1080 * (e r / (2 s)) ^ 2 * exp (-m / (60 r))) ^ s`.

For the proof, `s` further pairs of points are drawn. If the sample misses `s` disjoint members,
then with probability at least `s! / (60 r ^ 2) ^ s` the boxes of these pairs lie in different ones
of them and have mass at least `1 / (60 r)`. On the other hand the boxes are pairwise disjoint with
probability at most `18 ^ s * s! / (2 s)!`, and then the sample misses their union with probability
at most `exp (-m s / (60 r))`.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
* W. Rao, T. Eom, M. Kim, *Piercing boxes and products of trees*, arXiv:2610.16703.
-/

noncomputable section

open Finset
open scoped Nat

namespace TopComb.Piercing

variable {ι κ α X : Type*} [Fintype ι] [Fintype κ] [Fintype α]

open scoped Classical in
/-- The probability that `m = |ι|` independent draws miss a set `S` is at most
`exp (-m * μ(S))`. -/
theorem sum_productWeight_avoid_le [DecidableEq ι] {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a)
    (hp : ∑ a, p a = 1) (z : α → X) (S : Set X) :
    ∑ f : ι → α with ∀ i, z (f i) ∉ S, productWeight p f ≤
      Real.exp (-(Fintype.card ι * pointMass p z S)) := by
  have h1 : ∑ f : ι → α with ∀ i, z (f i) ∉ S, productWeight p f =
      ∏ _i : ι, ∑ a, p a * if z a ∉ S then 1 else 0 := by
    rw [← sum_productWeight_mul_prod p fun _ a => if z a ∉ S then 1 else 0, sum_filter]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with h
    · rw [prod_congr rfl fun i _ => ite_eq_left (h i), prod_const_one, mul_one]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (ite_eq_right (not_not.2 hi)), mul_zero]
  have h2 : ∑ a, p a * (if z a ∉ S then 1 else 0) = 1 - pointMass p z S := by
    rw [pointMass, sum_filter, ← hp, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [hp]
  have h3 := pointMass_le_sum hp0 z S
  rw [h1, h2, prod_const, card_univ, ← mul_neg, Real.exp_nat_mul]
  rw [hp] at h3
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-pointMass p z S)]) _

/-- The mass of a union of disjoint sets. -/
theorem sum_pointMass_le {p : α → ℝ} (z : α → X) {B : κ → Set X}
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∑ i, pointMass p z (B i) = pointMass p z (⋃ i, B i) := by
  classical
  simp only [pointMass]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    exact Set.disjoint_left.1 (hB hij) (mem_filter.1 ha).2 (mem_filter.1 ha').2

namespace Rectangles

theorem IsRectangle.uIcc_subset {R : Set (ℝ × ℝ)} (hR : IsRectangle R) {u v : ℝ × ℝ} (hu : u ∈ R)
    (hv : v ∈ R) : Set.uIcc u v ⊆ R := by
  obtain ⟨I, J, -, hI, -, hJ, rfl⟩ := hR
  rw [Set.uIcc_prod_eq]
  exact Set.prod_mono (hI.uIcc_subset hu.1 hv.1) (hJ.uIcc_subset hu.2 hv.2)

open scoped Classical in
/-- If `R i`, `i ∈ κ`, are `s` pairwise disjoint rectangles of mass at least `β`, then the boxes of
`s` random pairs of points lie in different rectangles `R i` and have mass at least `β / 60` with
probability at least `s! * (β ^ 2 / 60) ^ s`. -/
theorem factorial_mul_pow_le_sum [DecidableEq κ] {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (z : α → ℝ × ℝ)
    {R : κ → Set (ℝ × ℝ)} (hR : ∀ i, IsRectangle (R i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) {β : ℝ} (hβ : 0 < β)
    (h : ∀ i, β ≤ pointMass p z (R i)) :
    (Fintype.card κ)! * (β ^ 2 / 60) ^ Fintype.card κ ≤
      ∑ c : κ → α × α with (Pairwise fun i j => Disjoint (Set.uIcc (z (c i).1) (z (c i).2))
          (Set.uIcc (z (c j).1) (z (c j).2))) ∧
        (∀ i, β / 60 ≤ pointMass p z (Set.uIcc (z (c i).1) (z (c i).2))) ∧
        ∀ i, Set.uIcc (z (c i).1) (z (c i).2) ⊆ ⋃ j, R j,
      productWeight (fun x : α × α => p x.1 * p x.2) c := by
  let A : κ → Finset (α × α) := fun i => {x | (z x.1 ∈ R i ∧ z x.2 ∈ R i) ∧
    β / 60 ≤ pointMass p z (Set.uIcc (z x.1) (z x.2))}
  have hA (i : κ) : β ^ 2 / 60 ≤ ∑ x ∈ A i, p x.1 * p x.2 :=
    sq_div_sixty_le_sum hp0 z (fun _ hu _ hv => (hR i).uIcc_subset hu hv) hβ (h i)
  have hp2 (x : α × α) : 0 ≤ p x.1 * p x.2 := mul_nonneg (hp0 _) (hp0 _)
  have h1 (σ : Equiv.Perm κ) : (β ^ 2 / 60) ^ Fintype.card κ ≤
      ∑ c ∈ Fintype.piFinset fun i => A (σ i),
        productWeight (fun x : α × α => p x.1 * p x.2) c := by
    simp only [productWeight]
    rw [← prod_univ_sum (f := fun _ (x : α × α) => p x.1 * p x.2), ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hA (σ i)
  calc _ = ∑ _σ : Equiv.Perm κ, (β ^ 2 / 60) ^ Fintype.card κ := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun σ _ => h1 σ
    _ = _ := (sum_biUnion fun σ _ σ' _ hne => ?_).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun c hc => ?_)
        fun c _ _ => productWeight_nonneg hp2 c
  · rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    refine hne (Equiv.ext fun i => ?_)
    by_contra hi
    exact Set.disjoint_left.1 (hd hi) (mem_filter.1 (Fintype.mem_piFinset.1 hc i)).2.1.1
      (mem_filter.1 (Fintype.mem_piFinset.1 hc' i)).2.1.1
  · obtain ⟨σ, -, hσ⟩ := mem_biUnion.1 hc
    have h2 (i : κ) := (mem_filter.1 (Fintype.mem_piFinset.1 hσ i)).2
    have h3 (i : κ) : Set.uIcc (z (c i).1) (z (c i).2) ⊆ R (σ i) :=
      (hR _).uIcc_subset (h2 i).1.1 (h2 i).1.2
    exact mem_filter.2 ⟨mem_univ _, fun i j hij =>
      (hd (σ.injective.ne hij)).mono (h3 i) (h3 j), fun i => (h2 i).2,
      fun i => (h3 i).trans (Set.subset_iUnion R _)⟩

open scoped Classical in
/-- **The lemma on random samples** (S. Zerbib, arXiv:2612.25000). Let the probability measure with
masses `p a` at the points `z a` of the plane give mass at least `1 / r` to every member of a family
of axis-parallel rectangles. For `m` independent random points, the probability that there are `s`
pairwise disjoint members without a chosen point is at most
`(1080 * (e r / (2 s)) ^ 2 * exp (-m / (60 r))) ^ s`. -/
theorem sum_productWeight_missed_le {J : Type*} {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a)
    (hp : ∑ a, p a = 1) (z : α → ℝ × ℝ) {F : J → Set (ℝ × ℝ)} (hF : ∀ i, IsRectangle (F i))
    {r : ℝ} (hr : 0 < r) (hmass : ∀ i, 1 / r ≤ pointMass p z (F i)) (m s : ℕ) :
    ∑ P : Fin m → α with ∃ t : Finset J, #t = s ∧ (t : Set J).PairwiseDisjoint F ∧
        ∀ i ∈ t, ∀ j, z (P j) ∉ F i, productWeight p P ≤
      (1080 * (Real.exp 1 * r / (2 * s)) ^ 2 * Real.exp (-(m / (60 * r)))) ^ s := by
  set E : Finset (Fin m → α) := {P | ∃ t : Finset J, #t = s ∧ (t : Set J).PairwiseDisjoint F ∧
    ∀ i ∈ t, ∀ j, z (P j) ∉ F i} with hE
  have hE0 : 0 ≤ ∑ P ∈ E, productWeight p P := sum_nonneg fun P _ => productWeight_nonneg hp0 P
  let box : (Fin s → α × α) → Fin s → Set (ℝ × ℝ) := fun c i => Set.uIcc (z (c i).1) (z (c i).2)
  let W : (Fin s → α × α) → ℝ := productWeight fun x : α × α => p x.1 * p x.2
  have hW (c) : 0 ≤ W c := productWeight_nonneg (fun x => mul_nonneg (hp0 _) (hp0 _)) c
  let good : Finset (Fin s → α × α) := {c | (Pairwise fun i j => Disjoint (box c i) (box c j)) ∧
    ∀ i, 1 / r / 60 ≤ pointMass p z (box c i)}
  -- the lower bound
  have h1 : ∀ P ∈ E, (s ! : ℝ) * ((1 / r) ^ 2 / 60) ^ s ≤
      ∑ c ∈ good, W c * if ∀ j, z (P j) ∉ ⋃ i, box c i then 1 else 0 := by
    intro P hP
    obtain ⟨t, ht, htd, htP⟩ := (mem_filter.1 hP).2
    let e : Fin s ≃ t := (t.equivFinOfCardEq ht).symm
    have h2 := factorial_mul_pow_le_sum (κ := Fin s) hp0 z (R := fun i => F (e i))
      (fun i => hF _) (fun i j hij => htd (e i).2 (e j).2
        fun h => hij (e.injective (Subtype.ext h))) (one_div_pos.2 hr) fun i => hmass _
    rw [Fintype.card_fin] at h2
    refine h2.trans ?_
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun c _ => ?_
    split_ifs with h3 h4 h5 h5
    · rw [mul_one]
    · refine absurd (fun j hj => ?_) h5
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hj
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (h3.2.2 i hi)
      exact htP _ (e k).2 j hk
    · exact absurd ⟨h3.1, h3.2.1⟩ h4
    · exact mul_nonneg (hW c) zero_le_one
    · rw [mul_zero]
    · exact le_rfl
  -- the upper bound
  have h2 : (∑ P ∈ E, productWeight p P) * (s ! * ((1 / r) ^ 2 / 60) ^ s) ≤
      (∑ c ∈ good, W c) * Real.exp (-(m / (60 * r))) ^ s := by
    calc _ ≤ ∑ P ∈ E, productWeight p P *
          ∑ c ∈ good, W c * if ∀ j, z (P j) ∉ ⋃ i, box c i then 1 else 0 := by
          rw [sum_mul]
          exact sum_le_sum fun P hP =>
            mul_le_mul_of_nonneg_left (h1 P hP) (productWeight_nonneg hp0 P)
      _ ≤ ∑ P : Fin m → α, productWeight p P *
          ∑ c ∈ good, W c * if ∀ j, z (P j) ∉ ⋃ i, box c i then 1 else 0 := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun P _ _ =>
            mul_nonneg (productWeight_nonneg hp0 P) (sum_nonneg fun c _ => mul_nonneg (hW c) ?_)
          split_ifs <;> simp
      _ = ∑ c ∈ good, W c *
          ∑ P : Fin m → α with ∀ j, z (P j) ∉ ⋃ i, box c i, productWeight p P := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun P _ => ?_
          split_ifs <;> ring
      _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (hW c)
          have hc := (mem_filter.1 hc).2
          have h4 := sum_productWeight_avoid_le (ι := Fin m) hp0 hp z (⋃ i, box c i)
          refine le_trans (le_of_eq (sum_congr (by congr) fun _ _ => rfl)) (h4.trans ?_)
          rw [← Real.exp_nat_mul, Fintype.card_fin]
          refine Real.exp_le_exp.2 ?_
          have h3 : (s : ℝ) * (1 / r / 60) ≤ pointMass p z (⋃ i, box c i) := by
            rw [← sum_pointMass_le (B := box c) z hc.1]
            simpa using card_nsmul_le_sum univ _ _ fun i _ => hc.2 i
          rw [mul_neg, neg_le_neg_iff]
          calc (s : ℝ) * (m / (60 * r)) = m * (s * (1 / r / 60)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m)
  have h3 : (∑ c ∈ good, W c) * (2 * s)! ≤ 18 ^ s * s ! := by
    have h4 := sum_productWeight_disjoint_boxes_le (κ := Fin s) hp0 hp z
    rw [Fintype.card_fin] at h4
    refine (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun c hc => ?_)
      fun c _ _ => hW c) (Nat.cast_nonneg _)).trans h4
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩
  -- the factorials
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero, ← sum_productWeight (ι := Fin m) hp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun P _ _ => productWeight_nonneg hp0 P
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have h4 : (2 * s : ℝ) ^ (2 * s) ≤ Real.exp 1 ^ (2 * s) * (2 * s)! := by
    have h5 := Real.pow_div_factorial_le_exp (2 * s : ℝ) (by positivity) (2 * s)
    rw [div_le_iff₀ (by positivity)] at h5
    refine h5.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, mul_one]
    push_cast
    rfl
  set Pr := ∑ P ∈ E, productWeight p P
  set G := ∑ c ∈ good, W c
  set x := Real.exp (-(m / (60 * r))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have h5 : Pr * (2 * s)! ≤ (1080 * r ^ 2 * x) ^ s := by
    have h6 : 0 < (s ! : ℝ) * ((1 / r) ^ 2 / 60) ^ s := by positivity
    refine le_of_mul_le_mul_right ?_ h6
    calc Pr * (2 * s)! * (s ! * ((1 / r) ^ 2 / 60) ^ s)
        = Pr * (s ! * ((1 / r) ^ 2 / 60) ^ s) * (2 * s)! := by ring
      _ ≤ G * x ^ s * (2 * s)! := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = G * (2 * s)! * x ^ s := by ring
      _ ≤ 18 ^ s * s ! * x ^ s := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (1080 * r ^ 2 * x) ^ s * (s ! * ((1 / r) ^ 2 / 60) ^ s) := by
          rw [mul_left_comm, ← mul_pow]
          rw [show 1080 * r ^ 2 * x * ((1 / r) ^ 2 / 60) = 18 * x by field_simp; norm_num, mul_pow]
          ring
  have h6 : 0 < (2 * s : ℝ) ^ (2 * s) := by positivity
  refine le_of_mul_le_mul_right ?_ h6
  calc Pr * (2 * s : ℝ) ^ (2 * s) ≤ Pr * (Real.exp 1 ^ (2 * s) * (2 * s)!) :=
        mul_le_mul_of_nonneg_left h4 hE0
    _ = Pr * (2 * s)! * Real.exp 1 ^ (2 * s) := by ring
    _ ≤ (1080 * r ^ 2 * x) ^ s * Real.exp 1 ^ (2 * s) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        field_simp

end Rectangles

end TopComb.Piercing
