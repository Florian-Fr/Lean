module

public import TopComb.PeckPosets.DistinctParts
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

/-!
# The Erdős–Moser conjecture on subset sums

How many subsets of a set of `n` real numbers can have the same sum? The answer was conjectured by
P. Erdős and L. Moser and proved by R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the
Sperner property* (1980).

* `TopComb.PeckPosets.subsetSumCount_le_of_pos`: for positive numbers the maximum is attained by
  `{1, …, n}` and the sum `⌊n (n + 1) / 4⌋`.
* `TopComb.PeckPosets.subsetSumCount_le`: for `n + 1` arbitrary numbers the maximum is attained by
  the integers from `-⌊n / 2⌋` to `⌊(n + 1) / 2⌋` and half of their sum, rounded down.
* `TopComb.PeckPosets.subsetSumCount_le_symmetric`: in particular, for `2 l + 1` numbers it is
  attained by `{-l, …, l}` and the sum `0`.

The numbers may lie in any linearly ordered abelian group.

The subsets of a set of positive numbers with a given sum form an antichain in the poset `M(n)`. If
there are `p` positive and `q` negative numbers, then the subsets with a given sum give an antichain
in `M(p) × M(q)`. Both posets have representations of `sl₂`, so that an antichain has at most as
many elements as the middle rank. It remains to compare the middle ranks of `M(p) × M(q)` for
different `p` and `q`.
-/

@[expose] public section

open Finset Polynomial

namespace TopComb.PeckPosets

/-- The number of subsets of `S` with the sum `α`. -/
def subsetSumCount {R : Type*} [AddCommMonoid R] [DecidableEq R] (S : Finset R) (α : R) : ℕ :=
  (S.powerset.filter fun T => ∑ x ∈ T, x = α).card

/-! ### The middle ranks of `M(p) × M(q)` -/

/-- The number of elements of rank `k` of `M(p) × M(q)`. -/
def prodRankNumber (p q k : ℕ) : ℕ :=
  rankNumber (fun x : DistinctParts p × DistinctParts q => x.1.rank + x.2.rank) k

/-- The number of elements of the middle rank of `M(p) × M(q)`. -/
def middleRankNumber (p q : ℕ) : ℕ :=
  prodRankNumber p q (((p + 1).choose 2 + (q + 1).choose 2) / 2)

theorem hasLefschetzProperty_prod (p q : ℕ) :
    ∃ X, HasLefschetzProperty (K := ℚ)
      (fun x : DistinctParts p × DistinctParts q => x.1.rank + x.2.rank)
      ((p + 1).choose 2 + (q + 1).choose 2) X :=
  ⟨_, ((DistinctParts.isSlTwoPair ℚ p).prod
    (DistinctParts.isSlTwoPair ℚ q)).hasLefschetzProperty⟩

/-- The generating polynomial of the ranks of `M(n)`. -/
theorem sum_X_pow_rank (n : ℕ) :
    ∑ S : DistinctParts n, (X : ℕ[X]) ^ S.rank = ∏ i ∈ range n, (1 + X ^ (i + 1)) := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => 1 + (X : ℕ[X]) ^ (i + 1)), prod_one_add,
    powerset_univ, ← (DistinctParts.equivFinset n).sum_comp]
  refine sum_congr rfl fun S _ => ?_
  rw [DistinctParts.rank, ← prod_pow_eq_pow_sum]
  rfl

theorem prodRankNumber_eq_coeff (p q k : ℕ) :
    prodRankNumber p q k =
      ((∏ i ∈ range p, (1 + (X : ℕ[X]) ^ (i + 1))) * ∏ i ∈ range q, (1 + X ^ (i + 1))).coeff k := by
  rw [← sum_X_pow_rank, ← sum_X_pow_rank, sum_mul_sum, ← sum_product', finsetSum_coeff]
  simp only [← pow_add, coeff_X_pow, prodRankNumber, rankNumber, card_filter, univ_product_univ]
  exact sum_congr rfl fun x _ => by simp only [eq_comm]

theorem prodRankNumber_comm (p q k : ℕ) : prodRankNumber p q k = prodRankNumber q p k := by
  rw [prodRankNumber_eq_coeff, prodRankNumber_eq_coeff, mul_comm]

theorem prodRankNumber_succ (p q k : ℕ) :
    prodRankNumber (p + 1) q k =
      prodRankNumber p q k + if p + 1 ≤ k then prodRankNumber p q (k - (p + 1)) else 0 := by
  simp only [prodRankNumber_eq_coeff]
  rw [prod_range_succ, mul_right_comm, mul_add, mul_one, coeff_add, coeff_mul_X_pow']

theorem middleRankNumber_comm (p q : ℕ) : middleRankNumber p q = middleRankNumber q p := by
  rw [middleRankNumber, middleRankNumber, prodRankNumber_comm, add_comm]

/-- For a symmetric unimodal sequence `c` with center `D / 2`, the number
`c m + c (m - a)` with `m = ⌊(D + a) / 2⌋` decreases with `a`. -/
theorem add_shift_le {c : ℕ → ℕ} {D : ℕ} (h1 : MonotoneOn c (Set.Iic ((D + 1) / 2)))
    (h2 : AntitoneOn c (Set.Ici (D / 2))) {a b : ℕ} (hab : b ≤ a) :
    (c ((D + a) / 2) + if a ≤ (D + a) / 2 then c ((D + a) / 2 - a) else 0) ≤
      c ((D + b) / 2) + if b ≤ (D + b) / 2 then c ((D + b) / 2 - b) else 0 := by
  refine add_le_add (h2 (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (by omega)) ?_
  split_ifs with h3 h4
  · exact h1 (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (by omega)
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

theorem monotoneOn_prodRankNumber (p q : ℕ) :
    MonotoneOn (prodRankNumber p q)
      (Set.Iic (((p + 1).choose 2 + (q + 1).choose 2 + 1) / 2)) := by
  obtain ⟨X, hX⟩ := hasLefschetzProperty_prod p q
  exact hX.monotoneOn_rankNumber

theorem antitoneOn_prodRankNumber (p q : ℕ) :
    AntitoneOn (prodRankNumber p q) (Set.Ici (((p + 1).choose 2 + (q + 1).choose 2) / 2)) := by
  obtain ⟨X, hX⟩ := hasLefschetzProperty_prod p q
  exact hX.antitoneOn_rankNumber

theorem middleRankNumber_succ (p q : ℕ) :
    middleRankNumber (p + 1) q =
      prodRankNumber p q (((p + 1).choose 2 + (q + 1).choose 2 + (p + 1)) / 2) +
        if p + 1 ≤ ((p + 1).choose 2 + (q + 1).choose 2 + (p + 1)) / 2 then
          prodRankNumber p q (((p + 1).choose 2 + (q + 1).choose 2 + (p + 1)) / 2 - (p + 1))
        else 0 := by
  have h : (p + 1 + 1).choose 2 + (q + 1).choose 2 =
      (p + 1).choose 2 + (q + 1).choose 2 + (p + 1) := by
    have h1 := Nat.choose_succ_succ' (p + 1) 1
    rw [Nat.choose_one_right, one_add_one_eq_two] at h1
    omega
  rw [middleRankNumber, prodRankNumber_succ, h]

/-- Without the number zero there are at most as many subsets as with it. -/
theorem middleRankNumber_succ_le_two_mul (p q : ℕ) :
    middleRankNumber (p + 1) q ≤ 2 * middleRankNumber p q := by
  have h := add_shift_le (monotoneOn_prodRankNumber p q) (antitoneOn_prodRankNumber p q)
    (Nat.zero_le (p + 1))
  rw [← middleRankNumber_succ] at h
  simpa [middleRankNumber, two_mul] using h

/-- The middle rank does not decrease if `p` and `q` are balanced. -/
theorem middleRankNumber_succ_le {p q : ℕ} (hqp : q ≤ p) :
    middleRankNumber (p + 1) q ≤ middleRankNumber p (q + 1) := by
  have h := add_shift_le (monotoneOn_prodRankNumber p q) (antitoneOn_prodRankNumber p q)
    (Nat.succ_le_succ hqp)
  rw [middleRankNumber_comm p (q + 1), middleRankNumber_succ, middleRankNumber_succ]
  simpa only [prodRankNumber_comm q p, add_comm ((q + 1).choose 2)] using h

theorem middleRankNumber_le_balanced (p q : ℕ) :
    middleRankNumber p q ≤ middleRankNumber ((p + q + 1) / 2) ((p + q) / 2) := by
  have key : ∀ m p q : ℕ, q ≤ p → p - q ≤ m →
      middleRankNumber p q ≤ middleRankNumber ((p + q + 1) / 2) ((p + q) / 2) := by
    intro m
    induction m with
    | zero =>
      intro p q h1 h2
      obtain rfl : p = q := by omega
      rw [show (p + p + 1) / 2 = p by omega, show (p + p) / 2 = p by omega]
    | succ m ih =>
      intro p q h1 h2
      rcases Nat.lt_or_ge (q + 1) p with h3 | h3
      · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        refine (middleRankNumber_succ_le (by omega)).trans ?_
        have h4 := ih p (q + 1) (by omega) (by omega)
        rwa [show p + (q + 1) = p + 1 + q by omega] at h4
      · rw [show (p + q + 1) / 2 = p by omega, show (p + q) / 2 = q by omega]
  rcases le_total q p with h | h
  · exact key _ p q h le_rfl
  · rw [middleRankNumber_comm, add_comm p q]
    exact key _ q p h le_rfl

/-! ### Subset sums and antichains -/

/-- The subsets of the range of an injective family with a given sum. -/
theorem subsetSumCount_image {R ι : Type*} [AddCommMonoid R] [DecidableEq R]
    [Fintype ι] {e : ι → R}
    (he : Function.Injective e) (α : R) :
    subsetSumCount (univ.image e) α = (univ.filter fun I : Finset ι => ∑ i ∈ I, e i = α).card := by
  symm
  refine card_bij (fun I _ => I.image e) (fun I hI => ?_) (fun I _ J _ h => ?_) fun T hT => ?_
  · rw [mem_filter, mem_powerset]
    refine ⟨image_subset_image (subset_univ _), ?_⟩
    rw [sum_image he.injOn]
    exact (mem_filter.1 hI).2
  · exact image_injective he h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨I, -, rfl⟩ := subset_image_iff.1 (mem_powerset.1 h1)
    refine ⟨I, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    rwa [sum_image he.injOn] at h2

section Weights

variable {R : Type*} [AddCommGroup R]

namespace DistinctParts

variable {n : ℕ}

/-- The sum of the numbers `a i` over the parts `i`. -/
def weight (a : Fin n → R) (S : DistinctParts n) : R := ∑ i ∈ S.parts, a i

variable [LinearOrder R] [IsOrderedAddMonoid R]

/-- For an increasing sequence of positive numbers the subset sums are strictly increasing on
`M(n)`. -/
theorem weight_strictMono {a : Fin n → R} (ha : StrictMono a) (hpos : ∀ i, 0 < a i) :
    StrictMono (weight a) :=
  strictMono_of_isRaise fun S T h => by
    unfold weight
    rcases h.sum_eq a with ⟨i, -, h⟩ | ⟨i, j, hij, h⟩ <;> rw [h]
    · exact lt_add_of_pos_right _ (hpos i)
    · exact lt_add_of_pos_right _ (sub_pos.2 (ha (Fin.lt_def.2 (by omega))))

end DistinctParts

variable [LinearOrder R] [IsOrderedAddMonoid R]

open DistinctParts

/-- For two increasing sequences of positive numbers a sum of weights is attained at most as often
as the middle rank of `M(p) × M(q)` indicates. -/
theorem card_filter_weight_add_le {p q : ℕ} {a : Fin p → R} {b : Fin q → R} (ha : StrictMono a)
    (hapos : ∀ i, 0 < a i) (hb : StrictMono b) (hbpos : ∀ i, 0 < b i) (β : R) :
    (univ.filter fun x : DistinctParts p × DistinctParts q =>
      weight a x.1 + weight b x.2 = β).card ≤ middleRankNumber p q := by
  obtain ⟨X, hX⟩ := hasLefschetzProperty_prod p q
  refine hX.card_le_of_isAntichain fun x hx y hy hne hle => ?_
  have h1 : weight a x.1 + weight b x.2 = β := by simpa using hx
  have h2 : weight a y.1 + weight b y.2 = β := by simpa using hy
  have h3 : StrictMono fun x : DistinctParts p × DistinctParts q =>
      weight a x.1 + weight b x.2 := by
    intro x y hxy
    rcases Prod.lt_iff.1 hxy with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact add_lt_add_of_lt_of_le (weight_strictMono ha hapos h4)
        ((weight_strictMono hb hbpos).monotone h5)
    · exact add_lt_add_of_le_of_lt ((weight_strictMono ha hapos).monotone h4)
        (weight_strictMono hb hbpos h5)
  exact (h3 (lt_of_le_of_ne hle hne)).ne (h1.trans h2.symm)

/-- The numbers `a i` and `- b j`. -/
def signedFamily {p q : ℕ} (a : Fin p → R) (b : Fin q → R) : Fin p ⊕ Fin q → R :=
  Sum.elim a fun j => - b j

/-- The subsets of `{a₁, …, a_p, -b₁, …, -b_q}` with the sum `α` correspond to the pairs in
`M(p) × M(q)` with the weight `α + ∑ b`: the negative elements are replaced by their complement. -/
theorem subsetSumCount_signedFamily {p q : ℕ} {a : Fin p → R} {b : Fin q → R}
    (he : Function.Injective (signedFamily a b)) (α : R) :
    subsetSumCount (univ.image (signedFamily a b)) α =
      (univ.filter fun x : DistinctParts p × DistinctParts q =>
        weight a x.1 + weight b x.2 = α + ∑ j, b j).card := by
  rw [subsetSumCount_image he]
  refine card_bij (fun I _ => (ofParts I.toLeft, ofParts I.toRightᶜ)) (fun I hI => ?_)
    (fun I _ J _ h => ?_) fun x hx => ?_
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h1 := (mem_filter.1 hI).2
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight] at h1
    simp only [signedFamily, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib] at h1
    change ∑ i ∈ I.toLeft, a i + ∑ j ∈ I.toRightᶜ, b j = _
    rw [← h1, ← sum_add_sum_compl I.toRight b]
    abel
  · have h1 : I.toLeft = J.toLeft := congrArg (fun x => x.1.parts) h
    have h2 : I.toRight = J.toRight := compl_injective (congrArg (fun x => x.2.parts) h)
    rw [← toLeft_disjSum_toRight (u := I), h1, h2, toLeft_disjSum_toRight]
  · obtain ⟨⟨I⟩, ⟨J⟩⟩ := x
    refine ⟨I.disjSum Jᶜ, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
    have h1 : ∑ i ∈ I, a i + ∑ j ∈ J, b j = α + ∑ j, b j := (mem_filter.1 hx).2
    rw [sum_disjSum]
    simp only [signedFamily, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib]
    rw [← sum_add_sum_compl J b, ← add_assoc] at h1
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact add_right_cancel (h1.trans (add_right_comm _ _ _))

omit [LinearOrder R] [IsOrderedAddMonoid R] in
/-- A set with zero has twice as many subsets with a given sum. -/
theorem subsetSumCount_insert_zero [DecidableEq R] {S : Finset R} (h0 : (0 : R) ∉ S) (α : R) :
    subsetSumCount (insert 0 S) α = 2 * subsetSumCount S α := by
  unfold subsetSumCount
  rw [powerset_insert, filter_union, card_union_of_disjoint, two_mul]
  · congr 1
    symm
    refine card_bij (fun T _ => insert 0 T) (fun T hT => ?_) (fun T hT T' hT' h => ?_)
      fun U hU => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hT
      refine mem_filter.2 ⟨mem_image_of_mem _ h1, ?_⟩
      rw [sum_insert fun h => h0 (mem_powerset.1 h1 h), zero_add, h2]
    · have h1 : (0 : R) ∉ T := fun h => h0 (mem_powerset.1 (mem_filter.1 hT).1 h)
      have h2 : (0 : R) ∉ T' := fun h => h0 (mem_powerset.1 (mem_filter.1 hT').1 h)
      rw [← erase_insert h1, h, erase_insert h2]
    · obtain ⟨h1, h2⟩ := mem_filter.1 hU
      obtain ⟨T, hT, rfl⟩ := mem_image.1 h1
      refine ⟨T, mem_filter.2 ⟨hT, ?_⟩, rfl⟩
      rwa [sum_insert fun h => h0 (mem_powerset.1 hT h), zero_add] at h2
  · rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨U, -, rfl⟩ := mem_image.1 (mem_filter.1 hT').1
    exact h0 (mem_powerset.1 (mem_filter.1 hT).1 (mem_insert_self _ _))

theorem signedFamily_injective {p q : ℕ} {a : Fin p → R} {b : Fin q → R} (ha : StrictMono a)
    (hapos : ∀ i, 0 < a i) (hb : StrictMono b) (hbpos : ∀ i, 0 < b i) :
    Function.Injective (signedFamily a b) := by
  have h : ∀ i j, a i ≠ - b j := fun i j h =>
    absurd (hapos i) (not_lt.2 (h ▸ (neg_neg_of_pos (hbpos j)).le))
  rintro (i | i) (j | j) hij
  · exact congrArg _ (ha.injective hij)
  · exact absurd hij (h i j)
  · exact absurd hij.symm (h j i)
  · exact congrArg _ (hb.injective (neg_injective hij))

/-- The nonzero elements of a finite set are the values of a signed family. -/
theorem exists_signedFamily (S : Finset R) (h0 : (0 : R) ∉ S) :
    ∃ (p q : ℕ) (a : Fin p → R) (b : Fin q → R), StrictMono a ∧ (∀ i, 0 < a i) ∧ StrictMono b ∧
      (∀ i, 0 < b i) ∧ S = univ.image (signedFamily a b) := by
  let P := S.filter fun x => 0 < x
  let Q := (S.filter fun x => x < 0).image Neg.neg
  have hP : ∀ x, (∃ i, P.orderEmbOfFin rfl i = x) ↔ x ∈ P := fun x => by
    rw [← Set.mem_range, range_orderEmbOfFin, Finset.mem_coe]
  have hQ : ∀ x, (∃ i, Q.orderEmbOfFin rfl i = x) ↔ x ∈ Q := fun x => by
    rw [← Set.mem_range, range_orderEmbOfFin, Finset.mem_coe]
  refine ⟨_, _, P.orderEmbOfFin rfl, Q.orderEmbOfFin rfl, OrderEmbedding.strictMono _,
    fun i => (mem_filter.1 (P.orderEmbOfFin_mem rfl i)).2, OrderEmbedding.strictMono _,
    fun i => ?_, ?_⟩
  · obtain ⟨x, hx, h⟩ := mem_image.1 (Q.orderEmbOfFin_mem rfl i)
    rw [← h]
    exact neg_pos.2 (mem_filter.1 hx).2
  · ext x
    simp only [mem_image, mem_univ, true_and, Sum.exists, signedFamily, Sum.elim_inl,
      Sum.elim_inr, hP, neg_eq_iff_eq_neg, hQ]
    simp only [P, Q, mem_filter, mem_image, neg_inj, exists_eq_right]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact Or.inr ⟨hx, h⟩
      · exact absurd hx h0
      · exact Or.inl ⟨hx, h⟩
    · rintro (h | h) <;> exact h.1

end Weights

/-! ### The theorems -/

section Main

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

open DistinctParts

/-- **The Erdős–Moser conjecture for positive numbers** (R. P. Stanley, 1980). A set of `n` positive
numbers has at most as many subsets with the sum `α` as the set `{1, …, n}` has subsets with the
sum `⌊n (n + 1) / 4⌋`. -/
theorem subsetSumCount_le_of_pos {S : Finset R} (hS : ∀ x ∈ S, 0 < x) (α : R) :
    subsetSumCount S α ≤ subsetSumCount (Icc 1 S.card) (S.card * (S.card + 1) / 4) := by
  set n := S.card with hn
  have h1 : S = univ.image (S.orderEmbOfFin rfl) := by
    rw [← Finset.coe_inj, coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
  have h2 : (Icc 1 n : Finset ℕ) = univ.image fun i : Fin n => i.val + 1 := by
    ext x
    simp only [mem_Icc, mem_image, mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨⟨x - 1, by omega⟩, by simp only; omega⟩
    · rintro ⟨i, rfl⟩
      omega
  have h3 : ∀ (A : Finset (Fin n) → Prop) [DecidablePred A], (univ.filter A).card =
      (univ.filter fun T : DistinctParts n => A T.parts).card := by
    intro A _
    refine card_bij (fun I _ => ofParts I) (fun I hI => ?_) (fun I _ J _ h => congrArg parts h) ?_
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hI).2⟩
    · intro T hT
      exact ⟨T.parts, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hT).2⟩, rfl⟩
  have h4 := (isSlTwoPair ℚ n).hasLefschetzProperty.card_le_of_isAntichain
    (F := univ.filter fun T => weight (S.orderEmbOfFin rfl) T = α) (by
      intro x hx y hy hne hle
      have h5 : weight (S.orderEmbOfFin rfl) x = α := by simpa using hx
      have h6 : weight (S.orderEmbOfFin rfl) y = α := by simpa using hy
      have h7 := weight_strictMono (OrderEmbedding.strictMono (S.orderEmbOfFin rfl))
        (fun i => hS _ (S.orderEmbOfFin_mem rfl i)) (lt_of_le_of_ne hle hne)
      exact h7.ne (h5.trans h6.symm))
  have h5 : (n + 1).choose 2 / 2 = n * (n + 1) / 4 := by
    rw [Nat.choose_two_right, Nat.div_div_eq_div_mul, Nat.add_sub_cancel, mul_comm (n + 1)]
  have h6 : subsetSumCount S α =
      (univ.filter fun T => weight (S.orderEmbOfFin rfl) T = α).card := by
    conv_lhs => rw [h1]
    rw [subsetSumCount_image (S.orderEmbOfFin rfl).injective, h3]
    rfl
  rw [h6, h2, subsetSumCount_image (fun i j h => Fin.ext (by simpa using h)), h3, ← h5]
  exact h4

/-- The number of the subsets of `{-⌊n / 2⌋, …, ⌊(n + 1) / 2⌋}` whose sum is half of the sum of all
elements, rounded down. -/
theorem subsetSumCount_Icc (n : ℕ) :
    subsetSumCount (Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ))
      ((∑ x ∈ Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ), x) / 2) =
      2 * middleRankNumber ((n + 1) / 2) (n / 2) := by
  set p := (n + 1) / 2
  set q := n / 2
  let a : Fin p → ℤ := fun i => i.val + 1
  let b : Fin q → ℤ := fun i => i.val + 1
  have ha : StrictMono a := fun i j h => by simpa [a] using h
  have hb : StrictMono b := fun i j h => by simpa [b] using h
  have hinj := signedFamily_injective ha (fun i => by simp only [a]; omega) hb
    (fun i => by simp only [b]; omega)
  have h0 : (0 : ℤ) ∉ univ.image (signedFamily a b) := by
    simp only [mem_image, mem_univ, true_and, Sum.exists, signedFamily, Sum.elim_inl,
      Sum.elim_inr, a, b, not_or, not_exists]
    constructor <;> intro i <;> omega
  have h1 : (Icc (-(q : ℤ)) p : Finset ℤ) = insert 0 (univ.image (signedFamily a b)) := by
    ext x
    simp only [mem_Icc, mem_insert, mem_image, mem_univ, true_and, Sum.exists, signedFamily,
      Sum.elim_inl, Sum.elim_inr, a, b]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inr (Or.inr ⟨⟨(-x - 1).toNat, by omega⟩, by simp only; omega⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨⟨(x - 1).toNat, by omega⟩, by simp only; omega⟩)
    · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩) <;> omega
  have hsum : ∀ m : ℕ, ∑ i : Fin m, ((i.val : ℤ) + 1) = ((m + 1).choose 2 : ℕ) := by
    intro m
    rw [← rank_top (n := m)]
    change _ = ((∑ i : Fin m, (i.val + 1) : ℕ) : ℤ)
    push_cast
    rfl
  have h2 : ∑ x ∈ Icc (-(q : ℤ)) p, x = ((p + 1).choose 2 : ℕ) - ((q + 1).choose 2 : ℕ) := by
    rw [h1, sum_insert h0, zero_add, sum_image hinj.injOn, Fintype.sum_sum_type]
    simp only [signedFamily, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, a, b, hsum]
    ring
  rw [h2, h1, subsetSumCount_insert_zero h0, subsetSumCount_signedFamily hinj, middleRankNumber,
    prodRankNumber, rankNumber]
  congr 2
  ext x
  have h3 : ∀ {m : ℕ} (T : DistinctParts m),
      weight (fun i : Fin m => (i.val : ℤ) + 1) T = T.rank := by
    intro m T
    simp [weight, rank]
  simp only [mem_filter, mem_univ, true_and, a, b, h3, hsum]
  omega

/-- **The Erdős–Moser conjecture** (R. P. Stanley, 1980). A set of `n + 1` numbers has at most as
many subsets with the sum `α` as the set of integers from `-⌊n / 2⌋` to `⌊(n + 1) / 2⌋` has subsets
whose sum is half of the sum of all its elements, rounded down. -/
theorem subsetSumCount_le {S : Finset R} {n : ℕ} (hS : S.card = n + 1) (α : R) :
    subsetSumCount S α ≤ subsetSumCount (Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ))
      ((∑ x ∈ Icc (-((n / 2 : ℕ) : ℤ)) ((n + 1) / 2 : ℕ), x) / 2) := by
  rw [subsetSumCount_Icc]
  obtain ⟨p, q, a, b, ha, hapos, hb, hbpos, hab⟩ := exists_signedFamily (S.erase 0)
    (notMem_erase _ _)
  have hinj := signedFamily_injective ha hapos hb hbpos
  have hcard : (S.erase 0).card = p + q := by
    rw [hab, card_image_of_injective _ hinj]
    simp
  have hle : subsetSumCount (S.erase 0) α ≤ middleRankNumber p q := by
    rw [hab, subsetSumCount_signedFamily hinj]
    exact card_filter_weight_add_le ha hapos hb hbpos _
  by_cases h0 : (0 : R) ∈ S
  · rw [card_erase_of_mem h0, hS, Nat.add_sub_cancel] at hcard
    rw [← insert_erase h0, subsetSumCount_insert_zero (notMem_erase _ _), hcard]
    exact Nat.mul_le_mul_left 2 (hle.trans (middleRankNumber_le_balanced p q))
  · rw [erase_eq_of_notMem h0] at hle hcard
    refine hle.trans ?_
    rw [hS] at hcard
    have key : ∀ p q : ℕ, n + 1 = p + 1 + q →
        middleRankNumber (p + 1) q ≤ 2 * middleRankNumber ((n + 1) / 2) (n / 2) := by
      intro p q h
      obtain rfl : n = p + q := by omega
      exact (middleRankNumber_succ_le_two_mul p q).trans
        (Nat.mul_le_mul_left 2 (middleRankNumber_le_balanced p q))
    rcases p with _ | p
    · rcases q with _ | q
      · omega
      · rw [middleRankNumber_comm]
        exact key q 0 (by omega)
    · exact key p q hcard

/-- **The Erdős–Moser conjecture for an odd number of reals** (R. P. Stanley, 1980). A set of
`2 l + 1` numbers has at most as many subsets with the sum `α` as `{-l, …, l}` has subsets with the
sum `0`. -/
theorem subsetSumCount_le_symmetric {S : Finset R} {l : ℕ} (hS : S.card = 2 * l + 1) (α : R) :
    subsetSumCount S α ≤ subsetSumCount (Icc (-(l : ℤ)) l) 0 := by
  have h := subsetSumCount_le hS α
  rw [show 2 * l / 2 = l by omega, show (2 * l + 1) / 2 = l by omega] at h
  have h1 : ∑ x ∈ Icc (-(l : ℤ)) l, x = 0 := by
    refine sum_involution (fun x _ => -x) (by simp) (fun x _ hx h => hx (by omega)) ?_ (by simp)
    intro x hx
    rw [mem_Icc] at hx ⊢
    omega
  rwa [h1, Int.zero_ediv] at h

end Main

end TopComb.PeckPosets
