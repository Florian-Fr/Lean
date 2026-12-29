module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Central
public import TopComb.Combinatorics.MonotonePathColorings

/-!
# The number of high-dimensional partitions

A `d`-dimensional partition is an array of numbers with `d` indices that is decreasing in every
line. Let `P_d(n)` be the number of `d`-dimensional partitions of size `n × ⋯ × n` with entries in
`{0, 1, …, n}`.

* `TopComb.partitionCount d n`: the number `P_d(n)`;
* `TopComb.card_lowerSet_eq_partitionCount`: `P_d(n)` is the number of the down-sets of
  `[n]^{d + 1}`;
* `TopComb.partitionCount_one`: `P_1(n) = C(2 n, n)`;
* `TopComb.partitionCount_le`: `P_d(n) ≤ C(2 n, n)^{n^{d - 1}}`;
* `TopComb.exists_le_card_layer`: the number of the points of `[n]^d` with a suitable sum of the
  coordinates is at least `(2 / 3) n^{d - 1} / √d`;
* `TopComb.two_rpow_le_partitionCount`: `P_d(n) ≥ 2^{(2 / 3) n^d / √(d + 1)}`.

## Implementation notes

For the estimate of the layers let `M` be the largest number of points with the same sum of the
coordinates. The sum of `(2 |x| - d (n - 1))²` over all points `x` is `n^d d (n² - 1) / 3`. For a
number `ρ` with the parity of `d (n - 1) + 1` the sum of `ρ² - (2 |x| - d (n - 1))²` is at most `M`
times the sum of the numbers `ρ² - j²` for `|j| < ρ` with the parity of `ρ - 1`, and this is
`M (2 ρ³ + ρ) / 3`. The bound follows for the smallest `ρ ≥ n √d`.

## References

* G. Moshkovitz, A. Shapira, *Ramsey theory, integer partitions and a new proof of the
  Erdős–Szekeres theorem*, Adv. Math. 262 (2014), 1107–1129, arXiv:1206.4001.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### Partitions and down-sets -/

/-- **The number `P_d(n)`** of the `d`-dimensional partitions of size `n × ⋯ × n` with entries in
`{0, 1, …, n}`: the arrays with `d` indices whose entries decrease in every line. -/
noncomputable def partitionCount (d n : ℕ) : ℕ :=
  Nat.card {A : (Fin d → Fin n) → Fin (n + 1) // Antitone A}

/-- An array is a partition if and only if its entries decrease in every line. -/
theorem antitone_iff_forall_line {d n : ℕ} {A : (Fin d → Fin n) → Fin (n + 1)} :
    Antitone A ↔ ∀ (i : Fin d → Fin n) (t : Fin d) (a : Fin n), i t ≤ a →
      A (Function.update i t a) ≤ A i := by
  classical
  constructor
  · intro h i t a ha
    refine h (Pi.le_def.2 fun s => ?_)
    by_cases hs : s = t
    · subst hs
      simpa using ha
    · simp [hs]
  · intro h i i' hii
    -- change the coordinates one after the other
    have key : ∀ s : Finset (Fin d), A (s.piecewise i' i) ≤ A i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert t s ht ih =>
        rw [piecewise_insert]
        exact (h _ t (i' t) (by simpa [ht] using hii t)).trans ih
    simpa using key univ

private theorem mem_iff_lt_card {n : ℕ} {T : Finset (Fin n)}
    (hT : ∀ a b, a ≤ b → b ∈ T → a ∈ T) (a : Fin n) : a ∈ T ↔ (a : ℕ) < #T := by
  constructor
  · intro ha
    have h1 : Iic a ⊆ T := fun b hb => hT b a (mem_Iic.1 hb) ha
    have := card_le_card h1
    rw [Fin.card_Iic] at this
    omega
  · intro ha
    by_contra hcon
    have h1 : T ⊆ Iio a := fun b hb => mem_Iio.2 (lt_of_not_ge fun h => hcon (hT a b h hb))
    have := card_le_card h1
    rw [Fin.card_Iio] at this
    omega

/-- **Observation 2.1 of G. Moshkovitz and A. Shapira**, arXiv:1206.4001: the number of the
down-sets of `[n]^{d + 1}` is `P_d(n)`. The down-set of a partition consists of the points below its
graph. -/
theorem card_lowerSet_eq_partitionCount (d n : ℕ) :
    Nat.card (LowerSet (Fin (d + 1) → Fin n)) = partitionCount d n := by
  classical
  have hcons : ∀ {s s' : Fin n} {i i' : Fin d → Fin n}, s ≤ s' → i ≤ i' →
      (Fin.cons s i : Fin (d + 1) → Fin n) ≤ Fin.cons s' i' := by
    intro s s' i i' hs hi
    refine Pi.le_def.2 fun t => Fin.cases (by simpa using hs) (fun t => by simpa using hi t) t
  have hT : ∀ (S : LowerSet (Fin (d + 1) → Fin n)) (i : Fin d → Fin n) (a b : Fin n), a ≤ b →
      b ∈ ({s | Fin.cons s i ∈ S} : Finset (Fin n)) → a ∈ ({s | Fin.cons s i ∈ S} : Finset _) :=
    fun S i a b hab hb => mem_filter.2 ⟨mem_univ _,
      S.lower (hcons hab le_rfl) (mem_filter.1 hb).2⟩
  refine Nat.card_congr
    { toFun := fun S => ⟨fun i => ⟨#{s | Fin.cons s i ∈ S}, Nat.lt_succ_iff.2
        ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩, fun i i' hi => Fin.mk_le_mk.2
          (card_le_card fun s hs => mem_filter.2 ⟨mem_univ _,
            S.lower (hcons le_rfl hi) (mem_filter.1 hs).2⟩)⟩
      invFun := fun A => ⟨{x | (x 0 : ℕ) < A.1 (Fin.tail x)}, fun x y hxy hx =>
        ((Fin.le_def.1 (hxy 0)).trans_lt hx).trans_le
          (Fin.le_def.1 (A.2 fun t => hxy t.succ))⟩
      left_inv := fun S => ?_
      right_inv := fun A => ?_ }
  · ext x
    change (x 0 : ℕ) < #{s | Fin.cons s (Fin.tail x) ∈ S} ↔ x ∈ S
    rw [← mem_iff_lt_card (hT S _)]
    simp
  · ext i
    have h1 : #{s : Fin n | (s : ℕ) < A.1 i} = (A.1 i : ℕ) := by
      rw [Fin.card_filter_val_lt, min_eq_right (Nat.lt_succ_iff.1 (A.1 i).2)]
    dsimp only
    refine Eq.trans (congrArg card (Finset.ext fun s => ?_)) h1
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ => ?_
    change (s : ℕ) < A.1 (Fin.tail (Fin.cons s i : Fin (d + 1) → Fin n)) ↔ _
    rw [Fin.tail_cons]

/-- A finite partially ordered set with an antichain of `m` elements has at least `2^m`
down-sets. -/
theorem two_pow_card_le_card_lowerSet {P : Type*} [PartialOrder P] [Finite P] (A : Finset P)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) : 2 ^ #A ≤ Nat.card (LowerSet P) := by
  classical
  have := finite_lowerSet P
  have h1 : Function.Injective fun U : A.powerset => lowerClosure ((U : Finset P) : Set P) := by
    have h2 : ∀ U ∈ A.powerset, ∀ x ∈ A, x ∈ lowerClosure (U : Set P) → x ∈ U := by
      intro U hU x hx hxU
      obtain ⟨u, hu, hxu⟩ := mem_lowerClosure.1 hxU
      have hu' : u ∈ U := mem_coe.1 hu
      rwa [hA.eq (mem_coe.2 hx) (mem_coe.2 (mem_powerset.1 hU hu')) hxu]
    intro U U' h
    refine Subtype.ext (Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
    · refine h2 _ U'.2 x (mem_powerset.1 U.2 hx) ?_
      rw [← show lowerClosure ((U : Finset P) : Set P) = lowerClosure ((U' : Finset P) : Set P)
        from h]
      exact subset_lowerClosure (mem_coe.2 hx)
    · refine h2 _ U.2 x (mem_powerset.1 U'.2 hx) ?_
      rw [show lowerClosure ((U : Finset P) : Set P) = lowerClosure ((U' : Finset P) : Set P)
        from h]
      exact subset_lowerClosure (mem_coe.2 hx)
  have h2 := Nat.card_le_card_of_injective _ h1
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe, card_powerset] at h2

/-! ### Line partitions and the upper bound -/

/-- The number of the strictly increasing sequences of `n` elements of `{0, …, m - 1}`. -/
private theorem card_strictMono (n m : ℕ) :
    Nat.card {b : Fin n → Fin m // StrictMono b} = m.choose n := by
  classical
  have h1 : Nat.card (powersetCard n (univ : Finset (Fin m))) = m.choose n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h1]
  have h2 : ∀ b : {b : Fin n → Fin m // StrictMono b}, #(univ.image b.1) = n := fun b => by
    rw [card_image_of_injective _ b.2.injective, card_univ, Fintype.card_fin]
  refine Nat.card_congr
    { toFun := fun b => ⟨univ.image b.1, mem_powersetCard.2 ⟨subset_univ _, h2 b⟩⟩
      invFun := fun s => ⟨s.1.orderEmbOfFin (mem_powersetCard.1 s.2).2, OrderEmbedding.strictMono _⟩
      left_inv := fun b => Subtype.ext (orderEmbOfFin_unique (h2 b)
        (fun i => mem_image_of_mem _ (mem_univ i)) b.2).symm
      right_inv := fun s => Subtype.ext ?_ }
  rw [← coe_inj, coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]

/-- The number of the decreasing sequences of `n` numbers in `{0, …, n}`. -/
private theorem card_antitone (n : ℕ) :
    Nat.card {a : Fin n → Fin (n + 1) // Antitone a} = (2 * n).choose n := by
  rw [← card_strictMono]
  -- add `i` to the `i`-th smallest number of the sequence
  refine Nat.card_congr
    { toFun := fun a => ⟨fun i => ⟨a.1 i.rev + i, by have := (a.1 i.rev).2; omega⟩, fun i j h => by
        have h1 := Fin.le_def.1 (a.2 (Fin.rev_le_rev.2 h.le))
        have h2 := Fin.lt_def.1 h
        exact Fin.mk_lt_mk.2 (by omega)⟩
      invFun := fun b => ⟨fun i => ⟨b.1 i.rev - i.rev, ?_⟩, ?_⟩
      left_inv := fun a => ?_
      right_inv := fun b => ?_ }
  · -- the numbers above are different
    have h1 : ∀ j : ℕ, ∀ i : Fin n, (i : ℕ) + j < n → (b.1 i : ℕ) + j < 2 * n := by
      intro j
      induction j with
      | zero => exact fun i _ => (b.1 i).2
      | succ j ih =>
        intro i hi
        have h2 := ih ⟨i + 1, by omega⟩ (by simp only; omega)
        have h3 := Fin.lt_def.1 (b.2 (show i < ⟨i + 1, by omega⟩ from Fin.lt_def.2 (by simp)))
        omega
    have h2 := h1 (n - 1 - i.rev) i.rev (by have := i.rev.2; omega)
    have := i.rev.2
    omega
  · have h1 : Monotone fun i : Fin n => (b.1 i : ℕ) - i := by
      have h2 : ∀ j : ℕ, ∀ i i' : Fin n, (i' : ℕ) = i + j → (b.1 i : ℕ) + j ≤ b.1 i' := by
        intro j
        induction j with
        | zero => exact fun i i' h => by rw [show i' = i from Fin.ext h]; exact le_rfl
        | succ j ih =>
          intro i i' h
          have h3 := ih i ⟨i + j, by omega⟩ rfl
          have h4 := Fin.lt_def.1 (b.2 (show (⟨i + j, by omega⟩ : Fin n) < i' from
            Fin.lt_def.2 (by simp only; omega)))
          omega
      intro i i' h
      have h3 := h2 (i' - i) i i' (by have := Fin.le_def.1 h; omega)
      have := Fin.le_def.1 h
      simp only
      omega
    exact fun i i' h => Fin.mk_le_mk.2 (h1 (Fin.rev_le_rev.2 h))
  · refine Subtype.ext (funext fun i => Fin.ext ?_)
    simp
  · refine Subtype.ext (funext fun i => Fin.ext ?_)
    have h1 : ∀ j : ℕ, ∀ h : j < n, j ≤ (b.1 ⟨j, h⟩ : ℕ) := by
      intro j
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih =>
        intro h
        have h2 := ih (by omega)
        have h3 := Fin.lt_def.1 (b.2 (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, h⟩ from
          Fin.lt_def.2 (by simp)))
        omega
    have h2 : (i : ℕ) ≤ b.1 i := h1 i i.2
    simp only [Fin.rev_rev]
    omega

/-- **Equation (2) of arXiv:1206.4001**: `P_1(n) = C(2 n, n)`. -/
theorem partitionCount_one (n : ℕ) : partitionCount 1 n = (2 * n).choose n := by
  rw [← card_antitone, partitionCount]
  refine Nat.card_congr
    { toFun := fun A => ⟨fun s => A.1 fun _ => s, fun s s' h => A.2 fun _ => h⟩
      invFun := fun a => ⟨fun i => a.1 (i 0), fun i i' h => a.2 (h 0)⟩
      left_inv := fun A => Subtype.ext (funext fun i => congrArg A.1 (funext fun t => by
        rw [Subsingleton.elim t 0]))
      right_inv := fun a => rfl }

/-- **Equation (4) of arXiv:1206.4001**: `P_d(n) ≤ C(2 n, n)^{n^{d - 1}}` for `d ≥ 1`, since a
`d`-dimensional partition consists of `n^{d - 1}` line partitions. -/
theorem partitionCount_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    partitionCount d n ≤ ((2 * n).choose n) ^ n ^ (d - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  let F (A : {A : (Fin (e + 1) → Fin n) → Fin (n + 1) // Antitone A}) :
      (Fin e → Fin n) → {a : Fin n → Fin (n + 1) // Antitone a} := fun j =>
    ⟨fun s => A.1 (Fin.cons s j), fun s s' h => A.2 fun t =>
      Fin.cases (by simpa using h) (fun t => by simp) t⟩
  have hF : Function.Injective F := fun A A' h => Subtype.ext (funext fun i => by
    have := congrArg (fun a => a.1 (i 0)) (congrFun h (Fin.tail i))
    simpa [F] using this)
  refine (Nat.card_le_card_of_injective F hF).trans_eq ?_
  rw [Nat.card_fun, card_antitone]
  simp

/-- `P_d(n) + 1 ≤ 2^{2 n^d}` for `d, n ≥ 1`. -/
theorem partitionCount_add_one_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    partitionCount d n + 1 ≤ 2 ^ (2 * n ^ d) := by
  have h1 : (2 * n).choose n + 1 ≤ 4 ^ n := by
    have h2 := Nat.sum_range_choose (2 * n)
    rw [pow_mul, show 2 ^ 2 = 4 by norm_num] at h2
    rw [← h2, sum_range_succ', Nat.choose_zero_right]
    refine Nat.add_le_add_right ?_ 1
    have h3 := single_le_sum (f := fun i => (2 * n).choose (i + 1)) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega : n - 1 < 2 * n))
    simpa [Nat.sub_add_cancel hn] using h3
  have h2 : 1 ≤ n ^ (d - 1) := Nat.one_le_pow _ _ hn
  have h3 : ∀ x m : ℕ, 1 ≤ m → x ^ m + 1 ≤ (x + 1) ^ m := by
    intro x m hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    have h4 := Nat.pow_le_pow_left (Nat.le_succ x) m
    have h5 : 1 ≤ (x + 1) ^ m := Nat.one_le_pow _ _ (Nat.succ_pos x)
    rw [pow_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right x h4]
  calc partitionCount d n + 1 ≤ ((2 * n).choose n) ^ n ^ (d - 1) + 1 :=
        Nat.add_le_add_right (partitionCount_le hd n) 1
    _ ≤ ((2 * n).choose n + 1) ^ n ^ (d - 1) := h3 _ _ h2
    _ ≤ (4 ^ n) ^ n ^ (d - 1) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (2 * n ^ d) := by
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_succ',
          Nat.sub_add_cancel hd]

/-! ### The layers of a cube -/

section Layers

variable {n : ℕ}

/-- The deviation of twice the sum of the coordinates from its mean. -/
private def deviation {d : ℕ} (x : Fin d → Fin n) : ℤ := ∑ i, (2 * (x i : ℤ) - (n - 1))

private theorem deviation_eq {d : ℕ} (x : Fin d → Fin n) :
    deviation x = 2 * ((∑ i, (x i : ℕ) : ℕ) : ℤ) - d * (n - 1) := by
  rw [deviation, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem sum_letters (n : ℕ) : ∑ a : Fin n, (2 * (a : ℤ) - (n - 1)) = 0 := by
  have h1 : ∀ m : ℕ, ∑ a ∈ range m, (2 * (a : ℤ)) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun a => 2 * (a : ℤ)), h1]
  simp
  ring

private theorem sum_sq_letters (n : ℕ) :
    3 * ∑ a : Fin n, (2 * (a : ℤ) - (n - 1)) ^ 2 = (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  have h1 : ∀ m : ℕ, ∀ c : ℤ, 3 * ∑ a ∈ range m, (2 * (a : ℤ) - c) ^ 2 =
      2 * m * (m - 1) * (2 * m - 1) - 6 * c * m * (m - 1) + 3 * m * c ^ 2 := by
    intro m c
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun a => (2 * (a : ℤ) - (n - 1)) ^ 2), h1]
  ring

private theorem sum_deviation (d : ℕ) : ∑ x : Fin d → Fin n, deviation x = 0 := by
  induction d with
  | zero => simp [deviation]
  | succ d ih =>
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, deviation, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    simp only [sum_add_distrib, sum_const, ← smul_sum, sum_letters]
    simp only [deviation] at ih
    rw [ih]
    simp

/-- The sum of the squares of the deviations. -/
private theorem sum_sq_deviation (d : ℕ) :
    3 * ∑ x : Fin d → Fin n, deviation x ^ 2 = n ^ d * (d * (n ^ 2 - 1)) := by
  induction d with
  | zero => simp [deviation]
  | succ d ih =>
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ (a : Fin n) (y : Fin d → Fin n),
        deviation ((Fin.consEquiv fun _ => Fin n) (a, y)) = (2 * (a : ℤ) - (n - 1)) + deviation y :=
      fun a y => by
        simp only [deviation, Fin.sum_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
          Fin.cons_succ]
    have h2 : ∀ a : Fin n, ∑ y : Fin d → Fin n, ((2 * (a : ℤ) - (n - 1)) + deviation y) ^ 2 =
        n ^ d * (2 * (a : ℤ) - (n - 1)) ^ 2 + ∑ y : Fin d → Fin n, deviation y ^ 2 := by
      intro a
      simp only [add_sq, sum_add_distrib, ← mul_sum, sum_deviation]
      simp
    simp only [h1, h2, sum_add_distrib, ← mul_sum]
    rw [mul_add, mul_left_comm, sum_sq_letters, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination (n : ℤ) * ih

/-- The sum of the numbers `ρ² - j²` for the `ρ` numbers `j = - ρ + 1, - ρ + 3, …, ρ - 1`. -/
private theorem sum_sq_sub_sq (ρ : ℕ) :
    3 * ∑ l ∈ range ρ, ((ρ : ℤ) ^ 2 - (2 * l - (ρ - 1)) ^ 2) = 2 * (ρ : ℤ) ^ 3 + ρ := by
  have h1 : ∀ m : ℕ, ∀ c : ℤ, 3 * ∑ l ∈ range m, ((c + 1) ^ 2 - (2 * (l : ℤ) - c) ^ 2) =
      3 * m * (c + 1) ^ 2 -
        (2 * m * (m - 1) * (2 * m - 1) - 6 * c * m * (m - 1) + 3 * m * c ^ 2) := by
    intro m c
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have h2 := h1 ρ (ρ - 1)
  rw [sub_add_cancel] at h2
  rw [h2]
  ring

/-- **The estimate of the largest layer** in terms of a number `ρ` with the parity of
`d (n - 1) + 1`. -/
private theorem card_mul_le_of_layers {d ρ M : ℕ} (hn : 1 ≤ n)
    (hρ : (ρ + d * (n - 1)) % 2 = 1)
    (hM : ∀ k, #{x : Fin d → Fin n | ∑ i, (x i : ℕ) = k} ≤ M) :
    (n : ℤ) ^ d * (3 * ρ ^ 2 - d * (n ^ 2 - 1)) ≤ M * (2 * ρ ^ 3 + ρ) := by
  classical
  have hcast : ((n - 1 : ℕ) : ℤ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have h1 : ∑ x : Fin d → Fin n, ((ρ : ℤ) ^ 2 - deviation x ^ 2) ≤
      ∑ l ∈ range ρ, (M : ℤ) * ((ρ : ℤ) ^ 2 - (2 * l - (ρ - 1)) ^ 2) := by
    -- only the points with small deviation contribute
    calc _ ≤ ∑ x ∈ ({x | |deviation x| < ρ} : Finset (Fin d → Fin n)),
          ((ρ : ℤ) ^ 2 - deviation x ^ 2) := by
          rw [← sum_filter_add_sum_filter_not univ (fun x => |deviation x| < ρ)]
          refine add_le_of_nonpos_right (sum_nonpos fun x hx => sub_nonpos.2 ?_)
          rw [← sq_abs (deviation x)]
          exact pow_le_pow_left₀ (Int.natCast_nonneg ρ) (not_lt.1 (mem_filter.1 hx).2) 2
      _ = ∑ l ∈ range ρ, ∑ x ∈ ({x | |deviation x| < ρ} : Finset (Fin d → Fin n)) with
            deviation x = 2 * l - (ρ - 1), ((ρ : ℤ) ^ 2 - deviation x ^ 2) := by
          rw [sum_comm' (t' := {x | |deviation x| < ρ})
            (s' := fun x => {((deviation x + (ρ - 1)) / 2).toNat})]
          · simp
          intro l x
          have h2 := deviation_eq x
          rw [← hcast] at h2
          set s := ∑ i, (x i : ℕ)
          have h3 : (d : ℤ) * ((n - 1 : ℕ) : ℤ) = ((d * (n - 1) : ℕ) : ℤ) := by push_cast; ring
          rw [h3] at h2
          generalize d * (n - 1) = e at *
          simp only [mem_range, mem_filter, mem_univ, true_and, mem_singleton, abs_lt]
          omega
      _ ≤ _ := by
          refine sum_le_sum fun l hl => ?_
          have hl' : l < ρ := mem_range.1 hl
          rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, nsmul_eq_mul]
          have h2 : (0 : ℤ) ≤ (ρ : ℤ) ^ 2 - (2 * l - (ρ - 1)) ^ 2 := by
            have h3 : (0 : ℤ) ≤ ((ρ : ℤ) - (2 * l - (ρ - 1))) := by omega
            have h4 : (0 : ℤ) ≤ ((ρ : ℤ) + (2 * l - (ρ - 1))) := by omega
            nlinarith
          refine mul_le_mul_of_nonneg_right ?_ h2
          -- these points lie in one layer
          rcases ({x ∈ ({x | |deviation x| < ρ} : Finset (Fin d → Fin n)) |
            deviation x = 2 * l - (ρ - 1)}).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
          · rw [h0]
            simp
          · refine Nat.cast_le.2 ((card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩).trans
              (hM (∑ i, (x₀ i : ℕ))))
            have h3 := (mem_filter.1 hx).2.trans (mem_filter.1 hx₀).2.symm
            rw [deviation_eq, deviation_eq] at h3
            omega
  have h2 := sum_sq_deviation (n := n) d
  have h3 := sum_sq_sub_sq ρ
  rw [← mul_sum] at h1
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at h1
  push_cast at h1
  linear_combination 3 * h1 + h2 + M * h3

/-- **Lemma 2.6 of G. Moshkovitz and A. Shapira**, arXiv:1206.4001. For `d, n ≥ 1` there is a
number `k` such that at least `(2 / 3) n^{d - 1} / √d` points of `{0, …, n - 1}^d` have the sum `k`
of their coordinates. -/
theorem exists_le_card_layer {d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ k, 2 / 3 * (n : ℝ) ^ (d - 1) / √d ≤ (#{x : Fin d → Fin n | ∑ i, (x i : ℕ) = k} : ℝ) := by
  classical
  let f (k : ℕ) : ℕ := #{x : Fin d → Fin n | ∑ i, (x i : ℕ) = k}
  have hbdd : ∀ k, f k ≤ n ^ d := fun k => (card_le_univ _).trans (by simp)
  -- the largest layer
  obtain ⟨k, hk⟩ : ∃ k, ∀ k', f k' ≤ f k := by
    have h1 : (Set.range f).Finite := (Set.finite_Iic (n ^ d)).subset (by
      rintro _ ⟨k, rfl⟩; exact hbdd k)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h1.exists_maximal (Set.range_nonempty f)
    refine ⟨k, fun k' => ?_⟩
    rcases le_total (f k') (f k) with h | h
    · exact h
    · exact hk ⟨k', rfl⟩ h
  refine ⟨k, ?_⟩
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 hd0
  set u : ℝ := n * √d with hu
  have hu2 : u ^ 2 = n ^ 2 * d := by rw [hu, mul_pow, hsq]
  have hu0 : 0 < u := by positivity
  have hT : 2 / 3 * (n : ℝ) ^ (d - 1) / √d = 2 / 3 * (n : ℝ) ^ d / u := by
    rw [hu, div_eq_div_iff (by positivity) (by positivity), ← pow_sub_one_mul (by omega : d ≠ 0)]
    ring
  rw [hT, div_le_iff₀ hu0]
  change _ ≤ (f k : ℝ) * u
  rcases lt_or_ge u 3 with h3 | h3
  · -- small cases
    have h1 : 1 ≤ f k := by
      refine le_trans ?_ (hk 0)
      exact card_pos.2 ⟨fun _ => ⟨0, hn⟩, by simp⟩
    have h1' : (1 : ℝ) ≤ f k := by exact_mod_cast h1
    have h4 : n ^ 2 * d < 9 := by
      have : u ^ 2 < 9 := by nlinarith
      rw [hu2] at this
      exact_mod_cast this
    have h5 : (n : ℝ) ^ d ≤ 3 / 2 * u := by
      rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
      · rw [Nat.cast_one, one_pow, hu, Nat.cast_one]
        linarith
      · have h6 : n = 2 := by nlinarith
        subst h6
        obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
        · rw [hu]
          norm_num
        · have h8 : (2.8 : ℝ) ≤ u := by
            by_contra hcon
            have h9 : u ^ 2 < 7.84 := by nlinarith [not_le.1 hcon]
            rw [hu2] at h9
            norm_num at h9
          norm_num
          linarith
    nlinarith
  · -- the smallest number of the right parity that is at least `u`
    obtain ⟨ρ, hρ, hρu, hρu'⟩ : ∃ ρ : ℕ, (ρ + d * (n - 1)) % 2 = 1 ∧ u ≤ ρ ∧ (ρ : ℝ) ≤ u + 2 := by
      have h1 := Nat.le_ceil u
      have h2 := Nat.ceil_lt_add_one hu0.le
      rcases Nat.mod_two_eq_zero_or_one (⌈u⌉₊ + d * (n - 1)) with h | h
      · refine ⟨⌈u⌉₊ + 1, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
      · exact ⟨⌈u⌉₊, h, h1, by linarith⟩
    have h1 := card_mul_le_of_layers hn hρ hk
    have h2 : (n : ℝ) ^ d * (3 * ρ ^ 2 - d * (n ^ 2 - 1)) ≤ f k * (2 * ρ ^ 3 + ρ) := by
      exact_mod_cast h1
    set e : ℝ := ρ - u with he
    have hρe : (ρ : ℝ) = u + e := by rw [he]; ring
    have he0 : 0 ≤ e := by linarith
    have he2 : e ≤ 2 := by linarith
    -- the comparison of the two sides
    have h4 : 2 * (2 * (ρ : ℝ) ^ 3 + ρ) ≤ 3 * u * (3 * ρ ^ 2 - d * (n ^ 2 - 1)) := by
      have h5 : (d : ℝ) * (n ^ 2 - 1) = u ^ 2 - d := by rw [hu2]; ring
      have h6 : 0 ≤ e * (6 * u ^ 2 - 3 * u * e - 4 * e ^ 2 - 2) := by
        refine mul_nonneg he0 ?_
        nlinarith [mul_le_mul_of_nonneg_left he2 hu0.le, mul_le_mul_of_nonneg_left he2 he0]
      have h7 : 0 ≤ u * (3 * d - 2) := by nlinarith
      have h8 : 0 ≤ u ^ 3 := by positivity
      rw [h5, hρe]
      nlinarith
    have hρ0 : 0 < 2 * (ρ : ℝ) ^ 3 + ρ := by
      have : (0 : ℝ) < ρ := by linarith
      positivity
    have hT0 : 0 ≤ (n : ℝ) ^ d := by positivity
    refine le_of_mul_le_mul_right ?_ hρ0
    have h5 := mul_le_mul_of_nonneg_left h4 hT0
    have h6 := mul_le_mul_of_nonneg_right h2 hu0.le
    nlinarith

/-- **Theorem 2 of G. Moshkovitz and A. Shapira**, *Ramsey theory, integer partitions and a new
proof of the Erdős–Szekeres theorem*, arXiv:1206.4001: `P_d(n) ≥ 2^{(2 / 3) n^d / √(d + 1)}` for
`d ≥ 1` and `n ≥ 1`. -/
theorem two_rpow_le_partitionCount (d : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 / 3 * (n : ℝ) ^ d / √(d + 1)) ≤ partitionCount d n := by
  obtain ⟨k, hk⟩ := exists_le_card_layer (d := d + 1) (by omega) hn
  rw [Nat.add_sub_cancel] at hk
  push_cast at hk
  have h1 : IsAntichain (· ≤ ·)
      (({x | ∑ i, (x i : ℕ) = k} : Finset (Fin (d + 1) → Fin n)) : Set (Fin (d + 1) → Fin n)) := by
    intro x hx y hy hne hle
    have h2 : ∑ i, (x i : ℕ) = ∑ i, (y i : ℕ) :=
      (mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm
    have h3 := (sum_eq_sum_iff_of_le fun i _ => Fin.le_def.1 (hle i)).1 h2
    exact hne (funext fun i => Fin.ext (h3 i (mem_univ i)))
  have h2 := two_pow_card_le_card_lowerSet _ h1
  rw [card_lowerSet_eq_partitionCount] at h2
  calc (2 : ℝ) ^ (2 / 3 * (n : ℝ) ^ d / √(d + 1)) ≤
        2 ^ ((#{x : Fin (d + 1) → Fin n | ∑ i, (x i : ℕ) = k} : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hk
    _ ≤ partitionCount d n := by
        rw [Real.rpow_natCast]
        exact_mod_cast h2

end Layers

end TopComb
