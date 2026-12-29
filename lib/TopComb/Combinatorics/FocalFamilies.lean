module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Near-sunflowers and focal families

A family of `r` different subsets of a set is a *near-sunflower* if every point lies in `0`, `1`,
`r - 1` or `r` of them. A family of `r` different vectors `x₀, …, x_{r-1}` over an alphabet is
*focal* with focus `x₀` if in each coordinate at least `r - 2` of the vectors `x₁, …, x_{r-1}` agree
with `x₀`. In the binary case a focal family is a near-sunflower in which the focus is always in the
majority.

* `TopComb.IsNearSunflower`, `TopComb.NearSunflowerFree`, `TopComb.maxNearSunflowerFree`:
  near-sunflowers, the families that contain none of size `r`, and their largest size;
* `TopComb.IsFocal`, `TopComb.FocalFree`, `TopComb.maxFocalFree`: the same for focal families of
  vectors over an arbitrary alphabet;
* `TopComb.maxNearSunflowerFree_le_maxFocalFree`: the comparison of the two extremal functions;
* `TopComb.FocalFree.card_le`, `TopComb.maxFocalFree_le`: a family of vectors of length `n` over
  `q` letters without focal families of size `r` has at most `(r - 1) q ^ ⌈(r - 2) n / (r - 1)⌉`
  members;
* `TopComb.pow_ceil_le_maxFocalFree`: the lower bound `q ^ ⌈(r - 2) n / (r - 1)⌉` for prime powers
  `q ≥ n`, by the codes of Reed and Solomon.

For the upper bound the coordinates are divided into `r - 1` parts of almost the same size. If the
family is large, some member `x₀` is, for each part, not determined by its coordinates outside of
the part. The members that show this form a focal family together with `x₀`.

## References

* N. Alon, R. Holzman, *Near-sunflowers and focal families*, arXiv:2010.05992.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### Definitions -/

section Definitions

variable {ι α : Type*} [DecidableEq ι]

/-- A finite family of `r` sets is a *near-sunflower* if every point lies in `0`, `1`, `r - 1` or
`r` of the sets. Definition 1.1 of arXiv:2010.05992. -/
def IsNearSunflower (𝓗 : Finset (Finset ι)) : Prop :=
  ∀ i, #{A ∈ 𝓗 | i ∈ A} = 0 ∨ #{A ∈ 𝓗 | i ∈ A} = 1 ∨
    #{A ∈ 𝓗 | i ∈ A} = #𝓗 - 1 ∨ #{A ∈ 𝓗 | i ∈ A} = #𝓗

/-- A family of sets that contains no near-sunflower of size `r`. -/
def NearSunflowerFree (r : ℕ) (𝓕 : Finset (Finset ι)) : Prop :=
  ∀ 𝓗 ⊆ 𝓕, #𝓗 = r → ¬ IsNearSunflower 𝓗

open scoped Classical in
/-- The largest number of members of a family of subsets of `{1, …, n}` that contains no
near-sunflower of size `r`. -/
noncomputable def maxNearSunflowerFree (r n : ℕ) : ℕ :=
  ({𝓕 | NearSunflowerFree r 𝓕} : Finset (Finset (Finset (Fin n)))).sup card

variable [Fintype ι] [DecidableEq α]

/-- A finite family `𝓗` of `r` vectors is *focal* with focus `x₀ ∈ 𝓗` if in every coordinate at
least `r - 2` of the other `r - 1` vectors agree with `x₀`. Definition 1.2 of arXiv:2010.05992, for
an arbitrary alphabet as in Section 3 there. -/
def IsFocal (x₀ : ι → α) (𝓗 : Finset (ι → α)) : Prop :=
  x₀ ∈ 𝓗 ∧ ∀ i, #𝓗 - 2 ≤ #{y ∈ 𝓗.erase x₀ | y i = x₀ i}

/-- A family of vectors that contains no focal family of size `r`. -/
def FocalFree (r : ℕ) (𝓕 : Finset (ι → α)) : Prop :=
  ∀ 𝓗 ⊆ 𝓕, #𝓗 = r → ∀ x₀, ¬ IsFocal x₀ 𝓗

open scoped Classical in
/-- The largest number of members of a family of vectors of length `n` over an alphabet with `q`
letters that contains no focal family of size `r`. -/
noncomputable def maxFocalFree (q r n : ℕ) : ℕ :=
  ({𝓕 | FocalFree r 𝓕} : Finset (Finset (Fin n → Fin q))).sup card

end Definitions

/-! ### The extremal functions -/

section Extremal

variable {q r n m : ℕ}

theorem NearSunflowerFree.card_le_max {𝓕 : Finset (Finset (Fin n))} (h : NearSunflowerFree r 𝓕) :
    #𝓕 ≤ maxNearSunflowerFree r n := by
  classical exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

theorem maxNearSunflowerFree_le
    (h : ∀ 𝓕 : Finset (Finset (Fin n)), NearSunflowerFree r 𝓕 → #𝓕 ≤ m) :
    maxNearSunflowerFree r n ≤ m := by
  classical exact Finset.sup_le fun 𝓕 h𝓕 => h 𝓕 (mem_filter.1 h𝓕).2

/-- For `r ≥ 1` the maximum in the definition of `maxNearSunflowerFree` is attained. -/
theorem exists_card_eq_maxNearSunflowerFree (hr : r ≠ 0) (n : ℕ) :
    ∃ 𝓕 : Finset (Finset (Fin n)), NearSunflowerFree r 𝓕 ∧ #𝓕 = maxNearSunflowerFree r n := by
  classical
  obtain ⟨𝓕, h, h'⟩ := exists_mem_eq_sup
    ({𝓕 | NearSunflowerFree r 𝓕} : Finset (Finset (Finset (Fin n))))
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun 𝓢 hS hc => by simp_all⟩⟩ card
  exact ⟨𝓕, (mem_filter.1 h).2, h'.symm⟩

theorem FocalFree.card_le_max {𝓕 : Finset (Fin n → Fin q)} (h : FocalFree r 𝓕) :
    #𝓕 ≤ maxFocalFree q r n := by
  classical exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

theorem maxFocalFree_le_of_forall
    (h : ∀ 𝓕 : Finset (Fin n → Fin q), FocalFree r 𝓕 → #𝓕 ≤ m) : maxFocalFree q r n ≤ m := by
  classical exact Finset.sup_le fun 𝓕 h𝓕 => h 𝓕 (mem_filter.1 h𝓕).2

/-- For `r ≥ 1` the maximum in the definition of `maxFocalFree` is attained. -/
theorem exists_card_eq_maxFocalFree (hr : r ≠ 0) (q n : ℕ) :
    ∃ 𝓕 : Finset (Fin n → Fin q), FocalFree r 𝓕 ∧ #𝓕 = maxFocalFree q r n := by
  classical
  obtain ⟨𝓕, h, h'⟩ := exists_mem_eq_sup
    ({𝓕 | FocalFree r 𝓕} : Finset (Finset (Fin n → Fin q)))
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun 𝓢 hS hc => by simp_all⟩⟩ card
  exact ⟨𝓕, (mem_filter.1 h).2, h'.symm⟩

end Extremal

/-! ### Reformulations -/

section Reformulations

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A family is focal with focus `x₀` if and only if in every coordinate at most one of the members
differs from `x₀`. -/
theorem isFocal_iff {x₀ : ι → α} {𝓗 : Finset (ι → α)} (hc : 2 ≤ #𝓗) :
    IsFocal x₀ 𝓗 ↔ x₀ ∈ 𝓗 ∧ ∀ i, #{y ∈ 𝓗 | y i ≠ x₀ i} ≤ 1 := by
  refine and_congr_right fun h0 => forall_congr' fun i => ?_
  have h1 := card_filter_add_card_filter_not (s := 𝓗.erase x₀) (fun y => y i = x₀ i)
  have h2 : {y ∈ 𝓗.erase x₀ | ¬ y i = x₀ i} = {y ∈ 𝓗 | y i ≠ x₀ i} := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => h.2 (by rw [h']), h.1⟩, h.2⟩⟩
  rw [h2, card_erase_of_mem h0] at h1
  omega

/-- Members `y j ≠ x₀` of a family, such that in each coordinate at most one of them differs from
`x₀`, form a focal family together with `x₀`. -/
theorem exists_isFocal_of_forall_ne {κ : Type*} [Fintype κ] {𝓕 : Finset (ι → α)} {x₀ : ι → α}
    (h0 : x₀ ∈ 𝓕) {y : κ → ι → α} (hy : ∀ j, y j ∈ 𝓕) (hne : ∀ j, y j ≠ x₀)
    (h : ∀ i j j', y j i ≠ x₀ i → y j' i ≠ x₀ i → j = j') (hκ : 1 ≤ Fintype.card κ) :
    ∃ 𝓗 ⊆ 𝓕, #𝓗 = Fintype.card κ + 1 ∧ IsFocal x₀ 𝓗 := by
  classical
  have hinj : Function.Injective y := fun j j' hjj' => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hne j)
    exact h i j j' hi (hjj' ▸ hi)
  have hc : #(insert x₀ (univ.image y)) = Fintype.card κ + 1 := by
    rw [card_insert_of_notMem, card_image_of_injective _ hinj, card_univ]
    simpa using hne
  refine ⟨insert x₀ (univ.image y), ?_, hc, (isFocal_iff (by omega)).2
    ⟨mem_insert_self _ _, fun i => card_le_one.2 ?_⟩⟩
  · simpa [insert_subset_iff, h0, image_subset_iff] using hy
  · simp only [mem_filter, mem_insert, mem_image, mem_univ, true_and]
    rintro _ ⟨rfl | ⟨j, rfl⟩, h1⟩ _ ⟨rfl | ⟨j', rfl⟩, h2⟩
    · rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rw [h i j j' h1 h2]

/-- A family without focal families of size `r` keeps this property when the coordinates are
indexed by another set and the alphabet is embedded into another alphabet. -/
theorem FocalFree.image {κ β : Type*} [Fintype κ] [DecidableEq β] {r : ℕ}
    (hr : 2 ≤ r) {𝓕 : Finset (ι → α)} (h : FocalFree r 𝓕) (e : κ ≃ ι) {f : α → β}
    (hf : Function.Injective f) : FocalFree r (𝓕.image fun x j => f (x (e j))) := by
  have hinj : Function.Injective fun (x : ι → α) (j : κ) => f (x (e j)) := fun x y hxy => by
    funext i
    simpa using hf (congrFun hxy (e.symm i))
  intro 𝓗 hH hc x₀ hx
  obtain ⟨𝓖, hG, rfl⟩ := subset_image_iff.1 hH
  rw [card_image_of_injective _ hinj] at hc
  obtain ⟨h0, h1⟩ := (isFocal_iff (by rw [card_image_of_injective _ hinj]; omega)).1 hx
  obtain ⟨z, hz, rfl⟩ := mem_image.1 h0
  refine h 𝓖 (by exact_mod_cast hG) hc z ((isFocal_iff (by omega)).2 ⟨hz, fun i => ?_⟩)
  have h2 := h1 (e.symm i)
  rw [filter_image, card_image_of_injective _ hinj] at h2
  simpa [hf.eq_iff] using h2

end Reformulations

/-! ### Binary vectors and sets -/

section Binary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of the coordinates of a binary vector with entry `1`; this identifies the binary vectors
with the sets of coordinates. -/
def binaryEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] : (ι → Fin 2) ≃ Finset ι where
  toFun x := {i | x i = 1}
  invFun A i := if i ∈ A then 1 else 0
  left_inv x := by
    funext i
    by_cases h : x i = 1
    · simp [h]
    · simp only [mem_filter, mem_univ, true_and, h, ite_false]
      omega
  right_inv A := by ext i; simp

@[simp] theorem mem_binaryEquiv {x : ι → Fin 2} {i : ι} : i ∈ binaryEquiv ι x ↔ x i = 1 := by
  simp [binaryEquiv]

/-- The sets that belong to a focal family of binary vectors form a near-sunflower. -/
theorem IsFocal.isNearSunflower {x₀ : ι → Fin 2} {𝓗 : Finset (ι → Fin 2)} (hc : 2 ≤ #𝓗)
    (h : IsFocal x₀ 𝓗) : IsNearSunflower (𝓗.map (binaryEquiv ι).toEmbedding) := by
  intro i
  have h1 := ((isFocal_iff hc).1 h).2 i
  rw [filter_map, card_map, card_map]
  have h2 : ({y ∈ 𝓗 | ((i ∈ ·) ∘ (binaryEquiv ι).toEmbedding) y} : Finset (ι → Fin 2)) =
      {y ∈ 𝓗 | y i = 1} := filter_congr fun y _ => by simp
  rw [h2]
  have h3 := card_filter_add_card_filter_not (s := 𝓗) (fun y => y i = 1)
  by_cases hx : x₀ i = 1
  · rw [hx] at h1
    change _ + #{y ∈ 𝓗 | y i ≠ 1} = _ at h3
    omega
  · have h4 : ({y ∈ 𝓗 | y i ≠ x₀ i} : Finset (ι → Fin 2)) = {y ∈ 𝓗 | y i = 1} :=
      filter_congr fun y _ => by omega
    rw [h4] at h1
    omega

/-- A family of sets without near-sunflowers of size `r`, seen as a family of binary vectors,
contains no focal families of size `r`. -/
theorem NearSunflowerFree.focalFree {r : ℕ} (hr : 2 ≤ r) {𝓕 : Finset (Finset ι)}
    (h : NearSunflowerFree r 𝓕) : FocalFree r (𝓕.map (binaryEquiv ι).symm.toEmbedding) := by
  intro 𝓗 hH hc x₀ hx
  refine h (𝓗.map (binaryEquiv ι).toEmbedding) ?_ (by rwa [card_map])
    (hx.isNearSunflower (by omega))
  intro A hA
  obtain ⟨x, hxH, rfl⟩ := mem_map.1 hA
  obtain ⟨B, hB, hBx⟩ := mem_map.1 (hH hxH)
  simpa [← hBx] using hB

/-- The comparison `g_ns(n) ≤ g_ff(n)` of the extremal functions for near-sunflowers and for focal
families; first inequality of Theorem 1.3(a) of arXiv:2010.05992. -/
theorem maxNearSunflowerFree_le_maxFocalFree {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    maxNearSunflowerFree r n ≤ maxFocalFree 2 r n :=
  maxNearSunflowerFree_le fun 𝓕 h => by simpa using (h.focalFree hr).card_le_max

end Binary

/-! ### The upper bound -/

section UpperBound

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The exponent in the bounds: `⌈(r - 2) n / (r - 1)⌉ = n - ⌊n / (r - 1)⌋`. -/
theorem ceil_mul_div_eq_sub {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ⌈((r : ℝ) - 2) * n / (r - 1)⌉₊ = n - n / (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h0 : n / (m + 1) ≤ n := Nat.div_le_self _ _
  have h1 : ((m + 2 : ℕ) : ℝ) - 2 = m := by push_cast; ring
  have h2 : ((m + 2 : ℕ) : ℝ) - 1 = m + 1 := by push_cast; ring
  have h3 : ((n / (m + 1) : ℕ) : ℝ) * (m + 1) + (n % (m + 1) : ℕ) = n := by
    exact_mod_cast Nat.div_add_mod' n (m + 1)
  have h4 : ((n % (m + 1) : ℕ) : ℝ) + 1 ≤ m + 1 := by
    exact_mod_cast Nat.mod_lt n (Nat.succ_pos m)
  have h5 : (0 : ℝ) ≤ (n % (m + 1) : ℕ) := Nat.cast_nonneg _
  rw [h1, h2, show m + 2 - 1 = m + 1 by omega]
  refine le_antisymm (Nat.ceil_le.2 ?_) ?_
  · rw [Nat.cast_sub h0, div_le_iff₀ hm]
    nlinarith
  · have h6 := (div_le_iff₀ hm).1 (Nat.le_ceil ((m : ℝ) * n / (m + 1)))
    have h7 : (n : ℝ) < (⌈(m : ℝ) * n / (m + 1)⌉₊ : ℕ) + (n / (m + 1) : ℕ) + 1 := by
      by_contra! h8
      nlinarith [mul_le_mul_of_nonneg_right h8 hm.le]
    have h8 : n < ⌈(m : ℝ) * n / (m + 1)⌉₊ + n / (m + 1) + 1 := by exact_mod_cast h7
    omega

/-- The coordinates have a division into `m` parts with at least `⌊n / m⌋` elements each. -/
theorem exists_forall_div_le_card_fiber (ι : Type*) [Fintype ι] {m : ℕ} (hm : 0 < m) :
    ∃ c : ι → Fin m, ∀ j, Fintype.card ι / m ≤ #{i | c i = j} := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨fun i => ⟨e i % m, Nat.mod_lt _ hm⟩, fun j => ?_⟩
  have h1 : ∀ t : Fin (Fintype.card ι / m), m * t + j < Fintype.card ι := fun t => by
    have h2 : m * (t + 1) ≤ m * (Fintype.card ι / m) := Nat.mul_le_mul_left _ t.2
    have h3 := Nat.mul_div_le (Fintype.card ι) m
    have h4 := j.2
    rw [mul_add, mul_one] at h2
    omega
  rw [← Fintype.card_fin (Fintype.card ι / m), ← card_univ]
  refine card_le_card_of_injOn (fun t => e.symm ⟨m * t + j, h1 t⟩) (fun t _ => ?_)
    fun t _ t' _ h => ?_
  · simp [Fin.ext_iff, Nat.mod_eq_of_lt j.2]
  · have h2 := congrArg Fin.val (e.symm.injective h)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (by simpa using h2))

/-- **The upper bound for families without focal subfamilies.** A family of vectors with coordinates
in `ι` over the alphabet `α` that contains no focal family of size `r ≥ 2` has at most
`(r - 1) |α| ^ ⌈(r - 2) |ι| / (r - 1)⌉` members. Upper bound of Theorem 3.1 of arXiv:2010.05992. -/
theorem FocalFree.card_le {r : ℕ} (hr : 2 ≤ r) {𝓕 : Finset (ι → α)} (h : FocalFree r 𝓕) :
    #𝓕 ≤ (r - 1) * Fintype.card α ^ ⌈((r : ℝ) - 2) * Fintype.card ι / (r - 1)⌉₊ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [ceil_mul_div_eq_sub hr, Nat.add_sub_cancel]
  rcases isEmpty_or_nonempty α with hα | hα
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have h1 : #𝓕 ≤ 1 := card_le_one_of_subsingleton 𝓕
      simp only [Fintype.card_eq_zero, Nat.zero_sub, pow_zero, mul_one]
      omega
    · simp [eq_empty_of_isEmpty 𝓕]
  obtain ⟨c, hc⟩ := exists_forall_div_le_card_fiber ι (m := m) (by omega)
  by_contra! hlt
  -- the vectors determined by their coordinates outside of the part `j`
  let U : Fin m → Finset (ι → α) := fun j =>
    {x ∈ 𝓕 | ∀ y ∈ 𝓕, (∀ i, c i ≠ j → y i = x i) → y = x}
  have hU : ∀ j, #(U j) ≤ Fintype.card α ^ (Fintype.card ι - Fintype.card ι / m) := fun j => by
    have h1 : #(U j) ≤ Fintype.card ({i // c i ≠ j} → α) := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun x i => x i) (fun _ _ => mem_univ _) fun x hx y hy hxy => ?_
      exact (mem_filter.1 hy).2 x (mem_filter.1 hx).1 fun i hi => congrFun hxy ⟨i, hi⟩
    refine h1.trans ?_
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left (hc j) _)
  have h2 : #(univ.biUnion U) < #𝓕 := by
    refine (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun j _ => hU j)).trans_lt ?_
    simpa using hlt
  obtain ⟨x₀, h0, h0'⟩ := exists_mem_notMem_of_card_lt_card h2
  simp only [U, mem_biUnion, mem_univ, true_and, mem_filter, h0, not_exists, not_forall] at h0'
  choose y hy hyx hne using h0'
  obtain ⟨𝓗, h3, h4, h5⟩ := exists_isFocal_of_forall_ne h0 hy hne
    (fun i j j' h h' => (by_contra fun hj => h (hyx j i hj) : c i = j).symm.trans
      (by_contra fun hj => h' (hyx j' i hj))) (by simp; omega)
  exact h 𝓗 h3 (by simpa using h4) x₀ h5

/-- The upper bound `g(n) ≤ (r - 1) q ^ ⌈(r - 2) n / (r - 1)⌉` for the extremal function of focal
families over an alphabet with `q` letters. Upper bound of Theorem 3.1 of arXiv:2010.05992. -/
theorem maxFocalFree_le {r : ℕ} (hr : 2 ≤ r) (q n : ℕ) :
    maxFocalFree q r n ≤ (r - 1) * q ^ ⌈((r : ℝ) - 2) * n / (r - 1)⌉₊ :=
  maxFocalFree_le_of_forall fun 𝓕 h => by simpa using h.card_le hr

end UpperBound

/-! ### Reed–Solomon codes -/

section ReedSolomon

open Polynomial

/-- **The codes of Reed and Solomon contain no focal families.** Over a finite field with at least
`|ι|` elements there is a family of `|K| ^ ⌈(r - 2) |ι| / (r - 1)⌉` vectors with coordinates in `ι`
that contains no focal family of size `r ≥ 2`. -/
theorem exists_focalFree_card_eq_pow {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    [DecidableEq K] (hK : Fintype.card ι ≤ Fintype.card K) {r : ℕ} (hr : 2 ≤ r) :
    ∃ 𝓕 : Finset (ι → K), FocalFree r 𝓕 ∧
      #𝓕 = Fintype.card K ^ ⌈((r : ℝ) - 2) * Fintype.card ι / (r - 1)⌉₊ := by
  obtain ⟨a⟩ : Nonempty (ι ↪ K) := Function.Embedding.nonempty_of_card_le hK
  set d := ⌈((r : ℝ) - 2) * Fintype.card ι / (r - 1)⌉₊ with hd
  have hdn : d ≤ Fintype.card ι := by rw [hd, ceil_mul_div_eq_sub hr]; exact Nat.sub_le _ _
  let φ : (Fin d → K) → ι → K := fun v i => ((degreeLTEquiv K d).symm v : K[X]).eval (a i)
  -- different polynomials agree in fewer than `d` points
  have hφ : ∀ v w, v ≠ w → #{i | φ v i = φ w i} < d := fun v w hvw => by
    by_contra! hle
    refine hvw ((degreeLTEquiv K d).symm.injective (Subtype.ext ?_))
    refine eq_of_degrees_lt_of_eval_index_eq (v := a) ({i | φ v i = φ w i} : Finset ι)
      a.injective.injOn ?_ ?_ fun i hi => (mem_filter.1 hi).2
    · exact (mem_degreeLT.1 (Subtype.coe_prop _)).trans_le (by exact_mod_cast hle)
    · exact (mem_degreeLT.1 (Subtype.coe_prop _)).trans_le (by exact_mod_cast hle)
  have hinj : Function.Injective φ := fun v w hvw => by
    by_contra hne
    have h1 := hφ v w hne
    simp only [hvw, filter_true, card_univ] at h1
    omega
  refine ⟨univ.image φ, fun 𝓗 hH hc x₀ hx => ?_, by
    rw [card_image_of_injective _ hinj]; simp⟩
  -- one of the other members agrees with the focus in at least `d` coordinates
  have h1 : (r - 2) * Fintype.card ι ≤ ∑ y ∈ 𝓗.erase x₀, #{i | y i = x₀ i} := by
    have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := 𝓗.erase x₀)
      (t := (univ : Finset ι)) (fun y i => y i = x₀ i)
    simp only [bipartiteAbove, bipartiteBelow] at h2
    rw [h2, mul_comm, ← card_univ, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun i _ => hc ▸ hx.2 i
  obtain ⟨v, -, hv⟩ := mem_image.1 (hH hx.1)
  have h3 : ∀ y ∈ 𝓗.erase x₀,
      (#{i | y i = x₀ i} : ℝ) < ((r : ℝ) - 2) * Fintype.card ι / (r - 1) := by
    intro y hy
    obtain ⟨w, -, rfl⟩ := mem_image.1 (hH (mem_of_mem_erase hy))
    refine Nat.lt_ceil.1 (hv ▸ hφ w v fun h => ?_)
    exact ne_of_mem_erase hy (by rw [h, hv])
  have h4 : #(𝓗.erase x₀) = r - 1 := by rw [card_erase_of_mem hx.1, hc]
  have h5 := sum_lt_sum_of_nonempty (card_pos.1 (by omega)) h3
  have hr' : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [sum_const, h4, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
    mul_div_cancel₀ _ hr'.ne'] at h5
  have h6 : (((r - 2) * Fintype.card ι : ℕ) : ℝ) ≤ ∑ y ∈ 𝓗.erase x₀, (#{i | y i = x₀ i} : ℝ) := by
    exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_sub hr] at h6
  exact absurd h5 (not_lt.2 h6)

/-- If `q ≥ n` is a prime power, then the extremal function for focal families over an alphabet with
`q` letters satisfies `g(n) ≥ q ^ ⌈(r - 2) n / (r - 1)⌉`. Proposition 3.2 of arXiv:2010.05992. -/
theorem pow_ceil_le_maxFocalFree {q n r : ℕ} (hq : IsPrimePow q) (hn : n ≤ q) (hr : 2 ≤ r) :
    q ^ ⌈((r : ℝ) - 2) * n / (r - 1)⌉₊ ≤ maxFocalFree q r n := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let K := GaloisField p k
  have : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  obtain ⟨𝓕, h𝓕, hc⟩ := exists_focalFree_card_eq_pow (ι := Fin n) (K := K) (by simpa [hK]) hr
  have h1 := h𝓕.image hr (Equiv.refl _) (Fintype.equivFinOfCardEq hK).injective
  have h2 := h1.card_le_max
  rw [card_image_of_injective, hc, hK, Fintype.card_fin] at h2
  · exact h2
  · exact fun x y hxy => funext fun i => by simpa using congrFun hxy i

end ReedSolomon

end TopComb
