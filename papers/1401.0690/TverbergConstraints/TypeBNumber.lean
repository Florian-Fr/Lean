module

public import TverbergConstraints.TypeBRainbow
public import TopComb.ColoredTverberg.TypeBTight
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# The colored Tverberg numbers of type B

S. T. Vrećica and R. T. Živaljević, *New cases of the colored Tverberg theorem*, Jerusalem
Combinatorics '93, Contemporary Mathematics 178 (1994), 325–334.

`TverbergConstraints.typeBNumber r d k` is the number `T(r, d, k)` of the paper: the least `t` such
that for any `k + 1` pairwise disjoint finite sets ("colors") of at least `t` points each in `ℝᵈ`
there are `r` pairwise disjoint sets with exactly one point of each color whose convex hulls have a
common point.

* `TverbergConstraints.typeBNumber_eq`: `T(r, d, k) = 2 r - 1` for a prime power `r` and `k < d`
  with `r (d - k) ≤ d`.
* `TverbergConstraints.typeBNumber_mem_Icc`: `2 r - 1 ≤ T(r, d, k) ≤ 4 r - 3` for `r ≥ 1` and
  `k < d` with `(2 r - 1) (d - k) ≤ d`.
* `TverbergConstraints.typeBNumber_le_of_prime`: the upper bound `4 r - 3` if there is a prime
  `p ≥ r` with `p (d - k) ≤ d`.

The upper bound for all `r` uses a prime `p` with `r ≤ p ≤ 2 r - 1`, which exists by Bertrand's
postulate.
-/

noncomputable section

open Finset

namespace TverbergConstraints

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {r s d k t u : ℕ}

/-- Any `k + 1` pairwise disjoint finite sets `C 0, …, C k` of at least `t` points each in `ℝᵈ` have
`r` pairwise disjoint multicolored sets, that is, subsets of their union with exactly one point in
each `C i`, whose convex hulls have a common point. -/
def TypeBAt (r d k t : ℕ) : Prop :=
  ∀ C : Fin (k + 1) → Finset (E d), Pairwise (Function.onFun Disjoint C) → (∀ i, t ≤ #(C i)) →
    ∃ S : Fin r → Finset (E d), Pairwise (Function.onFun Disjoint S) ∧
      (∀ j, S j ⊆ univ.biUnion C) ∧ (∀ j i, #(S j ∩ C i) = 1) ∧
      (⋂ j, convexHull ℝ (S j : Set (E d))).Nonempty

/-- The number `T(r, d, k)` of S. T. Vrećica and R. T. Živaljević (1994): the least `t` such that
`k + 1` disjoint color classes of at least `t` points in `ℝᵈ` always have `r` disjoint multicolored
sets whose convex hulls have a common point. -/
def typeBNumber (r d k : ℕ) : ℕ := sInf {t | TypeBAt r d k t}

theorem TypeBAt.mono (h : TypeBAt r d k t) (htu : t ≤ u) : TypeBAt r d k u :=
  fun C hC hu => h C hC fun i => htu.trans (hu i)

theorem TypeBAt.mono_left (h : TypeBAt s d k t) (hrs : r ≤ s) : TypeBAt r d k t := by
  intro C hC ht
  obtain ⟨S, hS, hsub, hone, y, hy⟩ := h C hC ht
  exact ⟨fun j => S (j.castLE hrs), fun i j hij => hS ((Fin.castLE_injective hrs).ne hij),
    fun j => hsub _, fun j => hone _, y, Set.mem_iInter.2 fun j => Set.mem_iInter.1 hy _⟩

theorem typeBNumber_le (h : TypeBAt r d k t) : typeBNumber r d k ≤ t := Nat.sInf_le h

/-- One multicolored set exists as soon as the color classes are nonempty. -/
theorem typeBAt_one (d k : ℕ) : TypeBAt 1 d k 1 := by
  classical
  intro C hC ht
  choose x hx using fun i => card_pos.1 (ht i)
  refine ⟨fun _ => univ.image x, fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ?_,
    fun _ i => ?_, x 0, Set.mem_iInter.2 fun _ => subset_convexHull ℝ _ (by simp)⟩
  · exact image_subset_iff.2 fun i _ => mem_biUnion.2 ⟨i, mem_univ _, hx i⟩
  · refine card_eq_one.2 ⟨x i, ?_⟩
    ext y
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
    refine ⟨?_, fun h => h ▸ ⟨⟨i, rfl⟩, hx i⟩⟩
    rintro ⟨⟨j, rfl⟩, hj⟩
    by_contra hne
    exact disjoint_left.1 (hC (show j ≠ i from fun h => hne (h ▸ rfl))) (hx j) hj

/-- **Theorem 4** of S. T. Vrećica and R. T. Živaljević, *New cases of the colored Tverberg theorem*
(1994), for prime powers `r`: if `k < d` and `r (d - k) ≤ d`, then `k + 1` disjoint sets of at least
`2 r - 1` points in `ℝᵈ` have `r` disjoint multicolored sets whose convex hulls have a common
point. -/
theorem typeBAt_of_isPrimePow (hr : IsPrimePow r) (hk : k < d) (h : r * (d - k) ≤ d) :
    TypeBAt r d k (2 * r - 1) := by
  classical
  intro C hC ht
  let p : (Σ i, C i) → E d := fun x => x.2
  have hp : Function.Injective p := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (h : (x : E d) = y)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hC hij) x.2 (h ▸ y.2)
    exact congrArg _ (Subtype.ext h)
  have hcol (i : Fin (k + 1)) :
      (univ.filter fun v : Σ i, C i => v.1 = i) = univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨j, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩
      exact (congrArg Sigma.fst hy).symm
  obtain ⟨A, -, hdisj, -, hone, hne⟩ := typeB_complete hr p (fun x => x.1)
    (fun i => by rw [hcol, card_map, card_univ, Fintype.card_coe]; exact ht i) (by
      have h' : (r : ℤ) * ((d : ℤ) - k) ≤ d := by
        have := (Nat.cast_le (α := ℤ)).2 h
        rwa [Nat.cast_mul, Nat.cast_sub hk.le] at this
      rw [typeB_parameter]
      push_cast
      linarith)
  refine ⟨fun j => (A j).image p, fun i j hij => (disjoint_image hp).2 (hdisj i j hij),
    fun j => ?_, fun j i => ?_, by simpa using hne⟩
  · exact image_subset_iff.2 fun x _ => mem_biUnion.2 ⟨x.1, mem_univ _, x.2.2⟩
  · refine Eq.trans ?_ ((card_image_of_injective _ hp).trans (hone j i))
    congr 1
    ext y
    simp only [mem_inter, mem_image, mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      by_contra hij
      exact disjoint_left.1 (hC hij) x.2.2 hy
    · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, x.2.2⟩

/-- **Example 1** of S. T. Vrećica and R. T. Živaljević, *New cases of the colored Tverberg theorem*
(1994): for `r ≥ 1` and `k < d`, color classes of `2 r - 2` points are not sufficient. -/
theorem lt_of_typeBAt (hr : 1 ≤ r) (hk : k < d) (h : TypeBAt r d k t) : 2 * r - 1 ≤ t := by
  classical
  by_contra! hlt
  obtain ⟨p, hp, hA⟩ := TopComb.ColoredTverberg.exists_typeB_coloring_of_card r hr
    (show k + 1 ≤ d from hk)
  let C : Fin (k + 1) → Finset (E d) := fun i => univ.image fun s => p (i, s)
  obtain ⟨S, hS, hsub, hone, hne⟩ := h.mono (show t ≤ 2 * r - 2 by omega) C (by
    refine fun i j hij => disjoint_left.2 fun x hx hy => ?_
    simp only [C, mem_image, mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact hij (congrArg Prod.fst (hp hb)).symm) (fun i => by
    refine le_of_eq (Eq.symm ?_)
    exact (card_image_of_injective _ (hp.comp (Prod.mk_right_injective i))).trans (by simp))
  have himg (j) : p '' (univ.filter fun v => p v ∈ S j : Finset _) = (S j : Set (E d)) := by
    ext y
    simp only [Set.mem_image, mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 (hsub j hy)
      obtain ⟨s, -, rfl⟩ := mem_image.1 hi
      exact ⟨_, hy, rfl⟩
  have := hA (fun j => univ.filter fun v => p v ∈ S j) (fun i j hij => ?_) fun j => ?_
  · simp only [himg] at this
    exact hne.ne_empty this
  · refine disjoint_left.2 fun v hv hw => ?_
    exact disjoint_left.1 (hS hij) (mem_filter.1 hv).2 (mem_filter.1 hw).2
  · rintro ⟨i, a⟩ ha ⟨i', b⟩ hb (rfl : i = i')
    refine hp (card_le_one.1 (hone j i).le _ ?_ _ ?_)
    · exact mem_inter.2 ⟨(mem_filter.1 ha).2, mem_image_of_mem _ (mem_univ _)⟩
    · exact mem_inter.2 ⟨(mem_filter.1 hb).2, mem_image_of_mem _ (mem_univ _)⟩

/-- The set in the definition of `T(r, d, k)` consists of all numbers from `T(r, d, k)` on, if it is
nonempty. -/
theorem typeBAt_iff (hr : TypeBAt r d k t) : TypeBAt r d k u ↔ typeBNumber r d k ≤ u :=
  ⟨typeBNumber_le, (Nat.sInf_mem (s := {t | TypeBAt r d k t}) ⟨t, hr⟩ : TypeBAt r d k _).mono⟩

/-- The lower bound `2 r - 1 ≤ T(r, d, k)`, provided that `T(r, d, k)` is finite. -/
theorem le_typeBNumber (hr : 1 ≤ r) (hk : k < d) (h : TypeBAt r d k t) :
    2 * r - 1 ≤ typeBNumber r d k :=
  lt_of_typeBAt hr hk ((typeBAt_iff h).2 le_rfl)

/-- **Theorem 5, first part**, of S. T. Vrećica and R. T. Živaljević, *New cases of the colored
Tverberg theorem* (1994), for prime powers `r`: `T(r, d, k) = 2 r - 1` for `k ≤ d - 1` and
`r (d - k) ≤ d`. -/
theorem typeBNumber_eq (hr : IsPrimePow r) (hk : k < d) (h : r * (d - k) ≤ d) :
    typeBNumber r d k = 2 * r - 1 :=
  (typeBNumber_le (typeBAt_of_isPrimePow hr hk h)).antisymm
    (le_typeBNumber hr.one_lt.le hk (typeBAt_of_isPrimePow hr hk h))

/-- **Theorem 1** of S. T. Vrećica and R. T. Živaljević, *New cases of the colored Tverberg theorem*
(1994): `T(3, 3, 2) = 5`. Five blue, five red and five white points in space contain the vertices of
three disjoint triangles with vertices of three colors that have a common point, and five is the
least such number. -/
theorem typeBNumber_three_three_two : typeBNumber 3 3 2 = 5 :=
  typeBNumber_eq Nat.prime_three.isPrimePow (by norm_num) (by norm_num)

/-- Between `r` and a prime `p ≥ r` with `p (d - k) ≤ d`, Bertrand's postulate gives a prime that is
at most `2 r - 1`; hence `4 r - 3` points of each color are sufficient. -/
theorem typeBAt_of_prime {p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hrp : r ≤ p) (hk : k < d)
    (h : p * (d - k) ≤ d) : TypeBAt r d k (4 * r - 3) := by
  obtain rfl | hr := hr.eq_or_lt
  · exact typeBAt_one d k
  obtain ⟨q, hq, hrq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (r - 1) (by omega)
  rcases le_total p q with hpq | hqp
  · exact ((typeBAt_of_isPrimePow hp.isPrimePow hk h).mono_left hrp).mono (by omega)
  · exact ((typeBAt_of_isPrimePow hq.isPrimePow hk
      ((Nat.mul_le_mul_right _ hqp).trans h)).mono_left (by omega)).mono (by omega)

/-- The bound `T(r, d, k) ≤ 4 r - 3` of S. T. Vrećica and R. T. Živaljević, *New cases of the
colored Tverberg theorem* (1994), Section 1, for `k < d` and every `r ≥ 1` for which there is a
prime `p ≥ r` with `p (d - k) ≤ d`. -/
theorem typeBNumber_le_of_prime {p : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hrp : r ≤ p) (hk : k < d)
    (h : p * (d - k) ≤ d) : typeBNumber r d k ≤ 4 * r - 3 :=
  typeBNumber_le (typeBAt_of_prime hr hp hrp hk h)

/-- Color classes of `4 r - 3` points are sufficient if `k < d` and `(2 r - 1) (d - k) ≤ d`. -/
theorem typeBAt_four_mul_sub_three (hr : 1 ≤ r) (hk : k < d) (h : (2 * r - 1) * (d - k) ≤ d) :
    TypeBAt r d k (4 * r - 3) := by
  obtain rfl | hr := hr.eq_or_lt
  · exact typeBAt_one d k
  obtain ⟨q, hq, hrq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (r - 1) (by omega)
  exact typeBAt_of_prime hr.le hq (by omega) hk
    ((Nat.mul_le_mul_right _ (by omega : q ≤ 2 * r - 1)).trans h)

/-- **Theorem 5, second part**, of S. T. Vrećica and R. T. Živaljević, *New cases of the colored
Tverberg theorem* (1994): `2 r - 1 ≤ T(r, d, k) ≤ 4 r - 3` for `k ≤ d - 1` and every `r ≥ 1` with
`(2 r - 1) (d - k) ≤ d`. -/
theorem typeBNumber_mem_Icc (hr : 1 ≤ r) (hk : k < d) (h : (2 * r - 1) * (d - k) ≤ d) :
    typeBNumber r d k ∈ Set.Icc (2 * r - 1) (4 * r - 3) :=
  ⟨le_typeBNumber hr hk (typeBAt_four_mul_sub_three hr hk h),
    typeBNumber_le (typeBAt_four_mul_sub_three hr hk h)⟩

end TverbergConstraints
