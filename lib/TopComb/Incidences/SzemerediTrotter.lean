module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Incidences.Curves

@[expose] public section

/-!
# The theorem of Szemerédi and Trotter

Let `P` be a set of `n` points and `L` a set of `m` lines in the plane. An *incidence* is a pair of
a point of `P` and a line of `L` that contains it.

* `TopComb.Incidences.szemeredi_trotter`: **the theorem of E. Szemerédi and W. T. Trotter**: the
  number of incidences is at most `2^(5/3) (n m)^(2/3) + 4 n + m`. Here `2^(5/3) < 3.18`.
* `TopComb.Incidences.sum_card_sub_one_pow_three_le_lines`: the bound for natural numbers.
* `TopComb.Incidences.card_mul_pow_three_le_of_lines`: if every line of `L` contains at least `r +
  1` points of `P`, then `m r ≤ 4 n` or `m r³ ≤ 32 n²`;
  `TopComb.Incidences.card_richLines_le`: at most `256 n² / k³ + 8 n / k` lines contain at least
  `k ≥ 2` points of `P`. For the set of these lines and its finiteness see
  `TopComb.Incidences.richLines` and `TopComb.Incidences.finite_richLines`.
* `TopComb.Incidences.card_le_of_forall_le_card_lines`: the dual bound: at most
  `256 m² / k³ + 2 m / k` points lie on at least `k ≥ 2` of the lines of `L`.

Lines are Mathlib's affine subspaces of dimension 1 of `EuclideanSpace ℝ (Fin 2)`. The proof is that
of L. A. Székely, see `TopComb.Incidences.Curves`; the constants are those that result from the
crossing lemma with the constant `1 / 64`. Better constants are known.

## References

* E. Szemerédi, W. T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3 (1983),
  381–392.
* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combin. Probab.
  Comput. 6 (1997), 353–358.
-/

noncomputable section

open Finset Module

namespace TopComb.Incidences

/-! ### Lines as curves -/

section Lines

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A line is the image of an injective affine map `t ↦ t • v + p`. -/
theorem exists_eq_range_of_finrank_direction_eq_one {ℓ : AffineSubspace ℝ E}
    (h : finrank ℝ ℓ.direction = 1) :
    ∃ p v : E, v ≠ 0 ∧ (ℓ : Set E) = Set.range fun t : ℝ => t • v + p := by
  have hne : (ℓ : Set E).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at h
    exact zero_ne_one h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨⟨v, hv⟩, hv0, hvs⟩ := finrank_eq_one_iff'.1 h
  refine ⟨p, v, fun h0 => hv0 (Subtype.ext h0), Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hvs ⟨x -ᵥ p, AffineSubspace.vsub_mem_direction hx hp⟩
    refine ⟨c, ?_⟩
    have : c • v = x - p := congrArg Subtype.val hc
    simp [this]
  · rintro ⟨t, rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (ℓ.direction.smul_mem t hv) hp

/-- Two different lines have at most one common point. -/
theorem subsingleton_inter_of_finrank_direction_eq_one {ℓ ℓ' : AffineSubspace ℝ E}
    (h : finrank ℝ ℓ.direction = 1) (h' : finrank ℝ ℓ'.direction = 1) (hne : ℓ ≠ ℓ') :
    ((ℓ : Set E) ∩ ℓ').Subsingleton := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  by_contra hxy
  have key {m : AffineSubspace ℝ E} (hm : finrank ℝ m.direction = 1) (h1 : x ∈ m) (h2 : y ∈ m) :
      m = line[ℝ, x, y] := by
    have hle : line[ℝ, x, y] ≤ m := affineSpan_pair_le_of_mem_of_mem h1 h2
    have : FiniteDimensional ℝ m.direction := FiniteDimensional.of_finrank_pos (by omega)
    refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hle).symm
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [hm, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.2 hxy)
  exact hne ((key h hx hy).trans (key h' hx' hy').symm)

end Lines

/-! ### The theorem -/

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable (P : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²))

/-- The lines of `L` as curves. -/
private theorem exists_curves (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    ∃ γ : L → ℝ → ℝ², (∀ ℓ, Continuous (γ ℓ)) ∧ (∀ ℓ, Function.Injective (γ ℓ)) ∧
      MeetAtMostOnce γ ∧ ∀ ℓ : L, Set.range (γ ℓ) = (ℓ : AffineSubspace ℝ ℝ²) := by
  choose p v hv h using fun ℓ : L => exists_eq_range_of_finrank_direction_eq_one (hL ℓ ℓ.2)
  refine ⟨fun ℓ t => t • v ℓ + p ℓ, fun ℓ => by fun_prop, fun ℓ t t' ht => ?_, fun ℓ ℓ' hne => ?_,
    fun ℓ => (h ℓ).symm⟩
  · exact smul_left_injective ℝ (hv ℓ) (add_right_cancel ht)
  · rw [← h, ← h]
    exact subsingleton_inter_of_finrank_direction_eq_one (hL ℓ ℓ.2) (hL ℓ' ℓ'.2)
      fun h => hne (Subtype.ext h)

open scoped Classical in
/-- **The theorem of Szemerédi and Trotter**, for natural numbers. If `e` is the sum over the `m`
lines of `L` of the number of points of `P` on the line minus one, then `e ≤ 4 n` or
`e³ ≤ 64 n² C(m, 2)`, where `n` is the number of points. -/
theorem sum_card_sub_one_pow_three_le_lines (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    ∑ ℓ ∈ L, (#{x ∈ P | x ∈ ℓ} - 1) ≤ 4 * #P ∨
      (∑ ℓ ∈ L, (#{x ∈ P | x ∈ ℓ} - 1)) ^ 3 ≤ 64 * #P ^ 2 * (#L).choose 2 := by
  obtain ⟨γ, hc, hγ, hm, hr⟩ := exists_curves L hL
  have h := sum_card_sub_one_pow_three_le euclideanPlaneHomeomorph hc hγ hm P
  simp only [hr, SetLike.mem_coe, Fintype.card_coe] at h
  rwa [← sum_coe_sort L fun ℓ => #{x ∈ P | x ∈ ℓ} - 1]

open scoped Classical in
/-- **The theorem of Szemerédi and Trotter** (*Extremal problems in discrete geometry*, 1983), with
an explicit constant: the number of incidences between `n` points and `m` lines in the plane is at
most `2^(5/3) (n m)^(2/3) + 4 n + m`. The proof is that of L. A. Székely, *Crossing numbers and hard
Erdős problems in discrete geometry* (1997). -/
theorem szemeredi_trotter (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) :
    (#{q ∈ P ×ˢ L | q.1 ∈ q.2} : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (#P * #L : ℝ) ^ (2 / 3 : ℝ) + 4 * #P + #L := by
  obtain ⟨γ, hc, hγ, hm, hr⟩ := exists_curves L hL
  have h := card_incidences_curves_le euclideanPlaneHomeomorph hc hγ hm P
  simp only [hr, SetLike.mem_coe, Fintype.card_coe] at h
  have h1 : #{q ∈ P ×ˢ L | q.1 ∈ q.2} = ∑ ℓ ∈ L, #{x ∈ P | x ∈ ℓ} := by
    simp_rw [card_filter]
    rw [sum_product_right]
  rwa [h1, ← sum_coe_sort L fun ℓ => #{x ∈ P | x ∈ ℓ}]

open scoped Classical in
/-- **Lines with many points**: if each of the `m` lines of `L` contains at least `r + 1` points of
`P`, then `m r ≤ 4 n` or `m r³ ≤ 32 n²`, where `n` is the number of points of `P`. -/
theorem card_mul_pow_three_le_of_lines (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) {r : ℕ}
    (hr : ∀ ℓ ∈ L, r + 1 ≤ #{x ∈ P | x ∈ ℓ}) :
    #L * r ≤ 4 * #P ∨ #L * r ^ 3 ≤ 32 * #P ^ 2 := by
  obtain ⟨γ, hc, hγ, hm, hr'⟩ := exists_curves L hL
  have h := card_mul_pow_three_le_of_forall_le euclideanPlaneHomeomorph hc hγ hm P (r := r)
    fun ℓ => by simpa [hr'] using hr ℓ ℓ.2
  simpa using h

/-- The lines that contain at least `k` points of `P`. -/
def richLines (k : ℕ) : Set (AffineSubspace ℝ ℝ²) :=
  {ℓ | finrank ℝ ℓ.direction = 1 ∧ k ≤ {x | x ∈ P ∧ x ∈ ℓ}.ncard}

/-- For `k ≥ 2` finitely many lines contain at least `k` points of `P`. -/
theorem finite_richLines {k : ℕ} (hk : 2 ≤ k) : (richLines P k).Finite := by
  refine ((P ×ˢ P).finite_toSet.image fun q => line[ℝ, q.1, q.2]).subset ?_
  rintro ℓ ⟨hℓ, hkℓ⟩
  obtain ⟨x, ⟨hx, hxℓ⟩, y, ⟨hy, hyℓ⟩, hxy⟩ := (Set.one_lt_ncard (P.finite_toSet.subset
    fun _ => And.left)).1 (lt_of_lt_of_le one_lt_two (hk.trans hkℓ))
  refine ⟨(x, y), mem_coe.2 (mem_product.2 ⟨hx, hy⟩), ?_⟩
  by_contra hne
  refine hxy (subsingleton_inter_of_finrank_direction_eq_one ?_ hℓ hne
    ⟨left_mem_affineSpan_pair ℝ x y, hxℓ⟩ ⟨right_mem_affineSpan_pair ℝ x y, hyℓ⟩)
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.2 hxy)

/-- **The number of lines with at least `k` points** (E. Szemerédi, W. T. Trotter, 1983): for `n`
points in the plane and `k ≥ 2`, at most `256 n² / k³ + 8 n / k` lines contain at least `k` of the
points. -/
theorem card_richLines_le {k : ℕ} (hk : 2 ≤ k) :
    ((richLines P k).ncard : ℝ) ≤ 256 * (#P : ℝ) ^ 2 / k ^ 3 + 8 * #P / k := by
  classical
  set L := (finite_richLines P hk).toFinset with hLdef
  rw [Set.ncard_eq_toFinset_card _ (finite_richLines P hk), ← hLdef]
  have hL (ℓ) (h : ℓ ∈ L) : ℓ ∈ richLines P k := (Set.Finite.mem_toFinset _).1 h
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h := card_mul_pow_three_le_of_lines P L (fun ℓ hℓ => (hL ℓ hℓ).1) (r := r) fun ℓ hℓ => by
    refine (hL ℓ hℓ).2.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr2 : ((r + 1 : ℕ) : ℝ) ≤ 2 * r := by push_cast; linarith
  have hr0 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  rcases h with h | h
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hr0]
    have h' : (#L : ℝ) * r ≤ 4 * #P := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg (α := ℝ) #L)]
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [le_div_iff₀ (by positivity)]
    have h' : (#L : ℝ) * r ^ 3 ≤ 32 * #P ^ 2 := by exact_mod_cast h
    calc (#L : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 3 ≤ (#L : ℝ) * (2 * r) ^ 3 := by gcongr
      _ = 8 * ((#L : ℝ) * r ^ 3) := by ring
      _ ≤ 8 * (32 * (#P : ℝ) ^ 2) := by linarith
      _ = _ := by ring

/-- **The number of points on at least `k` lines** (E. Szemerédi, W. T. Trotter, 1983): for `m`
lines in the plane and `k ≥ 2`, at most `256 m² / k³ + 2 m / k` points lie on at least `k` of the
lines. -/
theorem card_le_of_forall_le_card_lines (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) {k : ℕ}
    (hk : 2 ≤ k) (h : ∀ x ∈ P, k ≤ {ℓ | ℓ ∈ L ∧ x ∈ ℓ}.ncard) :
    (#P : ℝ) ≤ 256 * (#L : ℝ) ^ 2 / k ^ 3 + 2 * #L / k := by
  classical
  have h' (x) (hx : x ∈ P) : k ≤ #{ℓ ∈ L | x ∈ ℓ} := by
    refine (h x hx).trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext ℓ
    simp
  have hk0 : (0 : ℝ) < k := by positivity
  rcases le_or_gt (2 * #L) (k * #P) with h1 | h1
  swap
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hk0, mul_comm]
    exact_mod_cast h1.le
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos #P with hP | hP
  · rw [hP, Nat.cast_zero, zero_mul]
    positivity
  -- the number of incidences minus the number of lines
  set e := ∑ ℓ ∈ L, (#{x ∈ P | x ∈ ℓ} - 1) with he
  have h2 : k * #P ≤ e + #L := by
    calc k * #P = ∑ x ∈ P, k := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ P, #{ℓ ∈ L | x ∈ ℓ} := sum_le_sum h'
      _ = ∑ ℓ ∈ L, #{x ∈ P | x ∈ ℓ} := by
        simp_rw [card_filter]
        exact sum_comm
      _ ≤ _ := by
        rw [he, card_eq_sum_ones L, ← sum_add_distrib]
        exact sum_le_sum fun ℓ _ => by omega
  have h3 : k * #P ≤ 2 * e := by omega
  rcases sum_card_sub_one_pow_three_le_lines P L hL with h4 | h4
  · -- few lines through every point: two points lie on at most one line
    have hk8 : k ≤ 8 := by
      by_contra! hk8
      have : 9 * #P ≤ k * #P := Nat.mul_le_mul_right _ hk8
      omega
    have h5 : #P * k.choose 2 ≤ #(L.powersetCard 2) * 1 := by
      refine card_mul_le_card_mul (fun x s => ∀ ℓ ∈ s, x ∈ ℓ) (fun x hx => ?_) fun s hs => ?_
      · refine (Nat.choose_le_choose 2 (h' x hx)).trans ?_
        rw [← card_powersetCard]
        refine card_le_card fun s hs => mem_filter.2 ?_
        obtain ⟨hs, hc⟩ := mem_powersetCard.1 hs
        exact ⟨mem_powersetCard.2 ⟨hs.trans (filter_subset _ _), hc⟩, fun ℓ hℓ =>
          (mem_filter.1 (hs hℓ)).2⟩
      · obtain ⟨hs, hc⟩ := mem_powersetCard.1 hs
        obtain ⟨ℓ, ℓ', hne, rfl⟩ := card_eq_two.1 hc
        refine card_le_one.2 fun x hx y hy => ?_
        have hx := (mem_filter.1 hx).2
        have hy := (mem_filter.1 hy).2
        exact subsingleton_inter_of_finrank_direction_eq_one (hL ℓ (hs (by simp)))
          (hL ℓ' (hs (by simp))) hne ⟨hx ℓ (by simp), hx ℓ' (by simp)⟩
          ⟨hy ℓ (by simp), hy ℓ' (by simp)⟩
    rw [mul_one, card_powersetCard] at h5
    have h6 : k ^ 2 ≤ 4 * k.choose 2 := by
      interval_cases k <;> simp [Nat.choose]
    have h7 : 2 * (#L).choose 2 ≤ #L ^ 2 := by
      rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd, sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have h8 : #P * k ^ 3 ≤ 256 * #L ^ 2 := by
      calc #P * k ^ 3 = k * (#P * k ^ 2) := by ring
        _ ≤ 8 * (#P * (4 * k.choose 2)) :=
          Nat.mul_le_mul hk8 (Nat.mul_le_mul_left _ h6)
        _ ≤ _ := by nlinarith
    exact_mod_cast h8
  · have h5 : (k * #P) ^ 3 ≤ 8 * (64 * #P ^ 2 * (#L).choose 2) := by
      calc (k * #P) ^ 3 ≤ (2 * e) ^ 3 := Nat.pow_le_pow_left h3 3
        _ = 8 * e ^ 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h4
    have h7 : 2 * (#L).choose 2 ≤ #L ^ 2 := by
      rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd, sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have h8 : #P * k ^ 3 ≤ 256 * #L ^ 2 := by
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hP 2)
      calc #P ^ 2 * (#P * k ^ 3) = (k * #P) ^ 3 := by ring
        _ ≤ _ := h5
        _ = #P ^ 2 * (256 * (2 * (#L).choose 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h7)
    exact_mod_cast h8

end TopComb.Incidences
