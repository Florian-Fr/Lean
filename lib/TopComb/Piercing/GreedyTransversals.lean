module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import TopComb.Piercing.Duality

/-!
# Greedy transversals

Let `U i`, `i ∈ ι`, be a finite family of nonempty sets. The greedy algorithm for a transversal
chooses points one by one; every point is contained in the largest possible number of the sets that
do not contain an earlier point.

* `TopComb.Piercing.IsGreedyTransversal U s l`: the list `l` of points is a possible result of the
  greedy algorithm for the sets `U i`, `i ∈ s`.
* `TopComb.Piercing.IsGreedyTransversal.length_le`: **a greedy transversal has at most
  `τ* (1 + 1/2 + ⋯ + 1/Δ) ≤ τ* (1 + ln Δ)` points**, if no point belongs to more than `Δ` of the
  sets, where `τ*` is the fractional transversal number.
* `TopComb.Piercing.exists_transversal_card_le`: hence there is a transversal of at most
  `τ* (1 + ln Δ)` points.
* `TopComb.Piercing.IsGreedyTransversal.length_le_of_cover`: the form for coverings: if a finite
  set of `n` points is covered by `k` of the sets of a family, then the greedy algorithm finds a
  covering by at most `(1 + ln n) k` sets.

A set that is met for the first time by a point that belongs to `k` of the sets that are left gets
the weight `1/k`. The total weight is the number of points. If a point `x` belongs to `m` of the
sets, then the total weight of these sets is at most `1 + 1/2 + ⋯ + 1/m`, since a set that is met at
a time when `j` of them are left has weight at most `1/j`. So the weights, divided by
`1 + 1/2 + ⋯ + 1/Δ`, are a fractional matching.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 10.1.
* L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. 13 (1975),
  383–390.
* V. Chvátal, *A greedy heuristic for the set-covering problem*, Math. Oper. Res. 4 (1979),
  233–235.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Piercing

variable {ι X : Type*} {U : ι → Set X}

open scoped Classical in
/-- The list `l` of points is a possible result of the greedy algorithm for the sets `U i`, `i ∈ s`:
the first point belongs to at least one of the sets and to the largest possible number of them, and
the other points are obtained in the same way from the sets that do not contain the first point. The
algorithm ends when no sets are left. -/
def IsGreedyTransversal (U : ι → Set X) : Finset ι → List X → Prop
  | s, [] => s = ∅
  | s, x :: l => (∃ i ∈ s, x ∈ U i) ∧ (∀ y, #{i ∈ s | y ∈ U i} ≤ #{i ∈ s | x ∈ U i}) ∧
      IsGreedyTransversal U {i ∈ s | x ∉ U i} l

/-- The greedy algorithm has a result for every finite family of nonempty sets. -/
theorem exists_isGreedyTransversal (s : Finset ι) (hU : ∀ i ∈ s, (U i).Nonempty) :
    ∃ l, IsGreedyTransversal U s l := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨[], rfl⟩
  obtain ⟨x₀, hx₀⟩ := hU i₀ hi₀
  -- the numbers of sets are bounded
  obtain ⟨x, hx⟩ : ∃ x, ∀ y, #{i ∈ s | y ∈ U i} ≤ #{i ∈ s | x ∈ U i} := by
    have hfin : (Set.range fun y => #{i ∈ s | y ∈ U i}).Finite :=
      (Set.finite_Iic #s).subset (by rintro _ ⟨y, rfl⟩; exact card_filter_le _ _)
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := hfin.exists_maximal ⟨_, x₀, rfl⟩
    exact ⟨x, fun y => (le_total _ _).elim id fun h' => h ⟨y, rfl⟩ h'⟩
  obtain ⟨i, hi⟩ : ({i ∈ s | x ∈ U i} : Finset ι).Nonempty :=
    card_pos.1 ((card_pos.2 ⟨i₀, mem_filter.2 ⟨hi₀, hx₀⟩⟩).trans_le (hx x₀))
  rw [mem_filter] at hi
  obtain ⟨l, hl⟩ := ih {i ∈ s | x ∉ U i}
    (filter_ssubset.2 ⟨i, hi.1, not_not.2 hi.2⟩) fun j hj => hU j (mem_filter.1 hj).1
  exact ⟨x :: l, ⟨i, hi⟩, fun y => by convert hx y, by convert hl⟩

/-- The points of a greedy transversal meet all sets. -/
theorem IsGreedyTransversal.exists_mem {s : Finset ι} {l : List X}
    (h : IsGreedyTransversal U s l) : ∀ i ∈ s, ∃ x ∈ l, x ∈ U i := by
  classical
  induction l generalizing s with
  | nil =>
    rw [IsGreedyTransversal] at h
    simp [h]
  | cons x l ih =>
    intro i hi
    by_cases hx : x ∈ U i
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨y, hy, hyi⟩ := ih h.2.2 i (mem_filter.2 ⟨hi, hx⟩)
      exact ⟨y, List.mem_cons_of_mem _ hy, hyi⟩

/-- The sum of `a` of the summands of a harmonic sum, each with denominator at most `k`. -/
theorem div_add_sum_le_sum {a m k : ℕ} (hk : a + m ≤ k) :
    (a : ℝ) / k + ∑ j ∈ range m, 1 / ((j : ℝ) + 1) ≤
      ∑ j ∈ range (a + m), 1 / ((j : ℝ) + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := ih (by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h2 : 1 / (k : ℝ) ≤ 1 / (((a + m : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : a + m + 1 ≤ k))
    rw [show a + 1 + m = a + m + 1 by omega, sum_range_succ, Nat.cast_add_one, add_div]
    linarith

open scoped Classical in
/-- **The weights of the greedy algorithm**: the number of points of a greedy transversal is the
total weight for weights on the sets such that the sets that contain a given point have total weight
at most `1 + 1/2 + ⋯ + 1/m`, where `m` is their number. -/
theorem IsGreedyTransversal.exists_weights {s : Finset ι} {l : List X}
    (h : IsGreedyTransversal U s l) : ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i ∈ s, y i = l.length ∧
      ∀ x, ∑ i ∈ s with x ∈ U i, y i ≤
        ∑ j ∈ range #{i ∈ s | x ∈ U i}, 1 / ((j : ℝ) + 1) := by
  induction l generalizing s with
  | nil =>
    rw [IsGreedyTransversal] at h
    subst h
    exact ⟨0, fun _ => le_rfl, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨⟨i₀, hi₀⟩, hmax, hl⟩ := h
    obtain ⟨y, hy0, hy1, hy2⟩ := ih hl
    set k := #{i ∈ s | x ∈ U i} with hk
    have hk0 : (0 : ℝ) < k := by
      exact_mod_cast card_pos.2 ⟨i₀, mem_filter.2 hi₀⟩
    let z : ι → ℝ := fun i => if x ∈ U i then 1 / (k : ℝ) else y i
    have hz (t : Finset ι) : ∑ i ∈ t, z i =
        (#{i ∈ t | x ∈ U i} : ℝ) / k + ∑ i ∈ t with x ∉ U i, y i := by
      simp only [z, sum_ite, sum_const, nsmul_eq_mul]
      rw [mul_one_div]
    refine ⟨z, fun i => ?_, ?_, fun v => ?_⟩
    · simp only [z]
      split_ifs
      exacts [by positivity, hy0 i]
    · rw [hz, ← hk, div_self hk0.ne', hy1, List.length_cons, Nat.cast_add_one, add_comm]
    · rw [hz, filter_comm (p := fun i => v ∈ U i) (q := fun i => x ∉ U i)]
      have h1 : #{i ∈ {i ∈ s | v ∈ U i} | x ∈ U i} + #{i ∈ {i ∈ s | x ∉ U i} | v ∈ U i} =
          #{i ∈ s | v ∈ U i} := by
        rw [filter_comm (p := fun i => x ∉ U i) (q := fun i => v ∈ U i),
          card_filter_add_card_filter_not]
      refine (add_le_add le_rfl (hy2 v)).trans ?_
      refine (div_add_sum_le_sum (h1.trans_le (hmax v))).trans_eq ?_
      rw [h1]

/-- **The size of a greedy transversal** (L. Lovász, V. Chvátal): if no point belongs to more than
`Δ` of the finitely many nonempty sets `U i`, then every greedy transversal has at most
`τ* (1 + 1/2 + ⋯ + 1/Δ)` points, and this is at most `τ* (1 + ln Δ)`. -/
theorem IsGreedyTransversal.length_le [Fintype ι] (hU : ∀ i, (U i).Nonempty) {Δ : ℕ}
    (hΔ : ∀ x, {i | x ∈ U i}.ncard ≤ Δ) {l : List X} (h : IsGreedyTransversal U univ l) :
    (l.length : ℝ) ≤ fractionalTransversalNumber U * ∑ j ∈ range Δ, 1 / ((j : ℝ) + 1) ∧
      (l.length : ℝ) ≤ fractionalTransversalNumber U * (1 + Real.log Δ) := by
  classical
  obtain ⟨w, y₀, hw, hy₀, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hU
  have hτ : fractionalTransversalNumber U = mass w Set.univ :=
    IsLeast.csInf_eq ⟨⟨w, hw, rfl⟩, by
      rintro _ ⟨w', hw', rfl⟩
      exact hwy.trans_le (hy₀.sum_le hw')⟩
  have h0 : 0 ≤ fractionalTransversalNumber U := hτ ▸ mass_nonneg hw.1 _
  obtain ⟨y, hy0, hy1, hy2⟩ := h.exists_weights
  set H : ℝ := ∑ j ∈ range Δ, 1 / ((j : ℝ) + 1) with hH
  have hH0 : 0 ≤ H := sum_nonneg fun j _ => by positivity
  have hle : ∀ x, load U y x ≤ H := fun x => by
    have h1 : #{i | x ∈ U i} ≤ Δ := by
      refine le_trans (le_of_eq ?_) (hΔ x)
      rw [← Set.ncard_coe_finset]
      simp
    refine le_trans ?_ ((hy2 x).trans (sum_le_sum_of_subset_of_nonneg (range_mono h1)
      fun j _ _ => by positivity))
    exact le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)
  have h1 : (l.length : ℝ) ≤ fractionalTransversalNumber U * H := by
    rcases hH0.eq_or_lt with h2 | h2
    · -- no point belongs to one of the sets
      have h3 : ∀ i, y i ≤ 0 := fun i => by
        obtain ⟨x, hx⟩ := hU i
        exact ((single_le_sum (f := y) (fun i _ => hy0 i)
          (mem_filter.2 ⟨mem_univ i, hx⟩)).trans (hle x)).trans_eq h2.symm
      rw [← h2, mul_zero, ← hy1]
      exact sum_nonpos fun i _ => h3 i
    · have h3 : IsFractionalMatching U (H⁻¹ • y) :=
        ⟨smul_nonneg (inv_nonneg.2 hH0) hy0, fun x => by
          have : load U (H⁻¹ • y) x = H⁻¹ * load U y x := by simp [load, mul_sum]
          rw [this, inv_mul_eq_div, div_le_one h2]
          exact hle x⟩
      have h4 := h3.sum_le hw
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h4
      rwa [hy1, ← hτ, inv_mul_le_iff₀ h2, mul_comm] at h4
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left ?_ h0)⟩
  have h2 : ((harmonic Δ : ℚ) : ℝ) = H := by
    simp [harmonic, hH]
  exact h2 ▸ harmonic_le_one_add_log Δ

/-- **The transversal number and the fractional transversal number** (L. Lovász): if no point
belongs to more than `Δ` of the finitely many nonempty sets `U i`, then there is a transversal of at
most `τ* (1 + ln Δ)` points. -/
theorem exists_transversal_card_le [Fintype ι] (hU : ∀ i, (U i).Nonempty) {Δ : ℕ}
    (hΔ : ∀ x, {i | x ∈ U i}.ncard ≤ Δ) :
    ∃ N : Finset X, (∀ i, ∃ x ∈ N, x ∈ U i) ∧
      (#N : ℝ) ≤ fractionalTransversalNumber U * (1 + Real.log Δ) := by
  classical
  obtain ⟨l, hl⟩ := exists_isGreedyTransversal (univ : Finset ι) fun i _ => hU i
  refine ⟨l.toFinset, fun i => ?_, le_trans ?_ (hl.length_le hU hΔ).2⟩
  · obtain ⟨x, hx, hxi⟩ := hl.exists_mem i (mem_univ i)
    exact ⟨x, List.mem_toFinset.2 hx, hxi⟩
  · exact_mod_cast l.toFinset_card_le

/-- **The greedy algorithm for coverings** (V. Chvátal, L. Lovász). Let `S j` be sets in a finite
set with `n` elements, and let the greedy algorithm choose sets one by one, each with the largest
possible number of elements that are not yet covered. If some `k` of the sets cover all elements,
then the algorithm ends with a covering by at most `(1 + ln n) k` sets. -/
theorem IsGreedyTransversal.length_le_of_cover [Fintype ι] {κ : Type*} {S : κ → Set ι}
    {l : List κ} (h : IsGreedyTransversal (fun i => {j | i ∈ S j}) univ l) {K : Finset κ}
    (hK : ∀ i, ∃ j ∈ K, i ∈ S j) :
    (∀ i, ∃ j ∈ l, i ∈ S j) ∧ (l.length : ℝ) ≤ (1 + Real.log (Fintype.card ι)) * #K := by
  classical
  refine ⟨fun i => h.exists_mem i (mem_univ i), ?_⟩
  have hU : ∀ i, ({j | i ∈ S j} : Set κ).Nonempty := fun i =>
    let ⟨j, _, hj⟩ := hK i
    ⟨j, hj⟩
  have h1 := (h.length_le hU (Δ := Fintype.card ι) fun x =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])).2
  refine h1.trans ?_
  rw [mul_comm]
  have hlog : 0 ≤ Real.log (Fintype.card ι) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the members of `K` with weight one are a fractional transversal
  let w : κ →₀ ℝ := Finsupp.indicator K fun _ _ => 1
  have hwj : ∀ j, w j = if j ∈ K then 1 else 0 := fun j => by simp [w, Finsupp.indicator_apply]
  have hsupp : w.support ⊆ K := Finsupp.support_indicator_subset _ _
  have hw : IsFractionalTransversal (fun i => {j | i ∈ S j}) w := by
    refine ⟨fun j => ?_, fun i => ?_⟩
    · rw [hwj]
      split_ifs <;> simp
    · obtain ⟨j, hj, hij⟩ := hK i
      rw [mass_eq_sum hsupp]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => ?_) hj)
      · rw [hwj, ite_eq_left hj]
        exact (ite_eq_left (show j ∈ {j | i ∈ S j} from hij)).symm
      · rw [hwj]
        split_ifs <;> simp
  have hbdd : BddBelow {t | ∃ w : κ →₀ ℝ,
      IsFractionalTransversal (fun i => {j | i ∈ S j}) w ∧ mass w Set.univ = t} :=
    ⟨0, by
      rintro _ ⟨w', hw', rfl⟩
      exact mass_nonneg hw'.1 _⟩
  refine (csInf_le hbdd ⟨w, hw, rfl⟩).trans (le_of_eq ?_)
  · rw [mass_eq_sum hsupp, card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun j hj => by simp [hwj, hj]

end TopComb.Piercing
