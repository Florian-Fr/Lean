module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Order.Interval.Set.OrdConnected
public import TopComb.Combinatorics.IntersectionGraph
public import TopComb.Piercing.FractionalHellyProperty

/-!
# Intersecting pairs of boxes

A *box* is a product of `d` intervals. The intervals may be open, closed or half-open; the results
are proved for products of order-connected subsets of `d` linear orders
(`TopComb.Piercing.IsIntervalProduct`). The families are indexed, so boxes may be repeated.

* `TopComb.Piercing.exists_mul_ncard_add_card_le`: if no point lies in more than `k ≥ 1` of `n ≥ 1`
  boxes, some box intersects at most `((d - 1) n + k - 1) / d` of the other boxes.
* `TopComb.Piercing.ncard_edgeSet_le_of_forall_ncard_le`: if no point lies in more than `k ≥ 1` of
  `n` boxes, there are at most `(d - 1) / (2 d) n² + (2 k + d - 3) / (2 d) n` intersecting pairs.
* `TopComb.Piercing.ncard_edgeSet_add_choose_two_le`: for `n ≥ k` intervals there are at most
  `(k - 1) n - C(k, 2)` intersecting pairs.
* `TopComb.Piercing.exists_le_ncard_of_mul_sq_le`: `((d - 1) / (2 d) + ε) n²` intersecting pairs
  give a point in at least `d n ε - d / 2 + 1` of the boxes.
* `TopComb.Piercing.exists_mul_le_ncard_of_mul_choose_two_le`: **the fractional Helly theorem for
  boxes**: if `1 - 1 / d < α ≤ 1` and `α C(n, 2)` pairs intersect, some point lies in at least `β n`
  boxes, with `β = (α - (1 - 1 / d)) / 2`.
* `TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard`: if `α C(n, 2)` pairs intersect, some
  point lies in at least `(1 - d √(1 - α)) n` boxes.

The bound for the smallest degree is proved as follows. For each coordinate `i` there are a box
`B i` of the family and a number `c i` such that `c i` lies in the `i`-th side of all boxes whose
`i`-th side meets that of `B i` (choose `B i` with the smallest right end point). A box that meets
all of `B 1, …, B d` contains the point `c`, so at most `k` boxes do this, and every other box meets
at most `d - 1` of the boxes `B i`. The box `B 1` does not count itself, so it accounts for the
summand `-1`. This bounds the sum of the degrees of `B 1, …, B d`. The boxes `B i` need not be
different.

## References

* I. Bárány, F. Fodor, A. Martínez-Pérez, L. Montejano, D. Oliveros, A. Pór, *A fractional Helly
  theorem for boxes*, Comput. Geom. 48 (2015), 221–224, arXiv:1410.0467.
-/

@[expose] public section

open Finset

namespace TopComb.Piercing

variable {ι κ : Type*} {X : κ → Type*} [∀ i, LinearOrder (X i)]

/-- A product of intervals, one in each of the linear orders `X i`. An interval is an
order-connected set; it may be open, closed, half-open, unbounded, degenerate or empty. -/
def IsIntervalProduct (B : Set (∀ i, X i)) : Prop :=
  ∃ S : ∀ i, Set (X i), (∀ i, (S i).OrdConnected) ∧ B = Set.univ.pi S

/-- An open axis-parallel box in `ℝ^κ`: a product of open intervals `(a i, b i)` with
`a i < b i`. -/
def IsOpenBox (B : Set (κ → ℝ)) : Prop :=
  ∃ a b : κ → ℝ, (∀ i, a i < b i) ∧ B = Set.univ.pi fun i => Set.Ioo (a i) (b i)

/-- A closed axis-parallel box in `ℝ^κ`: a product of closed intervals `[a i, b i]` with
`a i ≤ b i`. -/
def IsClosedBox (B : Set (κ → ℝ)) : Prop :=
  ∃ a b : κ → ℝ, (∀ i, a i ≤ b i) ∧ B = Set.univ.pi fun i => Set.Icc (a i) (b i)

theorem IsOpenBox.isIntervalProduct {B : Set (κ → ℝ)} (h : IsOpenBox B) : IsIntervalProduct B := by
  obtain ⟨a, b, -, rfl⟩ := h
  exact ⟨_, fun _ => Set.ordConnected_Ioo, rfl⟩

theorem IsClosedBox.isIntervalProduct {B : Set (κ → ℝ)} (h : IsClosedBox B) :
    IsIntervalProduct B := by
  obtain ⟨a, b, -, rfl⟩ := h
  exact ⟨_, fun _ => Set.ordConnected_Icc, rfl⟩

theorem IsOpenBox.nonempty {B : Set (κ → ℝ)} (h : IsOpenBox B) : B.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact Set.univ_pi_nonempty_iff.2 fun i => Set.nonempty_Ioo.2 (hab i)

theorem IsClosedBox.nonempty {B : Set (κ → ℝ)} (h : IsClosedBox B) : B.Nonempty := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact Set.univ_pi_nonempty_iff.2 fun i => Set.nonempty_Icc.2 (hab i)

/-- **An interval with the smallest right end point.** A nonempty finite family of order-connected
sets has a member `S v` and a point that lies in all members that meet `S v`. -/
theorem exists_forall_inter_nonempty_imp_mem {Y : Type*} [LinearOrder Y] [Nonempty Y]
    {s : Finset ι} (hs : s.Nonempty) {S : ι → Set Y} (hS : ∀ v, (S v).OrdConnected) :
    ∃ v ∈ s, ∃ c, ∀ w ∈ s, (S v ∩ S w).Nonempty → c ∈ S w := by
  classical
  by_cases hne : ∀ v ∈ s, (S v).Nonempty
  · -- one common point for each intersecting pair
    have hp : ∀ v w, ∃ x, (S v ∩ S w).Nonempty → x ∈ S v ∩ S w := fun v w => by
      by_cases h : (S v ∩ S w).Nonempty
      · exact ⟨h.some, fun _ => h.some_mem⟩
      · exact ⟨Classical.arbitrary Y, fun h' => absurd h' h⟩
    choose p hp using hp
    let P : Finset Y := (s ×ˢ s).image fun q => p q.1 q.2
    have hP : ∀ v ∈ s, ∀ w ∈ s, p v w ∈ P := fun v hv w hw =>
      mem_image.2 ⟨(v, w), mem_product.2 ⟨hv, hw⟩, rfl⟩
    -- the largest of these points in each member
    have hb : ∀ v, ∃ b, v ∈ s → b ∈ S v ∧ ∀ x ∈ P, x ∈ S v → x ≤ b := by
      intro v
      by_cases hv : v ∈ s
      · have h1 : (P.filter (· ∈ S v)).Nonempty :=
          ⟨p v v, mem_filter.2 ⟨hP v hv v hv,
            (hp v v (by rw [Set.inter_self]; exact hne v hv)).1⟩⟩
        exact ⟨_, fun _ => ⟨(mem_filter.1 (max'_mem _ h1)).2,
          fun x hx hxv => le_max' _ _ (mem_filter.2 ⟨hx, hxv⟩)⟩⟩
      · exact ⟨Classical.arbitrary Y, fun h => absurd h hv⟩
    choose b hb using hb
    obtain ⟨v, hv, hmin⟩ := s.exists_min_image b hs
    refine ⟨v, hv, b v, fun w hw hvw => ?_⟩
    have hq := hp v w hvw
    exact (hS w).out hq.2 (hb w hw).1 ⟨(hb v hv).2 _ (hP v hv w hw) hq.1, hmin w hw⟩
  · push Not at hne
    obtain ⟨v, hv, hve⟩ := hne
    exact ⟨v, hv, Classical.arbitrary Y, fun w _ h => by simp [hve] at h⟩

/-- **A box that intersects few of the others.** If no point lies in more than `k ≥ 1` of the
`n ≥ 1` boxes, some box intersects at most `((d - 1) n + k - 1) / d` of the other boxes. -/
theorem exists_mul_ncard_add_card_le [Fintype κ] [Nonempty κ] [∀ i, Nonempty (X i)]
    {F : ι → Set (∀ i, X i)} (hF : ∀ v, IsIntervalProduct (F v)) {s : Finset ι} (hs : s.Nonempty)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ x, {v | v ∈ s ∧ x ∈ F v}.ncard ≤ k) :
    ∃ v ∈ s, Fintype.card κ * {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard + #s + 1 ≤
      Fintype.card κ * #s + k := by
  classical
  have hfil : ∀ v, {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard =
      #{w ∈ s | v ≠ w ∧ (F v ∩ F w).Nonempty} := fun v => by
    rw [← Set.ncard_coe_finset, coe_filter]
  simp only [hfil]
  have hd : 1 ≤ Fintype.card κ := Fintype.card_pos
  by_cases hne : ∀ v ∈ s, (F v).Nonempty
  swap
  · push Not at hne
    obtain ⟨v, hv, hve⟩ := hne
    refine ⟨v, hv, ?_⟩
    have h1 := Nat.mul_le_mul_right #s hd
    simp only [hve, Set.empty_inter, Set.not_nonempty_empty, and_false, filter_false, card_empty]
    omega
  choose S hS hFS using hF
  have hside : ∀ {v w}, (F v ∩ F w).Nonempty → ∀ i, (S v i ∩ S w i).Nonempty := by
    rintro v w ⟨x, hv, hw⟩ i
    rw [hFS] at hv hw
    exact ⟨x i, hv i trivial, hw i trivial⟩
  choose B hBs c hc using fun i => exists_forall_inter_nonempty_imp_mem hs (fun v => hS v i)
  have hmem : ∀ {i w}, w ∈ s → (F (B i) ∩ F w).Nonempty → c i ∈ S w i := fun {i w} hw h =>
    hc i w hw (hside h i)
  let m : ι → ℕ := fun w => #{i | B i ≠ w ∧ (F (B i) ∩ F w).Nonempty}
  let A : Finset ι := {w ∈ s | c ∈ F w}
  have hA : #A ≤ k := by
    have := hk c
    rwa [← Set.ncard_coe_finset, coe_filter]
  let i₀ : κ := Classical.arbitrary κ
  -- a box that does not contain `c` misses one of the boxes `B i`
  have hout : ∀ w ∈ s, c ∉ F w → ∃ i, c i ∉ S w i ∧ ¬(F (B i) ∩ F w).Nonempty := by
    intro w hw hcw
    rw [hFS] at hcw
    simp only [Set.mem_univ_pi, not_forall] at hcw
    obtain ⟨i, hi⟩ := hcw
    exact ⟨i, hi, fun h => hi (hmem hw h)⟩
  have hm : ∀ w ∈ s, m w + 1 ≤ Fintype.card κ + if c ∈ F w then 1 else 0 := by
    intro w hw
    split_ifs with hcw
    · exact Nat.add_le_add_right (card_le_univ _) 1
    · obtain ⟨i, -, hi⟩ := hout w hw hcw
      exact Nat.succ_le_of_lt (card_lt_univ_of_notMem (x := i) (by simp [hi]))
  have hm₀ : m (B i₀) + 2 ≤ Fintype.card κ + if c ∈ F (B i₀) then 1 else 0 := by
    have h0 : i₀ ∉ ({i | B i ≠ B i₀ ∧ (F (B i) ∩ F (B i₀)).Nonempty} : Finset κ) := by simp
    split_ifs with hcw
    · have : m (B i₀) < Fintype.card κ := card_lt_univ_of_notMem h0
      omega
    · obtain ⟨i, hi, hi'⟩ := hout _ (hBs i₀) hcw
      have hne0 : i ≠ i₀ := by
        rintro rfl
        exact hi (hmem (hBs _) (by rw [Set.inter_self]; exact hne _ (hBs _)))
      have h2 : m (B i₀) ≤ #((univ.erase i).erase i₀) := card_le_card fun j hj => by
        have hj' := (mem_filter.1 hj).2
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, mem_univ _⟩⟩
        · rintro rfl
          exact hj'.1 rfl
        · rintro rfl
          exact hi' hj'.2
      have h3 : #((univ.erase i).erase i₀) + 2 = Fintype.card κ := by
        have h4 := card_erase_add_one (mem_erase.2 ⟨hne0.symm, mem_univ i₀⟩ : i₀ ∈ univ.erase i)
        have h5 := card_erase_add_one (mem_univ i)
        rw [card_univ] at h5
        omega
      omega
  have hsum : ∑ w ∈ s, m w + #s + 1 ≤ Fintype.card κ * #s + k := by
    have h1 : ∑ w ∈ s.erase (B i₀), (m w + 1) ≤
        ∑ w ∈ s.erase (B i₀), (Fintype.card κ + if c ∈ F w then 1 else 0) :=
      sum_le_sum fun w hw => hm w (mem_of_mem_erase hw)
    have h2 := add_sum_erase s (fun w => m w + 1) (hBs i₀)
    have h3 := add_sum_erase s (fun w => Fintype.card κ + if c ∈ F w then 1 else 0) (hBs i₀)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter] at h1 h2 h3
    rw [mul_comm #s] at h3
    change _ = _ + #A at h3
    omega
  -- double counting
  have hdc : ∑ i, #{w ∈ s | B i ≠ w ∧ (F (B i) ∩ F w).Nonempty} = ∑ w ∈ s, m w := by
    simp only [m, card_filter]
    exact sum_comm
  by_contra! hcon
  have h1 : ∑ _i : κ, (Fintype.card κ * #s + k) <
      ∑ i, (Fintype.card κ * #{w ∈ s | B i ≠ w ∧ (F (B i) ∩ F w).Nonempty} + #s + 1) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hcon (B i) (hBs i)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, hdc, mul_one] at h1
  have h2 := Nat.mul_le_mul_left (Fintype.card κ) hsum
  linarith [mul_add (Fintype.card κ) (∑ w ∈ s, m w) #s,
    mul_add (Fintype.card κ) (∑ w ∈ s, m w + #s) 1,
    mul_add (Fintype.card κ) (Fintype.card κ * #s) k]

/-- **The number of intersecting pairs of boxes.** If no point lies in more than `k ≥ 1` of `n`
boxes, there are at most `(d - 1) / (2 d) n² + (2 k + d - 3) / (2 d) n` intersecting pairs. This is
Theorem 1 of arXiv:1410.0467 with a smaller linear term; there the coefficient of `n` is
`(2 k + d) / (2 d)`. -/
theorem ncard_edgeSet_le_of_forall_ncard_le [Finite ι] [Fintype κ] [Nonempty κ]
    [∀ i, Nonempty (X i)] {F : ι → Set (∀ i, X i)} (hF : ∀ v, IsIntervalProduct (F v)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : ∀ x, {v | x ∈ F v}.ncard ≤ k) :
    ((intersectionGraph F).edgeSet.ncard : ℝ) ≤
      (Fintype.card κ - 1) / (2 * Fintype.card κ) * Nat.card ι ^ 2 +
        (2 * k + Fintype.card κ - 3) / (2 * Fintype.card κ) * Nat.card ι := by
  have hd : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  refine ncard_edgeSet_le_of_exists_card_le F (f := fun n : ℕ =>
    ((Fintype.card κ - 1) / (2 * Fintype.card κ) * n ^ 2 +
        (2 * k + Fintype.card κ - 3) / (2 * Fintype.card κ) * n : ℝ)) (by simp) fun s hs => ?_
  obtain ⟨v, hv, h⟩ := exists_mul_ncard_add_card_le hF hs hk1 fun x =>
    le_trans (Set.ncard_le_ncard (fun _ hv => hv.2) (Set.toFinite _)) (hk x)
  refine ⟨v, hv, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, #s = n + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
  rw [hn, Nat.add_sub_cancel]
  rw [hn] at h
  generalize {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard = e at h ⊢
  have h' : (Fintype.card κ * e + (n + 1) + 1 : ℝ) ≤ Fintype.card κ * (n + 1) + k := by
    exact_mod_cast h
  generalize (Fintype.card κ : ℝ) = d at hd h' ⊢
  have key : ((d - 1) / (2 * d) * ((n + 1 : ℕ) : ℝ) ^ 2 + (2 * k + d - 3) / (2 * d) * (n + 1 : ℕ)) -
      ((d - 1) / (2 * d) * (n : ℝ) ^ 2 + (2 * k + d - 3) / (2 * d) * n + e) =
      (d * (n + 1) + k - (d * e + (n + 1) + 1)) / d := by
    push_cast
    field_simp
    ring
  have : 0 ≤ (d * (n + 1) + k - (d * e + (n + 1) + 1)) / d := div_nonneg (by linarith) hd.le
  linarith

/-- **The number of intersecting pairs of intervals.** If no point lies in more than `k ≥ 1` of
`n ≥ k` intervals, there are at most `(k - 1) n - C(k, 2)` intersecting pairs. This is the upper
bound of Proposition 1 of arXiv:1410.0467. -/
theorem ncard_edgeSet_add_choose_two_le [Finite ι] [Fintype κ] (hκ : Fintype.card κ = 1)
    [∀ i, Nonempty (X i)] {F : ι → Set (∀ i, X i)} (hF : ∀ v, IsIntervalProduct (F v)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Nat.card ι) (hk : ∀ x, {v | x ∈ F v}.ncard ≤ k) :
    (intersectionGraph F).edgeSet.ncard + k.choose 2 ≤ (k - 1) * Nat.card ι := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have hmain := ncard_edgeSet_le_of_exists_card_le F (f := fun n : ℕ =>
    if n ≤ k then (n * (n - 1) / 2 : ℝ) else (k - 1) * n - k * (k - 1) / 2) (by simp) fun s hs => by
      obtain ⟨v, hv, h⟩ := exists_mul_ncard_add_card_le hF hs hk1 fun x =>
        le_trans (Set.ncard_le_ncard (fun _ hv => hv.2) (Set.toFinite _)) (hk x)
      refine ⟨v, hv, ?_⟩
      have h2 : {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard + 1 ≤ #s := by
        classical
        rw [← card_erase_add_one hv, ← Set.ncard_coe_finset (s.erase v)]
        refine Nat.add_le_add_right (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _)) 1
        exact mem_coe.2 (mem_erase.2 ⟨hw.2.1.symm, hw.1⟩)
      rw [hκ, one_mul, one_mul] at h
      generalize {w | w ∈ s ∧ v ≠ w ∧ (F v ∩ F w).Nonempty}.ncard = e at h h2 ⊢
      obtain ⟨n, hn⟩ : ∃ n, #s = n + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
      rw [hn, Nat.add_sub_cancel]
      rw [hn] at h h2
      have h' : (e : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : e + 1 ≤ k)
      have h2' : (e : ℝ) ≤ n := by exact_mod_cast (by omega : e ≤ n)
      split_ifs with h3 h4 h4
      · push_cast
        linarith
      · have : n = k := by omega
        subst this
        push_cast
        linarith
      · omega
      · push_cast
        linarith
  have hcast : (((intersectionGraph F).edgeSet.ncard + k.choose 2 : ℕ) : ℝ) ≤
      (((k - 1) * Nat.card ι : ℕ) : ℝ) := by
    push_cast [Nat.cast_choose_two, Nat.cast_sub hk1]
    split_ifs at hmain with h
    · have : Nat.card ι = k := le_antisymm h hkn
      rw [this] at hmain ⊢
      linarith
    · linarith
  exact_mod_cast hcast

/-- **Many intersecting pairs of boxes give a point of large depth.** If at least
`((d - 1) / (2 d) + ε) n²` pairs of `n ≥ 1` boxes intersect, some point lies in at least
`d n ε - d / 2 + 1` of the boxes. This is Corollary 1 of arXiv:1410.0467, there without the
condition `n ≥ 1`. -/
theorem exists_le_ncard_of_mul_sq_le [Finite ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    [∀ i, Nonempty (X i)] {F : ι → Set (∀ i, X i)} (hF : ∀ v, IsIntervalProduct (F v)) {ε : ℝ}
    (hε : 0 < ε)
    (h : ((Fintype.card κ - 1) / (2 * Fintype.card κ) + ε) * Nat.card ι ^ 2 ≤
      ((intersectionGraph F).edgeSet.ncard : ℝ)) :
    ∃ x, Fintype.card κ * Nat.card ι * ε - Fintype.card κ / 2 + 1 ≤
      ({v | x ∈ F v}.ncard : ℝ) := by
  have hn : (0 : ℝ) < Nat.card ι := by exact_mod_cast Nat.card_pos
  have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  obtain ⟨x, hx⟩ := exists_forall_ncard_mem_le F
  refine ⟨x, ?_⟩
  have hk1 : 1 ≤ {v | x ∈ F v}.ncard := by
    have h1 : (0 : ℝ) < (intersectionGraph F).edgeSet.ncard := lt_of_lt_of_le (by
      have : 0 ≤ (Fintype.card κ - 1 : ℝ) / (2 * Fintype.card κ) :=
        div_nonneg (by linarith) (by linarith)
      positivity) h
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by exact_mod_cast h1.ne')
    induction e with
    | h i j =>
      obtain ⟨y, hy, -⟩ := (SimpleGraph.mem_edgeSet _).1 he |>.2
      exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨i, hy⟩).trans_le (hx y)
  have h2 := h.trans (ncard_edgeSet_le_of_forall_ncard_le hF hk1 hx)
  generalize ({v | x ∈ F v}.ncard : ℝ) = k at h2 ⊢
  generalize (Fintype.card κ : ℝ) = d at hd h2 ⊢
  generalize (Nat.card ι : ℝ) = n at hn h2 ⊢
  have h3 : ε * n ≤ (2 * k + d - 3) / (2 * d) := le_of_mul_le_mul_right (by linarith) hn
  rw [le_div_iff₀ (by linarith)] at h3
  linarith

/-- **The fractional Helly property for boxes**: products of `d` intervals have the property for
pairs, for every `α > 1 - 1 / d` with `α ≤ 1` and with `β = (α - (1 - 1 / d)) / 2`. -/
theorem hasFractionalHelly_isIntervalProduct [Fintype κ] [Nonempty κ] [∀ i, Nonempty (X i)] {α : ℝ}
    (hα : 1 - 1 / (Fintype.card κ : ℝ) < α) (hα1 : α ≤ 1) :
    HasFractionalHelly {B : Set (∀ i, X i) | IsIntervalProduct B} 2 α
      ((α - (1 - 1 / Fintype.card κ)) / 2) := by
  intro n F hF hn h
  rw [← ncard_edgeSet_intersectionGraph, Nat.cast_choose_two] at h
  have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hd' : 1 / (Fintype.card κ : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ := exists_forall_ncard_mem_le F
  refine ⟨x, ?_⟩
  have hk1 : 1 ≤ {v | x ∈ F v}.ncard := by
    have h1 : (0 : ℝ) < (intersectionGraph F).edgeSet.ncard := lt_of_lt_of_le (by
      have : 0 < α := by linarith
      have : (0 : ℝ) < n - 1 := by linarith
      positivity) h
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by exact_mod_cast h1.ne')
    induction e with
    | h i j =>
      obtain ⟨y, hy, -⟩ := (SimpleGraph.mem_edgeSet _).1 he |>.2
      exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨i, hy⟩).trans_le (hx y)
  have h2 := h.trans (ncard_edgeSet_le_of_forall_ncard_le hF hk1 hx)
  have hk1' : (1 : ℝ) ≤ {v | x ∈ F v}.ncard := by exact_mod_cast hk1
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  generalize ({v | x ∈ F v}.ncard : ℝ) = k at h2 hk1' ⊢
  generalize (Fintype.card κ : ℝ) = d at hd hd' h2 hα ⊢
  generalize (n : ℝ) = n at hn' h2 ⊢
  -- `y = d (α - (1 - 1 / d))` lies in `(0, 1]`
  obtain ⟨y, hy⟩ : ∃ y, y = d * α - d + 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have hβ : (α - (1 - 1 / d)) / 2 = y / (2 * d) := by rw [hy]; field_simp; ring
  have hy0 : 0 < y := by
    have : 0 < y / (2 * d) := by rw [← hβ]; linarith
    exact (div_pos_iff_of_pos_right (by linarith)).1 this
  have hy1 : y ≤ 1 := by nlinarith
  have h3 : y * (n - 1) ≤ 2 * k + 2 * d - 4 := by
    have h4 : (α * (n - 1) / 2) * n ≤ ((d - 1) / (2 * d) * n + (2 * k + d - 3) / (2 * d)) * n := by
      linarith
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    have h6 : (d - 1) / (2 * d) * n + (2 * k + d - 3) / (2 * d) =
        ((d - 1) * n + (2 * k + d - 3)) / (2 * d) := by ring
    rw [h6, le_div_iff₀ (by linarith)] at h5
    rw [hy]
    linarith
  rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  rcases le_total (y * n) (2 * d) with h4 | h4
  · nlinarith
  · -- here `2 d (d - 1) ≤ y n (d - 1)`
    have h5 : 0 ≤ (y * n - 2 * d) * (d - 1) := mul_nonneg (by linarith) (by linarith)
    have h6 : y * n * d ≤ (2 * k + 2 * d - 4 + y) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd0.le
    nlinarith

/-- **The fractional Helly theorem for boxes.** Let `1 - 1 / d < α ≤ 1`. If at least `α C(n, 2)`
pairs of `n` nonempty boxes intersect, some point lies in at least `β n` of the boxes, with
`β = (α - (1 - 1 / d)) / 2`. This is the main theorem of arXiv:1410.0467, there without a value of
`β`. -/
theorem exists_mul_le_ncard_of_mul_choose_two_le [Finite ι] [Fintype κ] [Nonempty κ]
    [∀ i, Nonempty (X i)] {F : ι → Set (∀ i, X i)} (hF : ∀ v, IsIntervalProduct (F v))
    (hne : ∀ v, (F v).Nonempty) {α : ℝ} (hα : 1 - 1 / (Fintype.card κ : ℝ) < α) (hα1 : α ≤ 1)
    (h : α * (Nat.card ι).choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ)) :
    ∃ x, (α - (1 - 1 / Fintype.card κ)) / 2 * Nat.card ι ≤ ({v | x ∈ F v}.ncard : ℝ) := by
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at h ⊢
  rcases le_or_gt 2 (Fintype.card ι) with hn | hn
  · rw [ncard_edgeSet_intersectionGraph] at h
    exact (hasFractionalHelly_isIntervalProduct hα hα1).exists_mul_card_le_ncard hF hn h
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨v⟩⟩
    · exact ⟨Classical.arbitrary _, by simp⟩
    · obtain ⟨x, hx⟩ := hne v
      have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
      have hd' : 1 / (Fintype.card κ : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd
      have h1 : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hn
      have h2 : (1 : ℝ) ≤ {v | x ∈ F v}.ncard := by
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hx⟩
      refine ⟨x, le_trans ?_ h2⟩
      nlinarith

/-- **The sharp fractional Helly theorem for intervals.** If at least `α C(n, 2)` pairs of `n`
nonempty order-connected subsets of a linear order intersect, some point lies in at least
`(1 - √(1 - α)) n` of them. -/
theorem exists_one_sub_sqrt_mul_le_ncard [Finite ι] {Y : Type*} [LinearOrder Y] [Nonempty Y]
    {S : ι → Set Y} (hS : ∀ v, (S v).OrdConnected) (hne : ∀ v, (S v).Nonempty) {α : ℝ} (hα1 : α ≤ 1)
    (h : α * (Nat.card ι).choose 2 ≤ ((intersectionGraph S).edgeSet.ncard : ℝ)) :
    ∃ y, (1 - √(1 - α)) * Nat.card ι ≤ ({v | y ∈ S v}.ncard : ℝ) := by
  obtain ⟨y, hy⟩ := exists_forall_ncard_mem_le S
  refine ⟨y, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨v⟩⟩
  · simp
  have hk1 : 1 ≤ {v | y ∈ S v}.ncard := by
    obtain ⟨z, hz⟩ := hne v
    exact ((Set.ncard_pos (Set.toFinite _)).2 ⟨v, hz⟩).trans_le (hy z)
  have hkn : {v | y ∈ S v}.ncard ≤ Nat.card ι := Set.ncard_le_card _
  let F : ι → Set (Unit → Y) := fun v => Set.univ.pi fun _ => S v
  have hG : intersectionGraph F = intersectionGraph S := by
    ext v w
    simp only [intersectionGraph_adj, F]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, hv, hw⟩
      exact ⟨x (), hv () trivial, hw () trivial⟩
    · rintro ⟨x, hv, hw⟩
      exact ⟨fun _ => x, fun _ _ => hv, fun _ _ => hw⟩
  have hF : ∀ x, {v | x ∈ F v}.ncard ≤ {v | y ∈ S v}.ncard := fun x =>
    le_trans (Set.ncard_le_ncard (fun _ hv => hv () trivial) (Set.toFinite _)) (hy (x ()))
  have h2 := ncard_edgeSet_add_choose_two_le (κ := Unit) rfl (fun v => ⟨_, fun _ => hS v, rfl⟩)
    hk1 hkn hF
  rw [hG] at h2
  rw [Nat.cast_choose_two] at h
  have h2' : ((intersectionGraph S).edgeSet.ncard + {v | y ∈ S v}.ncard *
      ({v | y ∈ S v}.ncard - 1) / 2 : ℝ) ≤ ({v | y ∈ S v}.ncard - 1) * Nat.card ι := by
    have h3 : (((intersectionGraph S).edgeSet.ncard + ({v | y ∈ S v}.ncard).choose 2 : ℕ) : ℝ) ≤
      ((({v | y ∈ S v}.ncard - 1) * Nat.card ι : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_choose_two, Nat.cast_sub hk1] at h3
    exact h3
  have hkn' : ({v | y ∈ S v}.ncard : ℝ) ≤ Nat.card ι := by exact_mod_cast hkn
  generalize ({v | y ∈ S v}.ncard : ℝ) = k at h2' hkn' ⊢
  have hn0 : (0 : ℝ) ≤ Nat.card ι := Nat.cast_nonneg _
  generalize (Nat.card ι : ℝ) = n at h h2' hkn' hn0 ⊢
  have h4 : (n - k) ^ 2 ≤ (1 - α) * n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hα1) hn0]
  have h5 : n - k ≤ √(1 - α) * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by linarith)]
  linarith

/-- If at least `α C(n, 2)` pairs of `n` nonempty boxes intersect, some point lies in at least
`(1 - d √(1 - α)) n` of the boxes. This is Theorem 2 of arXiv:1410.0467, there for
`α > 1 - 1 / d²`; for smaller `α` the bound is not positive. -/
theorem exists_one_sub_mul_sqrt_mul_le_ncard [Finite ι] [Fintype κ] [∀ i, Nonempty (X i)]
    {F : ι → Set (∀ i, X i)} (hF : ∀ v, IsIntervalProduct (F v)) (hne : ∀ v, (F v).Nonempty)
    {α : ℝ} (hα1 : α ≤ 1)
    (h : α * (Nat.card ι).choose 2 ≤ ((intersectionGraph F).edgeSet.ncard : ℝ)) :
    ∃ x, (1 - Fintype.card κ * √(1 - α)) * Nat.card ι ≤ ({v | x ∈ F v}.ncard : ℝ) := by
  classical
  have := Fintype.ofFinite ι
  choose S hS hFS using hF
  have hSne : ∀ v i, (S v i).Nonempty := fun v => by
    have := hne v
    rwa [hFS, Set.univ_pi_nonempty_iff] at this
  have hside : ∀ i, ∃ y, (1 - √(1 - α)) * Nat.card ι ≤ ({v | y ∈ S v i}.ncard : ℝ) := fun i => by
    refine exists_one_sub_sqrt_mul_le_ncard (fun v => hS v i) (fun v => hSne v i) hα1
      (h.trans (Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Set.toFinite _))))
    refine SimpleGraph.edgeSet_subset_edgeSet.2 fun v w hvw => ⟨hvw.1, ?_⟩
    obtain ⟨x, hv, hw⟩ := hvw.2
    rw [hFS] at hv hw
    exact ⟨x i, hv i trivial, hw i trivial⟩
  choose c hc using hside
  refine ⟨c, ?_⟩
  have h1 : ({v | c ∈ F v}ᶜ).ncard ≤ ∑ i, ({v | c i ∈ S v i}ᶜ).ncard := by
    simp only [Set.ncard_eq_toFinset_card']
    refine le_trans (card_le_card fun v hv => ?_) card_biUnion_le
    have hv' : c ∉ F v := by simpa using hv
    rw [hFS] at hv'
    simpa using hv'
  have h2 : ∀ i, (({v | c i ∈ S v i}ᶜ).ncard : ℝ) ≤ √(1 - α) * Nat.card ι := fun i => by
    have h3 : (({v | c i ∈ S v i}.ncard + ({v | c i ∈ S v i}ᶜ).ncard : ℕ) : ℝ) = Nat.card ι := by
      exact_mod_cast Set.ncard_add_ncard_compl _
    push_cast at h3
    linarith [hc i]
  have h4 : (({v | c ∈ F v}ᶜ).ncard : ℝ) ≤ Fintype.card κ * (√(1 - α) * Nat.card ι) := by
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    refine (sum_le_sum fun i _ => h2 i).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h5 : (({v | c ∈ F v}.ncard + ({v | c ∈ F v}ᶜ).ncard : ℕ) : ℝ) = Nat.card ι := by
    exact_mod_cast Set.ncard_add_ncard_compl _
  push_cast at h5
  linarith

end TopComb.Piercing
