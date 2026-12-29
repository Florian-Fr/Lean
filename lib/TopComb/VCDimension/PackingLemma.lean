module

public import Mathlib.Algebra.BigOperators.Expect
public import TopComb.Combinatorics.SpreadFamilies
public import TopComb.VCDimension.UnitDistanceGraph

/-!
# The packing lemma for set systems of bounded VC dimension

Let `P` be a family of subsets of a set `X` with `n` elements, of VC dimension at most `d`, such
that any two different members differ in at least `δ ≥ 1` elements.

* `TopComb.VCDimension.card_le_two_mul_expect_card_trace`: the lemma of D. Haussler and
  B. Chazelle: `|P|` is at most twice the average number of traces of `P` on a set of `m` points
  of `X`, if `m ≥ 4 d n / δ - 1`.
* `TopComb.VCDimension.card_le_mul_div_pow`: **the packing lemma** of D. Haussler:
  `|P| ≤ 2 (4 e)^d (n / δ)^d`.
* `TopComb.VCDimension.card_le_of_card_small_traces_le`: **the size-sensitive packing lemma**: if
  the members have at most `k` elements and on every nonempty set of `m` points at most
  `C₀ m^d₁ r^(d - d₁)` traces have at most `r` elements, then a family with at least two members
  has at most `C n^d₁ k^(d - d₁) / δ^d` members, with a constant `C` that depends only on `d`, `d₁`
  and `C₀`.

## The proof

Let `Y ⊆ X` have `m` elements, and let `a` be a point of `X \ Y`. For a trace `T` on `Y` let `b` and
`c` be the numbers of the members with trace `T` that contain `a` and that do not contain `a`. The
sum of `min b c` over all `a` is at least `δ (|P_T| - 1) / 2` for the family `P_T` of the members
with trace `T`, by a count of the pairs of members that differ in `a`. On the other hand `min b c`
is the weight of an edge of the unit distance graph of the traces on `A = Y ∪ {a}`, and the sum of
the weights of these edges is at most `d |P|`. A count of the pairs `(Y, a)` gives the lemma of
Haussler and Chazelle. For the size-sensitive form, by the inequality of Markov on average at most a
third of the members have a trace with more than `12 d k / δ` elements.

## References

* B. Chazelle, *A note on Haussler's packing lemma*, 1992.
* D. Haussler, *Sphere packing numbers for subsets of the Boolean n-cube with bounded
  Vapnik–Chervonenkis dimension*, J. Combin. Theory Ser. A 69 (1995), 217–232.
* J. Matoušek, *Geometric Discrepancy*, Section 5.3.
* N. H. Mustafa, *A Note on the Size-Sensitive Packing Lemma*, arXiv:1509.04020.
-/

@[expose] public section

open Finset
open scoped symmDiff BigOperators

namespace TopComb.VCDimension

variable {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {X : Finset α} {d δ m k : ℕ}

/-! ### Traces and samples -/

/-- The VC dimension of the family of traces on a set is at most that of the family. -/
theorem vcDim_image_inter_le (P : Finset (Finset α)) (Y : Finset α) :
    (P.image (· ∩ Y)).vcDim ≤ P.vcDim := by
  refine Finset.sup_le fun T hT => Shatters.card_le_vcDim fun T' hT' => ?_
  have hT := mem_shatterer.1 hT
  obtain ⟨U, hU, hTU⟩ := hT.exists_superset
  obtain ⟨S, -, rfl⟩ := mem_image.1 hU
  obtain ⟨_, hV, hTV⟩ := hT hT'
  obtain ⟨R, hR, rfl⟩ := mem_image.1 hV
  refine ⟨R, hR, ?_⟩
  rw [← hTV, ← inter_assoc, eq_comm, inter_eq_left]
  exact inter_subset_left.trans (hTU.trans inter_subset_right)

/-- Sums over the pairs of a set `A` of `m + 1` elements and an element `a ∈ A` are sums over the
pairs of a set `Y = A \ {a}` of `m` elements and an element `a ∉ Y`. -/
theorem sum_powersetCard_succ_erase {M : Type*} [AddCommMonoid M] (X : Finset α) (m : ℕ)
    (f : Finset α → α → M) :
    ∑ A ∈ X.powersetCard (m + 1), ∑ a ∈ A, f (A.erase a) a =
      ∑ Y ∈ X.powersetCard m, ∑ a ∈ X \ Y, f Y a := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun e => ⟨e.1.erase e.2, e.2⟩) (fun e => ⟨insert e.2 e.1, e.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, a⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩,
      h.1.1 h.2, notMem_erase _ _⟩
  · rintro ⟨Y, a⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨A, a⟩ h
    simp [insert_erase (mem_sigma.1 h).2]
  · rintro ⟨Y, a⟩ h
    simp [erase_insert (mem_sdiff.1 (mem_sigma.1 h).2).2]
  · exact fun _ _ => rfl

/-- The sum of `|S ∩ Y|` over the subsets `Y` of `X` with `m` elements. -/
theorem sum_powersetCard_card_inter {S : Finset α} (hS : S ⊆ X) (hm : 0 < m) :
    #X * ∑ Y ∈ X.powersetCard m, #(S ∩ Y) = #S * m * (#X).choose m := by
  have h1 : ∑ Y ∈ X.powersetCard m, #(S ∩ Y) = #S * (#X - 1).choose (m - 1) := by
    simp_rw [← filter_mem_eq_inter, card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter]
    simpa using card_filter_powersetCard_subset {a} X m (singleton_subset_iff.2 (hS ha))
      (by rw [card_singleton]; exact hm)
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h2 : 0 < #X := card_pos.2 ⟨a, hS ha⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h2
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have h3 := Nat.add_one_mul_choose_eq n l
  rw [h1, hn]
  simp only [zero_add, Nat.add_sub_cancel]
  linear_combination #S * h3

/-- **The inequality of Markov** for the size of the trace of a set on a sample: if
`r + 1 ≥ 3 k m / |X|`, then at most a third of the sets of `m` points contains more than `r` points
of a given set with at most `k` elements. -/
theorem three_mul_card_filter_lt_card_inter_le {S : Finset α} (hS : S ⊆ X) (hSk : #S ≤ k)
    (hk : 0 < k) (hm : 0 < m) {r : ℕ} (hr : 3 * k * m ≤ (r + 1) * #X) :
    3 * #{Y ∈ X.powersetCard m | r < #(S ∩ Y)} ≤ (#X).choose m := by
  have h1 : #{Y ∈ X.powersetCard m | r < #(S ∩ Y)} * (r + 1) ≤
      ∑ Y ∈ X.powersetCard m, #(S ∩ Y) := by
    rw [← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun Y hY => (mem_filter.1 hY).2).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  refine le_of_mul_le_mul_left (a := k * m) ?_ (Nat.mul_pos hk hm)
  calc k * m * (3 * #{Y ∈ X.powersetCard m | r < #(S ∩ Y)})
      = 3 * k * m * #{Y ∈ X.powersetCard m | r < #(S ∩ Y)} := by ring
    _ ≤ (r + 1) * #X * #{Y ∈ X.powersetCard m | r < #(S ∩ Y)} := Nat.mul_le_mul_right _ hr
    _ = #X * (#{Y ∈ X.powersetCard m | r < #(S ∩ Y)} * (r + 1)) := by ring
    _ ≤ #X * ∑ Y ∈ X.powersetCard m, #(S ∩ Y) := Nat.mul_le_mul_left _ h1
    _ = #S * m * (#X).choose m := sum_powersetCard_card_inter hS hm
    _ ≤ k * m * (#X).choose m := by gcongr

/-! ### The lemma of Haussler and Chazelle -/

/-- If any two different members of `F` differ in at least `δ` points of `Z`, then the points `a` of
`Z` split `F` evenly enough: the sum of the smaller of the numbers of the members with and without
`a` is at least `δ (|F| - 1) / 2`. -/
private theorem mul_card_le_add_sum_min {F : Finset (Finset α)} {Z : Finset α}
    (hF : ∀ R ∈ F, ∀ S ∈ F, R ≠ S → δ ≤ #{a ∈ Z | a ∈ R ∆ S}) :
    δ * #F ≤ δ + 2 * ∑ a ∈ Z, min #{S ∈ F | a ∈ S} #{S ∈ F | a ∉ S} := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 : (#F * #F - #F) * δ ≤ ∑ a ∈ Z, #{e ∈ F.offDiag | a ∈ e.1 ∆ e.2} := by
    rw [← offDiag_card, ← smul_eq_mul]
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    exact card_nsmul_le_sum _ _ _ fun e he => by
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 he
      exact hF _ h1 _ h2 h3
  have h2 : ∀ a ∈ Z, #{e ∈ F.offDiag | a ∈ e.1 ∆ e.2} ≤
      #F * (2 * min #{S ∈ F | a ∈ S} #{S ∈ F | a ∉ S}) := fun a _ => by
    have h3 : ({e ∈ F.offDiag | a ∈ e.1 ∆ e.2} : Finset _) ⊆
        {S ∈ F | a ∈ S} ×ˢ {S ∈ F | a ∉ S} ∪ {S ∈ F | a ∉ S} ×ˢ {S ∈ F | a ∈ S} := fun e he => by
      simp only [mem_filter, mem_offDiag, mem_symmDiff, mem_union, mem_product] at he ⊢
      tauto
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    rw [card_product, card_product] at h4
    have hb := card_filter_le F (a ∈ ·)
    have hc := card_filter_le F (a ∉ ·)
    refine h4.trans ?_
    rcases min_cases #{S ∈ F | a ∈ S} #{S ∈ F | a ∉ S} with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  have h3 := h1.trans (sum_le_sum h2)
  rw [← mul_sum, ← mul_sum] at h3
  refine le_of_mul_le_mul_left (a := #F) ?_ hne.card_pos
  have h4 : #F * #F - #F + #F = #F * #F := Nat.sub_add_cancel (Nat.le_mul_self _)
  calc #F * (δ * #F) = (#F * #F - #F + #F) * δ := by rw [h4]; ring
    _ = (#F * #F - #F) * δ + #F * δ := add_mul _ _ _
    _ ≤ _ := by rw [mul_add, add_comm]; exact Nat.add_le_add_left h3 _

/-- The weight of the edges in the direction `a` in the unit distance graph of the traces on
`Y ∪ {a}`. -/
private def directionWeight (P : Finset (Finset α)) (Y : Finset α) (a : α) : ℕ :=
  ∑ T ∈ P.image (· ∩ Y), min #{S ∈ P | S ∩ Y = T ∧ a ∈ S} #{S ∈ P | S ∩ Y = T ∧ a ∉ S}

/-- The total weight of the edges on a sample `A` is at most `d |P|`. -/
private theorem sum_directionWeight_erase_le (hd : P.vcDim ≤ d) (A : Finset α) :
    ∑ a ∈ A, directionWeight P (A.erase a) a ≤ d * #P := by
  set 𝒜 := P.image (· ∩ A) with h𝒜
  set w : Finset α → ℕ := fun T => #{S ∈ P | S ∩ A = T} with hw
  have h1 := sum_sum_min_erase_le ((vcDim_image_inter_le P A).trans hd) w
  rw [← h𝒜, ← card_eq_sum_card_image (· ∩ A) P] at h1
  refine le_trans ?_ h1
  have h2 : ∑ S ∈ 𝒜, ∑ a ∈ S with S.erase a ∈ 𝒜, min (w S) (w (S.erase a)) =
      ∑ a ∈ A, ∑ S ∈ 𝒜 with a ∈ S ∧ S.erase a ∈ 𝒜, min (w S) (w (S.erase a)) := by
    refine sum_comm' fun S a => ?_
    simp only [mem_filter]
    refine ⟨fun h => ⟨⟨h.1, h.2⟩, ?_⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
    obtain ⟨R, -, rfl⟩ := mem_image.1 h.1
    exact (mem_inter.1 h.2.1).2
  rw [h2]
  refine sum_le_sum fun a ha => ?_
  have hpos : ∀ T, w T ≠ 0 → T ∈ 𝒜 := fun T hT => by
    obtain ⟨S, hS⟩ := card_pos.1 (Nat.pos_of_ne_zero hT)
    exact mem_image.2 ⟨S, (mem_filter.1 hS).1, (mem_filter.1 hS).2⟩
  have haT : ∀ T ∈ P.image (· ∩ A.erase a), a ∉ T := fun T hT h => by
    obtain ⟨S, -, rfl⟩ := mem_image.1 hT
    exact notMem_erase a A (mem_inter.1 h).2
  have h3 : ∀ T ∈ P.image (· ∩ A.erase a),
      min #{S ∈ P | S ∩ A.erase a = T ∧ a ∈ S} #{S ∈ P | S ∩ A.erase a = T ∧ a ∉ S} =
        min (w (insert a T)) (w T) := fun T hT => by
    have hT := haT T hT
    congr 2 <;> refine filter_congr fun S _ => ?_ <;> rw [inter_erase]
    · constructor
      · rintro ⟨rfl, h⟩
        rw [insert_erase (mem_inter.2 ⟨h, ha⟩)]
      · intro h
        exact ⟨by rw [h, erase_insert hT], (mem_inter.1 (h ▸ mem_insert_self a T)).1⟩
    · constructor
      · rintro ⟨rfl, h⟩
        rw [erase_eq_of_notMem fun h' => h (mem_inter.1 h').1]
      · rintro rfl
        exact ⟨erase_eq_of_notMem hT, fun h => hT (mem_inter.2 ⟨h, ha⟩)⟩
  rw [directionWeight, sum_congr rfl h3,
    ← sum_filter_of_ne (p := fun T => insert a T ∈ 𝒜 ∧ T ∈ 𝒜) fun T _ hT =>
      ⟨hpos _ fun h => hT (by simp [h]), hpos _ fun h => hT (by simp [h])⟩]
  have h4 : ∀ T ∈ ({T ∈ P.image (· ∩ A.erase a) | insert a T ∈ 𝒜 ∧ T ∈ 𝒜} : Finset (Finset α)),
      (insert a T).erase a = T := fun T hT => erase_insert (haT T (mem_filter.1 hT).1)
  refine sum_le_sum_of_injOn (insert a) (fun T hT T' hT' h => ?_)
    (image_subset_iff.2 fun T hT => ?_) (fun T hT => by rw [h4 T hT]) fun _ _ _ => Nat.zero_le _
  · rw [← h4 T hT, ← h4 T' hT', h]
  · rw [mem_filter, h4 T hT]
    exact ⟨(mem_filter.1 hT).2.1, mem_insert_self _ _, (mem_filter.1 hT).2.2⟩

/-- For a sample `Y` the sum of the direction weights over the points outside of `Y` is large,
unless `P` has many traces on `Y`. -/
private theorem mul_card_le_add_sum_directionWeight (hP : ∀ S ∈ P, S ⊆ X)
    (hsep : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → δ ≤ #(R ∆ S)) (Y : Finset α) :
    δ * #P ≤ δ * #(P.image (· ∩ Y)) + 2 * ∑ a ∈ X \ Y, directionWeight P Y a := by
  have h1 : ∀ T ∈ P.image (· ∩ Y), δ * #{S ∈ P | S ∩ Y = T} ≤ δ + 2 * ∑ a ∈ X \ Y,
      min #{S ∈ P | S ∩ Y = T ∧ a ∈ S} #{S ∈ P | S ∩ Y = T ∧ a ∉ S} := fun T _ => by
    simp_rw [← filter_filter]
    refine mul_card_le_add_sum_min fun R hR S hS hRS => ?_
    obtain ⟨hR, hRT⟩ := mem_filter.1 hR
    obtain ⟨hS, hST⟩ := mem_filter.1 hS
    refine (hsep R hR S hS hRS).trans (card_le_card fun a ha => ?_)
    have h2 : a ∈ R ∩ Y ↔ a ∈ S ∩ Y := by rw [hRT, hST]
    have h3 := @hP R hR a
    have h4 := @hP S hS a
    simp only [mem_filter, mem_sdiff, mem_symmDiff, mem_inter] at ha h2 ⊢
    tauto
  have h2 := sum_le_sum h1
  rw [← mul_sum, ← card_eq_sum_card_image, sum_add_distrib, sum_const, ← mul_sum, sum_comm,
    smul_eq_mul, mul_comm _ δ] at h2
  exact h2

/-- **The lemma of Haussler and Chazelle** for a sample of `m` points with
`4 d (n - m) ≤ (m + 1) δ`. For `m = n` the condition is satisfied. -/
theorem card_le_two_mul_expect_card_trace_of_le (hP : ∀ S ∈ P, S ⊆ X) (hd : P.vcDim ≤ d)
    (hδ : 1 ≤ δ) (hsep : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → δ ≤ #(R ∆ S)) (hmX : m ≤ #X)
    (hm : 4 * d * (#X - m) ≤ (m + 1) * δ) :
    (#P : ℝ) ≤ 2 * 𝔼 Y ∈ X.powersetCard m, (#(P.image (· ∩ Y)) : ℝ) := by
  have hC : 0 < (#X).choose m := Nat.choose_pos hmX
  have h1 := sum_le_sum fun Y (_ : Y ∈ X.powersetCard m) =>
    mul_card_le_add_sum_directionWeight hP hsep Y
  rw [sum_const, card_powersetCard, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_powersetCard_succ_erase, smul_eq_mul] at h1
  have h2 := sum_le_sum fun A (_ : A ∈ X.powersetCard (m + 1)) => sum_directionWeight_erase_le hd A
  rw [sum_const, card_powersetCard, smul_eq_mul] at h2
  have h3 := Nat.choose_succ_right_eq #X m
  set c := (#X).choose m
  set c' := (#X).choose (m + 1)
  set W := ∑ A ∈ X.powersetCard (m + 1), ∑ a ∈ A, directionWeight P (A.erase a) a
  set E := ∑ Y ∈ X.powersetCard m, #(P.image (· ∩ Y))
  -- `c δ |P| ≤ δ E + 2 W` and `W ≤ c' d |P|` with `c' (m + 1) = c (n - m)`
  have h4 : (m + 1) * δ * (c * #P) ≤ (m + 1) * δ * (2 * E) := by
    have h5 : 4 * (m + 1) * (c' * (d * #P)) ≤ (m + 1) * δ * (c * #P) :=
      calc 4 * (m + 1) * (c' * (d * #P)) = 4 * d * #P * (c' * (m + 1)) := by ring
        _ = 4 * d * (#X - m) * (c * #P) := by rw [h3]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ hm
    have h6 := Nat.mul_le_mul_left (2 * (m + 1)) h1
    have h7 := Nat.mul_le_mul_left (4 * (m + 1)) h2
    linarith
  have h5 : c * #P ≤ 2 * E := le_of_mul_le_mul_left h4 (by positivity)
  rw [expect_eq_sum_div_card, card_powersetCard, mul_div_assoc', le_div_iff₀ (by exact_mod_cast hC)]
  rw [mul_comm]
  exact_mod_cast h5

/-- **The lemma of Haussler and Chazelle** (Lemma 1 of arXiv:1509.04020, there for a sample of
`4 d n / δ - 1` points). Let `P` be a family of subsets of a set `X` with `n` elements, of VC
dimension at most `d`, any two different members of which differ in at least `δ ≥ 1` elements. If
`4 d n / δ - 1 ≤ m ≤ n`, then `|P|` is at most twice the average number of traces of `P` on a set of
`m` points of `X`. -/
theorem card_le_two_mul_expect_card_trace (hP : ∀ S ∈ P, S ⊆ X) (hd : P.vcDim ≤ d)
    (hδ : 1 ≤ δ) (hsep : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → δ ≤ #(R ∆ S)) (hmX : m ≤ #X)
    (hm : 4 * d * #X / δ - 1 ≤ (m : ℝ)) :
    (#P : ℝ) ≤ 2 * 𝔼 Y ∈ X.powersetCard m, (#(P.image (· ∩ Y)) : ℝ) := by
  refine card_le_two_mul_expect_card_trace_of_le hP hd hδ hsep hmX ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hδ)] at hm
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by exact_mod_cast hm)

/-- A sample size `m ≤ n` with `m ≤ 4 d n / δ` for the lemma of Haussler and Chazelle. -/
private theorem exists_sampleSize (d n : ℕ) (hδ : 1 ≤ δ) :
    ∃ m ≤ n, m * δ ≤ 4 * d * n ∧ 4 * d * (n - m) ≤ (m + 1) * δ ∧
      (1 ≤ n → δ ≤ 4 * d * n → 1 ≤ m) := by
  refine ⟨min (4 * d * n / δ) n, min_le_right _ _,
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _), ?_, fun h1 h2 =>
      le_min ((Nat.one_le_div_iff hδ).2 h2) h1⟩
  rcases min_cases (4 * d * n / δ) n with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
    rw [mul_comm _ δ]
    exact (Nat.lt_mul_div_succ _ hδ).le
  · simp

/-! ### The packing lemmas -/

/-- **The packing lemma** of D. Haussler (Theorem 1 of arXiv:1509.04020, with an explicit constant).
Let `P` be a family of subsets of a set with `n` elements, of VC dimension at most `d`. If any two
different members differ in at least `δ` elements, `1 ≤ δ ≤ n`, then
`|P| ≤ 2 (4 e)^d (n / δ)^d`. -/
theorem card_le_mul_div_pow (hP : ∀ S ∈ P, S ⊆ X) (hd : P.vcDim ≤ d) (hδ : 1 ≤ δ) (hδX : δ ≤ #X)
    (hsep : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → δ ≤ #(R ∆ S)) :
    (#P : ℝ) ≤ 2 * (4 * Real.exp 1) ^ d * ((#X : ℝ) / δ) ^ d := by
  obtain ⟨m, hmX, hm1, hm2, -⟩ := exists_sampleSize d #X hδ
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hn : 1 ≤ (#X : ℝ) / δ := (one_le_div hδ0).2 (by exact_mod_cast hδX)
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have key : ∀ Y ∈ X.powersetCard m,
      (#(P.image (· ∩ Y)) : ℝ) ≤ (4 * Real.exp 1 * ((#X : ℝ) / δ)) ^ d := fun Y hY => by
    have hY := (mem_powersetCard.1 hY).2
    rcases le_or_gt d #Y with h | h
    · refine (card_image_inter_le hd h).trans (pow_le_pow_left₀ (by positivity) ?_ d)
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp only [CharP.cast_eq_zero, div_zero, zero_mul]
        positivity
      · have h1 : (#Y : ℝ) * δ ≤ 4 * d * #X := by rw [hY]; exact_mod_cast hm1
        have h2 : (0 : ℝ) < d := by exact_mod_cast hd0
        rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ h2 hδ0]
        nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans he)]
    · have h1 : #(P.image (· ∩ Y)) ≤ 2 ^ #Y := by
        rw [← card_powerset]
        exact card_le_card (image_subset_iff.2 fun S _ => mem_powerset.2 inter_subset_right)
      have h2 : (#(P.image (· ∩ Y)) : ℝ) ≤ 2 ^ #Y := by exact_mod_cast h1
      refine h2.trans ((pow_le_pow_right₀ one_le_two h.le).trans
        (pow_le_pow_left₀ zero_le_two ?_ d))
      nlinarith
  refine (card_le_two_mul_expect_card_trace_of_le hP hd hδ hsep hmX hm2).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (expect_le (powersetCard_nonempty.2 hmX) key) zero_le_two

/-- **The size-sensitive packing lemma** (Theorem 2 of arXiv:1509.04020, there for all sets `Y` and
all `r`, and without the condition that `P` has two members). Let `P` be a family of subsets of a
set `X` with `n` elements, of VC dimension at most `d`, any two different members of which differ in
at least `δ ≥ 1` elements. Let all members have at most `k` elements, and suppose that for all
nonempty `Y ⊆ X` and all `r ≥ 1` at most `C₀ |Y|^d₁ r^(d - d₁)` traces of `P` on `Y` have at most
`r` elements. If `P` has at least two members, then
`|P| ≤ 6 C₀ (4 d)^d₁ (12 d)^(d - d₁) n^d₁ k^(d - d₁) / δ^d`. -/
theorem card_le_of_card_small_traces_le {d₁ : ℕ} {C₀ : ℝ} (hP : ∀ S ∈ P, S ⊆ X)
    (hd : P.vcDim ≤ d) (hd₁ : d₁ ≤ d) (hδ : 1 ≤ δ)
    (hsep : ∀ R ∈ P, ∀ S ∈ P, R ≠ S → δ ≤ #(R ∆ S)) (hk : ∀ S ∈ P, #S ≤ k)
    (hf : ∀ Y ⊆ X, Y.Nonempty → ∀ r : ℕ, 1 ≤ r →
      (#{T ∈ P.image (· ∩ Y) | #T ≤ r} : ℝ) ≤ C₀ * #Y ^ d₁ * r ^ (d - d₁))
    (hP2 : 1 < #P) :
    (#P : ℝ) ≤ 6 * C₀ * (4 * d) ^ d₁ * (12 * d) ^ (d - d₁) *
      (#X ^ d₁ * k ^ (d - d₁) / δ ^ d) := by
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  -- two members give `δ ≤ 2 k`, `δ ≤ n` and `d ≥ 1`
  obtain ⟨R, hR, S, hS, hRS⟩ := one_lt_card.1 hP2
  have hRSδ := hsep R hR S hS hRS
  have hδk : δ ≤ 2 * k := by
    have h1 := (card_le_card (symmDiff_subset_union (s := R) (t := S))).trans (card_union_le _ _)
    have h2 := hk R hR
    have h3 := hk S hS
    omega
  have hδX : δ ≤ #X := hRSδ.trans
    (card_le_card (symmDiff_subset_union.trans (union_subset (hP R hR) (hP S hS))))
  have hd0 : 1 ≤ d := by
    by_contra h0
    have h1 : P.shatterer ⊆ {∅} := fun T hT => by
      have := (mem_shatterer.1 hT).card_le_vcDim
      rw [mem_singleton, ← card_eq_zero]
      omega
    have h2 := (card_le_card_shatterer P).trans (card_le_card h1)
    rw [card_singleton] at h2
    omega
  have hX : 1 ≤ #X := hδ.trans hδX
  obtain ⟨m, hmX, hm1, hm2, hm0⟩ := exists_sampleSize d #X hδ
  have hm0 : 1 ≤ m := hm0 hX (by nlinarith)
  -- the bound `r` for the size of the traces
  set r := 12 * d * k / δ with hr
  have hr1 : 1 ≤ r := (Nat.one_le_div_iff hδ).2 (by nlinarith)
  have hr2 : r * δ ≤ 12 * d * k := Nat.div_mul_le_self _ _
  have hr3 : 12 * d * k ≤ (r + 1) * δ := by
    rw [mul_comm _ δ]
    exact (Nat.lt_mul_div_succ _ hδ).le
  have hr4 : 3 * k * m ≤ (r + 1) * #X := by
    refine le_of_mul_le_mul_right (a := δ) ?_ hδ
    calc 3 * k * m * δ = 3 * k * (m * δ) := by ring
      _ ≤ 3 * k * (4 * d * #X) := Nat.mul_le_mul_left _ hm1
      _ = 12 * d * k * #X := by ring
      _ ≤ (r + 1) * δ * #X := Nat.mul_le_mul_right _ hr3
      _ = (r + 1) * #X * δ := by ring
  have hC₀ : 0 ≤ C₀ := by
    have h1 := (Nat.cast_nonneg _).trans (hf X subset_rfl (card_pos.1 hX) 1 le_rfl)
    rw [Nat.cast_one, one_pow, mul_one] at h1
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  set B : ℝ := C₀ * (4 * d * #X / δ) ^ d₁ * (12 * d * k / δ) ^ (d - d₁) with hB
  -- the traces with at most `r` elements, and the members with a larger trace
  have h1 : ∀ Y ∈ X.powersetCard m,
      (#(P.image (· ∩ Y)) : ℝ) ≤ #{S ∈ P | r < #(S ∩ Y)} + B := fun Y hY => by
    obtain ⟨hYX, hYm⟩ := mem_powersetCard.1 hY
    have h2 : P.image (· ∩ Y) ⊆
        {S ∈ P | r < #(S ∩ Y)}.image (· ∩ Y) ∪ {T ∈ P.image (· ∩ Y) | #T ≤ r} := fun T hT => by
      rcases le_or_gt #T r with h | h
      · exact mem_union_right _ (mem_filter.2 ⟨hT, h⟩)
      · obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hS, h⟩))
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _))
    have h4 : (#(P.image (· ∩ Y)) : ℝ) ≤
        #{S ∈ P | r < #(S ∩ Y)} + #{T ∈ P.image (· ∩ Y) | #T ≤ r} := by exact_mod_cast h3
    refine h4.trans (add_le_add_right ((hf Y hYX (card_pos.1 (by omega)) r hr1).trans ?_) _)
    have h5 : (m : ℝ) ≤ 4 * d * #X / δ := (le_div_iff₀ hδ0).2 (by exact_mod_cast hm1)
    have h6 : (r : ℝ) ≤ 12 * d * k / δ := (le_div_iff₀ hδ0).2 (by exact_mod_cast hr2)
    rw [hYm, hB]
    gcongr
  -- on average at most a third of the members have a larger trace
  have h2 : 3 * ∑ Y ∈ X.powersetCard m, #{S ∈ P | r < #(S ∩ Y)} ≤ #P * (#X).choose m := by
    simp_rw [card_filter]
    rw [sum_comm, mul_sum, ← smul_eq_mul, ← sum_const]
    simp_rw [← card_filter]
    exact sum_le_sum fun S hS =>
      three_mul_card_filter_lt_card_inter_le (hP S hS) (hk S hS) (by omega) hm0 hr4
  have hC : (0 : ℝ) < (#X).choose m := by exact_mod_cast Nat.choose_pos hmX
  have h3 : 𝔼 Y ∈ X.powersetCard m, (#(P.image (· ∩ Y)) : ℝ) ≤ #P / 3 + B := by
    refine (expect_le_expect h1).trans ?_
    rw [expect_add_distrib, expect_const (powersetCard_nonempty.2 hmX)]
    refine add_le_add_left ?_ _
    rw [expect_eq_sum_div_card, card_powersetCard, div_le_div_iff₀ hC three_pos]
    rw [mul_comm]
    exact_mod_cast h2
  have h4 := card_le_two_mul_expect_card_trace_of_le hP hd hδ hsep hmX hm2
  have h5 : (#P : ℝ) ≤ 6 * B := by linarith
  refine h5.trans_eq ?_
  have h6 : (δ : ℝ) ^ d = δ ^ d₁ * δ ^ (d - d₁) := by rw [← pow_add, Nat.add_sub_cancel' hd₁]
  rw [hB, h6, div_pow, div_pow, mul_pow _ (#X : ℝ), mul_pow _ (k : ℝ)]
  field_simp

end TopComb.VCDimension
