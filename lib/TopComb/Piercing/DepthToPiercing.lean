module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TopComb.Piercing.Duality
public import TopComb.Piercing.SamplesMissingMatchings

@[expose] public section

/-!
# From the depth bound to piercing for axis-parallel rectangles

Let `A` be a constant such that every finite family of axis-parallel rectangles of depth `D` with
matching number `k` has at most `A * D * k` members (`TopComb.Piercing.Rectangles.DepthBound A`).

* `TopComb.Piercing.Rectangles.DepthBound.sum_le`,
  `TopComb.Piercing.Rectangles.DepthBound.fractionalTransversalNumber_le`: the fractional
  transversal number is at most `A * k`. An optimal fractional matching is replaced by
  multiplicities, and the depth bound is applied to the family with repetitions.
* `TopComb.Piercing.Rectangles.DepthBound.exists_half`: some `60 A k log (2160 e² A²) + 1` points
  meet so many members that the others have matching number at most `k / 2`. The points are drawn
  from an optimal fractional transversal.
* `TopComb.Piercing.Rectangles.DepthBound.exists_finset_card_le`: hence
  `2 (1 + 60 A log (2160 e² A²)) * k` points meet all members.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000.
-/

noncomputable section

open Finset

namespace TopComb.Piercing.Rectangles

universe u

variable {ι : Type u} {A : ℕ}

/-- A constant for the depth bound is at least `1`. -/
theorem DepthBound.one_le (hA : DepthBound A) : 1 ≤ A := by
  have h := hA 1 (fun _ => Set.univ) 1 1
    (fun _ => ⟨Set.univ, Set.univ, Set.univ_nonempty, Set.ordConnected_univ, Set.univ_nonempty,
      Set.ordConnected_univ, Set.univ_prod_univ.symm⟩)
    (fun p => (card_le_univ _).trans_eq (Fintype.card_fin 1))
    (fun s _ => (card_le_univ s).trans_eq (Fintype.card_fin 1))
  simpa using h

/-- **The lemma on duality**, for fractional matchings: the total weight of a fractional matching of
a family of axis-parallel rectangles is at most `A * k` if no `k + 1` members are pairwise
disjoint. -/
theorem DepthBound.sum_le (hA : DepthBound A) [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) {k : ℕ} (hk : MatchingLE F k) {y : ι → ℝ}
    (hy : IsFractionalMatching F y) : ∑ i, y i ≤ A * k := by
  classical
  -- the bound for the family with multiplicities
  have h1 (N : ℕ) : (N : ℝ) * (∑ i, y i - A * k) ≤ A * Fintype.card ι * k := by
    obtain ⟨m, hm⟩ := exists_multiplicities hy.1 N
    have hD : DepthLE (fun e : Σ i, Fin (m i) => F e.1) (N + Fintype.card ι) := fun x => by
      have h2 := card_filter_sigma m fun i => x ∈ F i
      have h3 : ((∑ i with x ∈ F i, m i : ℕ) : ℝ) ≤ (N + Fintype.card ι : ℕ) := by
        refine (hm _).2.trans ?_
        push_cast
        have h4 : ∑ i with x ∈ F i, y i ≤ 1 := by
          convert hy.2 x
          unfold load
          congr
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      refine le_trans (le_of_eq ?_) (Nat.cast_le.1 h3)
      rw [← h2]
    have hM : MatchingLE (fun e : Σ i, Fin (m i) => F e.1) k := fun s hs => by
      have h2 : Set.InjOn (fun e : Σ i, Fin (m i) => e.1) s := fun a ha b hb hab => by
        by_contra hne
        obtain ⟨x, hx⟩ := (hF a.1).nonempty
        have hx' : x ∈ F b.1 := (show a.1 = b.1 from hab) ▸ hx
        exact Set.disjoint_left.1 (hs ha hb hne) hx hx'
      rw [← card_image_of_injOn h2]
      refine hk _ fun i hi j hj hij => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hi)
      obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hj)
      exact hs ha hb fun h => hij (h ▸ rfl)
    have h2 := hA.card_le (fun e : Σ i, Fin (m i) => hF e.1) hD hM
    have h3 : Fintype.card (Σ i, Fin (m i)) = ∑ i, m i := by simp
    rw [h3] at h2
    have h4 : ((∑ i, m i : ℕ) : ℝ) ≤ A * (N + Fintype.card ι) * k := by exact_mod_cast h2
    linarith [(hm univ).1]
  by_contra! h
  obtain ⟨N, hN⟩ := exists_nat_gt ((A * Fintype.card ι * k : ℝ) / (∑ i, y i - A * k))
  rw [div_lt_iff₀ (by linarith)] at hN
  exact (h1 N).not_gt hN

/-- **The lemma on duality** (S. Zerbib, arXiv:2612.25000): `τ*(F) ≤ A · ν(F)` for finite families
of axis-parallel rectangles, if `A` is a constant for the depth bound. -/
theorem DepthBound.fractionalTransversalNumber_le (hA : DepthBound A) [Fintype ι]
    {F : ι → Set (ℝ × ℝ)} (hF : ∀ i, IsRectangle (F i)) :
    fractionalTransversalNumber F ≤ A * matchingNumber F := by
  rw [fractionalTransversalNumber_eq fun i => (hF i).nonempty]
  refine csSup_le ⟨0, 0, ⟨le_rfl, fun x => by simp [load]⟩, by simp⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hA.sum_le hF (matchingLE_matchingNumber F) hy

/-- The constant `2 (1 + 60 A log (2160 e² A²))` for piercing, obtained from a constant `A` for the
depth bound. -/
def piercingConstant (A : ℕ) : ℝ :=
  2 * (1 + 60 * A * Real.log (2160 * Real.exp 1 ^ 2 * A ^ 2))

/-- **Halving the matching number.** If no `k + 1` members of a finite family of axis-parallel
rectangles are pairwise disjoint, `k ≥ 1`, then for a set `S` of at most
`60 A k log (2160 e² A²) + 1` points no `⌊k / 2⌋ + 1` of the members without a point in `S` are
pairwise disjoint. -/
theorem DepthBound.exists_half (hA : DepthBound A) [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) {k : ℕ} (hk1 : 1 ≤ k) (hk : MatchingLE F k) :
    ∃ S : Finset (ℝ × ℝ),
      (#S : ℝ) ≤ 60 * A * k * Real.log (2160 * Real.exp 1 ^ 2 * A ^ 2) + 1 ∧
      MatchingLE (fun i : {i // ∀ x ∈ S, x ∉ F i} => F i) (k / 2) := by
  classical
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA.one_le
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set B : ℝ := 2160 * Real.exp 1 ^ 2 * A ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
    have h2 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
    nlinarith [one_le_mul_of_one_le_of_one_le h1 h2]
  have hL : 0 ≤ Real.log B := Real.log_nonneg hB1
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity, fun s _ => ?_⟩
    rw [eq_empty_of_forall_notMem (s := s) fun i _ => hι.elim i.1]
    exact Nat.zero_le _
  -- the probability measure of an optimal fractional transversal
  obtain ⟨w, y, hw, hy, hwy⟩ :=
    exists_isFractionalTransversal_isFractionalMatching fun i => (hF i).nonempty
  set t := mass w Set.univ with ht
  have ht0 : 0 < t := by
    refine zero_lt_one.trans_le ((hw.2 i₀).trans ?_)
    rw [ht, mass_univ]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw.1 x
  have htk : t ≤ A * k := hwy.trans_le (hA.sum_le hF hk hy)
  let p : w.support → ℝ := fun a => w a / t
  let z : w.support → ℝ × ℝ := fun a => a
  have hp0 (a) : 0 ≤ p a := div_nonneg (hw.1 _) ht0.le
  have hp : ∑ a, p a = 1 := by
    simp only [p]
    rw [← sum_div, sum_coe_sort w.support fun a => w a, ← mass_univ]
    exact div_self ht0.ne'
  have hr : (0 : ℝ) < A * k := by positivity
  have hmass (i : ι) : 1 / (A * k : ℝ) ≤ pointMass p z (F i) := by
    have h1 : pointMass p z (F i) = mass w (F i) / t := by
      rw [pointMass, mass, sum_filter, sum_filter, sum_div,
        ← sum_coe_sort w.support fun a => (if a ∈ F i then w a else 0) / t]
      refine sum_congr rfl fun a _ => ?_
      simp only [p, z]
      split_ifs <;> simp
    rw [h1]
    exact (one_div_le_one_div_of_le ht0 htk).trans (div_le_div_of_nonneg_right (hw.2 i) ht0.le)
  -- the number of points and the probability
  set m := ⌈60 * A * k * Real.log B⌉₊ with hm
  set s := k / 2 + 1 with hs
  have hsk : (k : ℝ) ≤ 2 * s := by
    have : k ≤ 2 * s := by omega
    exact_mod_cast this
  have h1 := sum_productWeight_missed_le hp0 hp z hF hr hmass m s
  have h2 : 1080 * (Real.exp 1 * (A * k) / (2 * s)) ^ 2 * Real.exp (-(m / (60 * (A * k)))) ≤
      1 / 2 := by
    have h3 : Real.log B ≤ m / (60 * (A * k)) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log B * (60 * (A * k)) = 60 * A * k * Real.log B := by ring
        _ ≤ m := Nat.le_ceil _
    have h4 : Real.exp (-(m / (60 * (A * k)))) ≤ B⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      calc B = Real.exp (Real.log B) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h3
    have h5 : Real.exp 1 * (A * k) / (2 * s) ≤ Real.exp 1 * A := by
      rw [div_le_iff₀ (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsk (by positivity)
    calc _ ≤ 1080 * (Real.exp 1 * A) ^ 2 * B⁻¹ := by gcongr
      _ = 1 / 2 := by
        rw [hB]
        field_simp
        norm_num
  have h3 := h1.trans (pow_le_pow_left₀ (by positivity) h2 s)
  have h4 : (1 / 2 : ℝ) ^ s < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨P, hP⟩ : ∃ P : Fin m → w.support, ¬∃ t : Finset ι, #t = s ∧
      (t : Set ι).PairwiseDisjoint F ∧ ∀ i ∈ t, ∀ j, z (P j) ∉ F i := by
    by_contra! h
    simp only [h, filter_true, sum_productWeight hp] at h3
    exact (h3.trans_lt h4).false
  refine ⟨univ.image fun j => z (P j), ?_, fun t ht => ?_⟩
  · calc ((#(univ.image fun j => z (P j)) : ℕ) : ℝ) ≤ m := by
          exact_mod_cast card_image_le.trans_eq (by simp)
      _ ≤ _ := (Nat.ceil_lt_add_one (by positivity)).le
  · by_contra! h
    obtain ⟨t', ht', hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    refine hP ⟨t'.map (Function.Embedding.subtype _), by rw [card_map, hcard], ?_, ?_⟩
    · intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := mem_map.1 (mem_coe.1 hi)
      obtain ⟨b, hb, rfl⟩ := mem_map.1 (mem_coe.1 hj)
      exact ht (ht' ha) (ht' hb) fun h => hij (h ▸ rfl)
    · intro i hi j
      obtain ⟨a, -, rfl⟩ := mem_map.1 hi
      exact a.2 _ (mem_image_of_mem _ (mem_univ j))

/-- **Piercing rectangles** (Theorem 1 of arXiv:2612.25000, with the constant obtained from the
depth bound): if no `k + 1` members of a finite family of axis-parallel rectangles are pairwise
disjoint, then some set of at most `2 (1 + 60 A log (2160 e² A²)) * k` points meets all members. -/
theorem DepthBound.exists_finset_card_le (hA : DepthBound A) [Fintype ι] {F : ι → Set (ℝ × ℝ)}
    (hF : ∀ i, IsRectangle (F i)) {k : ℕ} (hk : MatchingLE F k) :
    ∃ S : Finset (ℝ × ℝ), (#S : ℝ) ≤ piercingConstant A * k ∧ ∀ i, ∃ x ∈ S, x ∈ F i := by
  classical
  induction k using Nat.strong_induction_on generalizing ι with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨∅, by simp, fun i => ?_⟩
    have := hk {i} (by simp)
    simp at this
  obtain ⟨S, hS, hS'⟩ := hA.exists_half hF hk0 hk
  obtain ⟨T, hT, hT'⟩ := ih (k / 2) (Nat.div_lt_self hk0 one_lt_two)
    (fun i : {i // ∀ x ∈ S, x ∉ F i} => hF i) hS'
  refine ⟨S ∪ T, ?_, fun i => ?_⟩
  · have hL : 0 ≤ Real.log (2160 * Real.exp 1 ^ 2 * A ^ 2) := by
      have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA.one_le
      have h1 : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
      have h2 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
      refine Real.log_nonneg ?_
      nlinarith [one_le_mul_of_one_le_of_one_le h1 h2]
    have hC : 0 ≤ piercingConstant A := by
      unfold piercingConstant
      positivity
    have h1 : ((k / 2 : ℕ) : ℝ) ≤ k / 2 := Nat.cast_div_le
    have h2 : (#(S ∪ T) : ℝ) ≤ #S + #T := by exact_mod_cast card_union_le S T
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have h4 := mul_le_mul_of_nonneg_left h1 hC
    have h5 : piercingConstant A * k = 2 * k +
        2 * (60 * A * k * Real.log (2160 * Real.exp 1 ^ 2 * A ^ 2)) := by
      unfold piercingConstant
      ring
    linarith
  · by_cases hi : ∀ x ∈ S, x ∉ F i
    · obtain ⟨x, hx, hx'⟩ := hT' ⟨i, hi⟩
      exact ⟨x, mem_union_right _ hx, hx'⟩
    · push Not at hi
      obtain ⟨x, hx, hx'⟩ := hi
      exact ⟨x, mem_union_left _ hx, hx'⟩

/-- For `A ≤ 29491200` the constant for piercing is less than `1.6 · 10¹¹`. -/
theorem piercingConstant_lt (hA : A ≤ 29491200) : piercingConstant A < 160000000000 := by
  have hA' : (A : ℝ) ≤ 29491200 := by exact_mod_cast hA
  rcases Nat.eq_zero_or_pos A with rfl | hA0
  · norm_num [piercingConstant]
  have hA0' : (0 : ℝ) < A := Nat.cast_pos.2 hA0
  have h1 : Real.log (2160 * Real.exp 1 ^ 2 * A ^ 2) ≤ 2 + 61 * Real.log 2 := by
    have h2 : 2160 * Real.exp 1 ^ 2 * (A : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 * 2 ^ 61 := by
      have h3 : (A : ℝ) ^ 2 ≤ 29491200 ^ 2 := pow_le_pow_left₀ hA0'.le hA' 2
      have h4 : 0 < Real.exp 1 ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]
    refine (Real.log_le_log (by positivity) h2).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    norm_num
  have h2 : Real.log (2160 * Real.exp 1 ^ 2 * A ^ 2) ≤ 45 := by
    linarith [Real.log_two_lt_d9]
  unfold piercingConstant
  have h3 := mul_le_mul_of_nonneg_left h2 hA0'.le
  linarith

end TopComb.Piercing.Rectangles
