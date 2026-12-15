module

public import TopComb.Por.LevelPair

@[expose] public section

/-!
# Stable patterns of missing colors

Let `E ⊆ ℕ` be a finite set colored by `c : ℕ → Fin r`, and let a pattern `z` give the missing
color of each level `lo, …, hi`. The *placement* of `E` for `z` fills each class increasingly into
the levels where its color is present (`place`); the elements of class `γ` above the cut between
the levels `τ` and `τ + 1` are the `cnt z hi γ (τ + 1)` largest ones (`upper`). Fix a rank
`w : ℕ → ℕ` on the transitions `lo, …, hi - 1` (transition `v` is between the levels `v` and
`v + 1`).

* `VZ c lo hi E z`: `z` is a pattern for `E`: the color `m` is present on exactly `|cls m|`
  levels.
* `Stable c w lo hi E z`: for all levels `s < t` with `z s ≠ z t`, and `τ` a `w`-maximum of the
  transitions `s, …, t - 1`, every element of the class `z s` placed above `τ` is larger than every
  element of the class `z t` placed at `τ` or below. Equivalently, exchanging the missing colors of
  the levels `s` and `t` does not produce a pattern whose dominant term is larger, in the analysis
  of the Tverberg system of Pór (arXiv:1805.07197, Lemma 6.2).

Main result: a stable pattern is unique (`stable_unique`). The proof cuts at a `w`-maximum `τ₀`:
a stable pattern restricts to stable patterns of the elements placed at or below `τ₀`
(`stable_bot`) and above `τ₀` (`stable_top`), and the numbers of elements of each class above the
cut are determined (`eq_of_splitStable`). This is the uniqueness part of Pór's Lemmas 6.3
and 7.1, for an arbitrary order of the transitions.
-/

noncomputable section

open Finset

namespace TopComb

namespace LevelGreedy

/-! ### The `k` largest elements -/

theorem mem_upper {k : ℕ} {A : Finset ℕ} {i : ℕ} : i ∈ upper k A ↔ i ∈ A ∧ abv A i < k :=
  mem_filter

theorem mem_upper_of_lt {k : ℕ} {A : Finset ℕ} {i j : ℕ} (hi : i ∈ upper k A) (hj : j ∈ A)
    (hij : i < j) : j ∈ upper k A :=
  mem_upper.2 ⟨hj, (abv_lt_abv hij hj).trans (mem_upper.1 hi).2⟩

theorem abv_upper {k : ℕ} {A : Finset ℕ} {i : ℕ} (hi : i ∈ upper k A) :
    abv (upper k A) i = abv A i := by
  unfold abv
  congr 1
  ext j
  simp only [mem_filter]
  constructor
  · rintro ⟨hj, h⟩
    exact ⟨upper_subset _ _ hj, h⟩
  · rintro ⟨hj, h⟩
    exact ⟨mem_upper_of_lt hi hj h, h⟩

theorem upper_upper {k T : ℕ} (h : k ≤ T) (A : Finset ℕ) : upper k (upper T A) = upper k A := by
  ext i
  constructor
  · intro hi
    have hi' := mem_upper.1 hi
    rw [abv_upper hi'.1] at hi'
    exact mem_upper.2 ⟨upper_subset _ _ hi'.1, hi'.2⟩
  · intro hi
    have hi' := mem_upper.1 hi
    have hT : i ∈ upper T A := mem_upper.2 ⟨hi'.1, by omega⟩
    exact mem_upper.2 ⟨hT, by rw [abv_upper hT]; exact hi'.2⟩

theorem abv_sdiff_upper {T : ℕ} {A : Finset ℕ} (hT : T ≤ #A) {i : ℕ} (hi : i ∈ A)
    (hi' : i ∉ upper T A) : abv (A \ upper T A) i + T = abv A i := by
  unfold abv
  have h1 : {j ∈ A \ upper T A | i < j} = {j ∈ A | i < j} \ upper T A := by
    ext j
    simp only [mem_filter, mem_sdiff]
    tauto
  have h2 : upper T A ⊆ {j ∈ A | i < j} := fun j hj =>
    mem_filter.2 ⟨upper_subset _ _ hj, lt_of_mem_upper hi hi' hj⟩
  have h3 := card_sdiff_add_card_eq_card h2
  rw [card_upper hT] at h3
  rw [h1]
  exact h3

theorem upper_sdiff_upper {T : ℕ} {A : Finset ℕ} (hT : T ≤ #A) (k : ℕ) :
    upper k (A \ upper T A) = upper (k + T) A \ upper T A := by
  ext i
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_upper.1 h
    obtain ⟨hi, hi'⟩ := mem_sdiff.1 h1
    have := abv_sdiff_upper hT hi hi'
    exact mem_sdiff.2 ⟨mem_upper.2 ⟨hi, by omega⟩, hi'⟩
  · intro h
    obtain ⟨h1, hi'⟩ := mem_sdiff.1 h
    obtain ⟨hi, h2⟩ := mem_upper.1 h1
    have := abv_sdiff_upper hT hi hi'
    exact mem_upper.2 ⟨mem_sdiff.2 ⟨hi, hi'⟩, by omega⟩

/-- If every element of `Y ⊆ A` is larger than every element of `A ∖ Y`, then `Y` is the set of
the `#Y` largest elements of `A`. -/
theorem upper_eq_of_lt {A Y : Finset ℕ} (hY : Y ⊆ A) (h : ∀ y ∈ Y, ∀ x ∈ A, x ∉ Y → x < y) :
    upper #Y A = Y := by
  ext i
  rw [mem_upper]
  constructor
  · rintro ⟨hi, hab⟩
    by_contra hiY
    have : Y ⊆ {j ∈ A | i < j} := fun y hy => mem_filter.2 ⟨hY hy, h y hy i hi hiY⟩
    have := card_le_card this
    unfold abv at hab
    omega
  · intro hi
    refine ⟨hY hi, ?_⟩
    have : {j ∈ A | i < j} ⊆ Y.erase i := fun j hj => by
      rw [mem_filter] at hj
      refine mem_erase.2 ⟨hj.2.ne', ?_⟩
      by_contra hjY
      exact absurd (h i hi j hj.1 hjY) (not_lt.2 hj.2.le)
    have h1 := card_le_card this
    rw [card_erase_of_mem hi] at h1
    have := card_pos.2 ⟨i, hi⟩
    unfold abv
    omega

theorem exists_mem_upper_notMem {T T' : ℕ} {A : Finset ℕ} (h : T' < T) (hT : T ≤ #A) :
    ∃ a ∈ upper T A, a ∉ upper T' A := by
  by_contra hne
  push Not at hne
  have := card_le_card (show upper T A ⊆ upper T' A from fun a ha => hne a ha)
  rw [card_upper hT, card_upper (by omega)] at this
  omega

/-! ### Counting present levels -/

variable {r : ℕ}

theorem cnt_split (z : ℕ → Fin r) (m : Fin r) {lo τ hi : ℕ} (h1 : lo ≤ τ + 1) (h2 : τ ≤ hi) :
    cnt z hi m lo = cnt z τ m lo + cnt z hi m (τ + 1) := by
  unfold cnt
  have hI : Icc lo hi = Icc lo τ ∪ Icc (τ + 1) hi := by
    ext v
    simp only [mem_union, mem_Icc]
    omega
  rw [hI, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (disjoint_left.2 fun v hv hv' => by
    simp only [mem_Icc] at hv hv'
    omega)

theorem cnt_le (z : ℕ → Fin r) (hi : ℕ) (m : Fin r) (u : ℕ) : cnt z hi m u ≤ hi + 1 - u := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

theorem exists_eq_of_cnt_lt {z : ℕ → Fin r} {hi u : ℕ} {m : Fin r}
    (h : cnt z hi m u < hi + 1 - u) : ∃ v, u ≤ v ∧ v ≤ hi ∧ z v = m := by
  by_contra hne
  push Not at hne
  have : cnt z hi m u = hi + 1 - u := by
    unfold cnt
    rw [filter_true_of_mem fun v hv => ?_, Nat.card_Icc]
    rw [mem_Icc] at hv
    exact hne v hv.1 hv.2
  omega

theorem cnt_self (z : ℕ → Fin r) (lo : ℕ) (m : Fin r) :
    cnt z lo m lo = if z lo = m then 0 else 1 := by
  unfold cnt
  rw [Icc_self, filter_singleton]
  by_cases h : z lo = m <;> simp [h]

theorem sum_cnt (z : ℕ → Fin r) (hi u : ℕ) : ∑ m, cnt z hi m u = (r - 1) * (hi + 1 - u) := by
  unfold cnt
  have h : ∀ m : Fin r, #{v ∈ Icc u hi | z v ≠ m} = ∑ v ∈ Icc u hi, if z v ≠ m then 1 else 0 :=
    fun m => by rw [card_filter]
  rw [sum_congr rfl fun m _ => h m, sum_comm]
  have h2 : ∀ v ∈ Icc u hi, ∑ m : Fin r, (if z v ≠ m then 1 else 0) = r - 1 := fun v _ => by
    rw [← card_filter, filter_ne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [sum_congr rfl h2, sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]

/-! ### Patterns, stability and the cut at a transition -/

variable (c : ℕ → Fin r)

/-- `z` is a pattern of missing colors for `E` on the levels `lo, …, hi`: the color `m` is
present on exactly `|cls m|` of them. -/
def VZ (lo hi : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) : Prop :=
  ∀ m, cnt z hi m lo = #(cls c E m)

/-- The pattern `z` is *stable* for the rank `w` of the transitions: for levels `s < t` with
`z s ≠ z t` and a `w`-maximum `τ` of the transitions `s, …, t - 1`, the elements of the class
`z s` placed above `τ` are larger than the elements of the class `z t` placed at `τ` or below. -/
def Stable (w : ℕ → ℕ) (lo hi : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) : Prop :=
  ∀ s τ t, lo ≤ s → s ≤ τ → τ < t → t ≤ hi → (∀ v, s ≤ v → v < t → w v ≤ w τ) → z s ≠ z t →
    ∀ a ∈ upper (cnt z hi (z s) (τ + 1)) (cls c E (z s)), ∀ b ∈ cls c E (z t),
      b ∉ upper (cnt z hi (z t) (τ + 1)) (cls c E (z t)) → b < a

/-- The elements of `E` placed above the transition `τ`. -/
def topSet (hi τ : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) : Finset ℕ :=
  {i ∈ E | i ∈ upper (cnt z hi (c i) (τ + 1)) (cls c E (c i))}

/-- The elements of `E` placed at the transition `τ` or below. -/
def botSet (hi τ : ℕ) (E : Finset ℕ) (z : ℕ → Fin r) : Finset ℕ :=
  {i ∈ E | i ∉ upper (cnt z hi (c i) (τ + 1)) (cls c E (c i))}

/-- The numbers `T γ` of elements of the classes above a cut, with `nb` levels below and `nt`
levels above, are *stable*: if the class `α` misses a level below and the class `β` misses a level
above, the top part of `α` lies above the bottom part of `β`. -/
def SplitStable (E : Finset ℕ) (nb nt : ℕ) (T : Fin r → ℕ) : Prop :=
  ∀ α β, #(cls c E α) - T α < nb → T β < nt → ∀ a ∈ upper (T α) (cls c E α),
    ∀ b ∈ cls c E β, b ∉ upper (T β) (cls c E β) → b < a

variable {c}

theorem cls_topSet {hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (m : Fin r) :
    cls c (topSet c hi τ E z) m = upper (cnt z hi m (τ + 1)) (cls c E m) := by
  ext i
  simp only [mem_cls, topSet, mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, rfl⟩
    exact h
  · intro h
    have h' := mem_cls.1 (upper_subset _ _ h)
    refine ⟨⟨h'.1, ?_⟩, h'.2⟩
    rw [h'.2]
    exact h

theorem cls_botSet {hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (m : Fin r) :
    cls c (botSet c hi τ E z) m = cls c E m \ upper (cnt z hi m (τ + 1)) (cls c E m) := by
  ext i
  simp only [mem_cls, botSet, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hi, h⟩, rfl⟩
    exact ⟨⟨hi, rfl⟩, h⟩
  · rintro ⟨⟨hi, rfl⟩, h⟩
    exact ⟨⟨hi, h⟩, rfl⟩

theorem cnt_le_card {lo hi : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    {u : ℕ} (hu : lo ≤ u) (m : Fin r) : cnt z hi m u ≤ #(cls c E m) := by
  rw [← hV m]
  exact cnt_anti z hi m hu

theorem vz_top {lo hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    (hτ : lo ≤ τ + 1) : VZ c (τ + 1) hi (topSet c hi τ E z) z := fun m => by
  rw [cls_topSet, card_upper (cnt_le_card hV hτ m)]

theorem vz_bot {lo hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    (hτ : lo ≤ τ + 1) (hτ' : τ ≤ hi) : VZ c lo τ (botSet c hi τ E z) z := fun m => by
  rw [cls_botSet]
  have h1 := card_sdiff_add_card_eq_card (upper_subset (cnt z hi m (τ + 1)) (cls c E m))
  rw [card_upper (cnt_le_card hV hτ m)] at h1
  have h2 := cnt_split z m hτ hτ'
  have h3 := hV m
  omega

/-- A stable pattern restricts to a stable pattern of the elements placed above a transition. -/
theorem stable_top {w : ℕ → ℕ} {lo hi τ₀ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r}
    (hS : Stable c w lo hi E z) (hlo : lo ≤ τ₀ + 1) :
    Stable c w (τ₀ + 1) hi (topSet c hi τ₀ E z) z := by
  intro s τ t hs hsτ hτt hth hmax hne a ha b hb hb'
  rw [cls_topSet] at ha hb hb'
  rw [upper_upper (cnt_anti z hi _ (by omega))] at ha hb'
  exact hS s τ t (by omega) hsτ hτt hth hmax hne a ha b (upper_subset _ _ hb) hb'

/-- A stable pattern restricts to a stable pattern of the elements placed at a transition or
below. -/
theorem stable_bot {w : ℕ → ℕ} {lo hi τ₀ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r}
    (hS : Stable c w lo hi E z) (hV : VZ c lo hi E z) (hlo : lo ≤ τ₀ + 1) (hhi : τ₀ ≤ hi) :
    Stable c w lo τ₀ (botSet c hi τ₀ E z) z := by
  intro s τ t hs hsτ hτt htτ hmax hne a ha b hb hb'
  rw [cls_botSet] at ha hb hb'
  rw [upper_sdiff_upper (cnt_le_card hV hlo _)] at ha hb'
  rw [mem_sdiff] at ha hb
  rw [mem_sdiff, not_and, not_not] at hb'
  rw [← cnt_split z _ (lo := τ + 1) (τ := τ₀) (by omega) hhi] at ha hb'
  refine hS s τ t hs hsτ hτt (by omega) hmax hne a ha.1 b hb.1 fun h => hb.2 (hb' h)

/-- A stable pattern gives stable numbers of elements above a `w`-maximal transition. -/
theorem splitStable_of_stable {w : ℕ → ℕ} {lo hi τ₀ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r}
    (hS : Stable c w lo hi E z) (hV : VZ c lo hi E z) (hlo : lo ≤ τ₀) (hhi : τ₀ < hi)
    (hmax : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀) :
    SplitStable c E (τ₀ + 1 - lo) (hi - τ₀) (fun γ => cnt z hi γ (τ₀ + 1)) := by
  intro α β hα hβ a ha b hb hb'
  dsimp only at hα hβ ha hb'
  by_cases hαβ : α = β
  · subst hαβ
    exact lt_of_mem_upper hb hb' ha
  have h1 := cnt_split z α (lo := lo) (by omega) hhi.le
  rw [hV α] at h1
  obtain ⟨s, hs1, hs2, hs⟩ := exists_eq_of_cnt_lt (z := z) (hi := τ₀) (u := lo) (m := α)
    (by omega)
  obtain ⟨t, ht1, ht2, ht⟩ := exists_eq_of_cnt_lt (z := z) (hi := hi) (u := τ₀ + 1) (m := β)
    (by omega)
  subst hs ht
  exact hS s τ₀ t hs1 hs2 (by omega) ht2 (fun v hv hv' => hmax v (by omega) (by omega)) hαβ a ha
    b hb hb'

/-- **Uniqueness of a stable split.** Two stable families of numbers above a cut, with the same
total, agree. -/
theorem eq_of_splitStable {E : Finset ℕ} {nb nt : ℕ} {T T' : Fin r → ℕ}
    (h : SplitStable c E nb nt T) (h' : SplitStable c E nb nt T')
    (hT : ∀ γ, T γ ≤ #(cls c E γ)) (hT' : ∀ γ, T' γ ≤ #(cls c E γ))
    (hTt : ∀ γ, T γ ≤ nt) (hTt' : ∀ γ, T' γ ≤ nt)
    (hTb : ∀ γ, #(cls c E γ) - T γ ≤ nb) (hTb' : ∀ γ, #(cls c E γ) - T' γ ≤ nb)
    (hsum : ∑ γ, T γ = ∑ γ, T' γ) : T = T' := by
  have key : ∀ (T T' : Fin r → ℕ), (∑ γ, T γ = ∑ γ, T' γ) → T ≠ T' → ∃ α, T' α < T α := by
    intro T T' hs hne
    by_contra hc
    push Not at hc
    exact hne (funext fun γ => (sum_eq_sum_iff_of_le fun γ _ => hc γ).1 hs γ (mem_univ _))
  by_contra hne
  obtain ⟨α, hα⟩ := key T T' hsum hne
  obtain ⟨β, hβ⟩ := key T' T hsum.symm (Ne.symm hne)
  obtain ⟨a, ha, ha'⟩ := exists_mem_upper_notMem hα (hT α)
  obtain ⟨b, hb, hb'⟩ := exists_mem_upper_notMem hβ (hT' β)
  have h1 := h α β (by have := hTb' α; have := hT α; omega) (by have := hTt' β; omega) a ha b
    (upper_subset _ _ hb) hb'
  have h2 := h' β α (by have := hTb β; have := hT' β; omega) (by have := hTt α; omega) b hb a
    (upper_subset _ _ ha) ha'
  omega

theorem topSet_congr {hi τ : ℕ} {E : Finset ℕ} {z z' : ℕ → Fin r}
    (h : ∀ γ, cnt z hi γ (τ + 1) = cnt z' hi γ (τ + 1)) :
    topSet c hi τ E z = topSet c hi τ E z' := by
  unfold topSet
  simp only [h]

theorem botSet_congr {hi τ : ℕ} {E : Finset ℕ} {z z' : ℕ → Fin r}
    (h : ∀ γ, cnt z hi γ (τ + 1) = cnt z' hi γ (τ + 1)) :
    botSet c hi τ E z = botSet c hi τ E z' := by
  unfold botSet
  simp only [h]

/-- The numbers of elements above a `w`-maximal transition are the same for any two stable
patterns. -/
theorem cnt_eq_of_stable {w : ℕ → ℕ} {lo hi τ₀ : ℕ} {E : Finset ℕ} {z z' : ℕ → Fin r}
    (hV : VZ c lo hi E z) (hS : Stable c w lo hi E z) (hV' : VZ c lo hi E z')
    (hS' : Stable c w lo hi E z') (hlo : lo ≤ τ₀) (hhi : τ₀ < hi)
    (hmax : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀) (γ : Fin r) :
    cnt z hi γ (τ₀ + 1) = cnt z' hi γ (τ₀ + 1) := by
  have hb : ∀ (z : ℕ → Fin r), VZ c lo hi E z → ∀ γ,
      #(cls c E γ) - cnt z hi γ (τ₀ + 1) ≤ τ₀ + 1 - lo := fun z hV γ => by
    have h1 := cnt_split z γ (lo := lo) (by omega) hhi.le
    have h2 := cnt_le z τ₀ γ lo
    rw [hV γ] at h1
    omega
  have ht : ∀ (z : ℕ → Fin r) γ, cnt z hi γ (τ₀ + 1) ≤ hi - τ₀ := fun z γ => by
    have := cnt_le z hi γ (τ₀ + 1)
    omega
  have := eq_of_splitStable (splitStable_of_stable hS hV hlo hhi hmax)
    (splitStable_of_stable hS' hV' hlo hhi hmax) (fun γ => cnt_le_card hV (by omega) γ)
    (fun γ => cnt_le_card hV' (by omega) γ) (ht z) (ht z') (hb z hV) (hb z' hV')
    (by rw [sum_cnt, sum_cnt])
  exact congrFun this γ

/-- **Uniqueness of the stable pattern**: the uniqueness part of Pór's Lemmas 6.3 and 7.1
(arXiv:1805.07197). -/
theorem stable_unique (w : ℕ → ℕ) : ∀ (k lo hi : ℕ), hi = lo + k → ∀ (E : Finset ℕ)
    (z z' : ℕ → Fin r), VZ c lo hi E z → Stable c w lo hi E z → VZ c lo hi E z' →
      Stable c w lo hi E z' → ∀ v, lo ≤ v → v ≤ hi → z v = z' v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro lo hi hk E z z' hV hS hV' hS' v hv1 hv2
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain rfl : hi = lo := by omega
    obtain rfl : v = hi := by omega
    have h1 := hV (z v)
    have h2 := hV' (z v)
    rw [cnt_self, ite_eq_left rfl] at h1
    rw [cnt_self, ← h1] at h2
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h2
    omega
  obtain ⟨τ₀, hτ₀, hmax⟩ := exists_max_image (Ico lo hi) w ⟨lo, mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  rw [mem_Ico] at hτ₀
  have hmax' : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀ := fun v h1 h2 => hmax v (mem_Ico.2 ⟨h1, h2⟩)
  have hT := cnt_eq_of_stable hV hS hV' hS' hτ₀.1 hτ₀.2 hmax'
  rcases Nat.lt_or_ge τ₀ v with hv | hv
  · have := ih (hi - (τ₀ + 1)) (by omega) (τ₀ + 1) hi (by omega) (topSet c hi τ₀ E z) z z'
      (vz_top hV (by omega)) (stable_top hS (by omega))
      (by rw [topSet_congr hT]; exact vz_top hV' (by omega))
      (by rw [topSet_congr hT]; exact stable_top hS' (by omega)) v hv hv2
    exact this
  · exact ih (τ₀ - lo) (by omega) lo τ₀ (by omega) (botSet c hi τ₀ E z) z z'
      (vz_bot hV (by omega) hτ₀.2.le) (stable_bot hS hV (by omega) hτ₀.2.le)
      (by rw [botSet_congr hT]; exact vz_bot hV' (by omega) hτ₀.2.le)
      (by rw [botSet_congr hT]; exact stable_bot hS' hV' (by omega) hτ₀.2.le) v hv1 hv

end LevelGreedy

end TopComb
