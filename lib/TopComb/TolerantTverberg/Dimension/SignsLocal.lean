module

public import TopComb.TolerantTverberg.Dimension.SignsEvents
public import TopComb.Probability.LocalLemma

/-!
# Proposition B.5 from the local lemma

The variables `z_U` are independent with distribution `Bin(2b, 1/2) - b`. For every family `C` of
type (B.3) there are two bad events: `|X_C| > T` for the sum `X_C` of the shared terms, and
`|X_C| ≤ T` while no outside vertex gives intersection number `0`. `exists_signs_of_bounds`
reduces Proposition B.5 to four estimates for the parameters `b` and `T`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset TopComb

open scoped Nat

namespace TopComb.TolerantTverberg.Dimension

variable {r N s b : ℕ} {C : Fin r → Finset (Fin (N + 1))} {i₀ : Fin r} {v : Fin (N + 1)}

/-- The vertices outside the parts of `C`. -/
def outside (C : Fin r → Finset (Fin (N + 1))) : Finset (Fin (N + 1)) := {v | ∀ i, v ∉ C i}

theorem mem_outside : v ∈ outside C ↔ ∀ i, v ∉ C i := by simp [outside]

/-- A family of type (B.3) has `D = r (s + 1) - 1` vertices. -/
theorem card_outside (hC : IsShort s C i₀) : #(outside C) = N + 1 - (r * (s + 1) - 1) := by
  have h1 : outside C = (univ.biUnion C)ᶜ := by ext; simp [outside]
  have hr : 1 ≤ r := i₀.pos
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  rw [h1, card_compl, Fintype.card_fin, card_biUnion fun i _ j _ hij => hC.1 hij,
    ← add_sum_erase _ _ (mem_univ i₀), hC.2.1,
    sum_congr rfl fun i hi => hC.2.2 i (ne_of_mem_erase hi), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel]
  congr 1
  rw [add_mul]
  omega

theorem shSum_congr (ε : (Fin r → Finset (Fin (N + 1))) → ℤ)
    {z z' : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool}
    (h : ∀ U ∈ shVars C i₀, z U = z' U) : shSum ε C i₀ z = shSum ε C i₀ z' :=
  sum_congr rfl fun w hw => by rw [h _ (mem_image_of_mem _ hw)]

theorem outSum_congr (ε : (Fin r → Finset (Fin (N + 1))) → ℤ)
    {z z' : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool}
    (h : ∀ U ∈ outVars C i₀ v, z U = z' U) : outSum ε C i₀ v z = outSum ε C i₀ v z' :=
  sum_congr rfl fun w hw => by rw [h _ (mem_image_of_mem _ hw)]

/-- The probability that the extension by `v` has intersection number `0`, given the variables
that are not in `outVars`. -/
theorem le_card_updateOn {ε : (Fin r → Finset (Fin (N + 1))) → ℤ} (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hs : 1 ≤ s) (hC : IsShort s C i₀) (hv : ∀ i, v ∉ C i) {T : ℕ} {p : ℝ}
    (hT : T + (s + 1) ^ (r - 1) ≤ b * (s * (s + 1) ^ (r - 1)))
    (hp : ∀ a : ℤ, |a| ≤ (T + (s + 1) ^ (r - 1) : ℕ) → p * 4 ^ (b * (s * (s + 1) ^ (r - 1))) ≤
      (2 * (b * (s * (s + 1) ^ (r - 1)))).choose
        ((b * (s * (s + 1) ^ (r - 1)) : ℕ) + a).toNat)
    {c : ℤ} (hc : |c| ≤ (s + 1) ^ (r - 1)) (z : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool)
    (hz : |shSum ε C i₀ z| ≤ T) :
    p * Fintype.card (Fin (2 * b) → Bool) ^ #(outVars C i₀ v) ≤
      #{y : outVars C i₀ v → Fin (2 * b) → Bool |
        c + (outSum ε C i₀ v (updateOn (outVars C i₀ v) z y) +
          posSign (extend C i₀ v i₀) v * shSum ε C i₀ (updateOn (outVars C i₀ v) z y)) = 0} := by
  classical
  obtain ⟨σ, hσ, hsum⟩ := exists_sign_image (Fintype.piFinset C)
    (fun w => univ.image (facets (extend C i₀ v) w)) (injOn_outVars hs hC hv)
    (fun w => facetSign (extend C i₀ v) w * ε (facets (extend C i₀ v) w)) fun w _ => by
      rcases facetSign_eq_one_or (extend C i₀ v) w with h | h <;>
        rcases hε (facets (extend C i₀ v) w) with h' | h' <;> simp [h, h']
  change ∀ i ∈ outVars C i₀ v, _ at hσ
  set t : ℤ := -(c + posSign (extend C i₀ v i₀) v * shSum ε C i₀ z) with ht
  have hta : |t| ≤ (T + (s + 1) ^ (r - 1) : ℕ) := by
    rw [ht, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have h1 : |posSign (extend C i₀ v i₀) v * shSum ε C i₀ z| = |shSum ε C i₀ z| := by
      rcases posSign_eq_one_or (extend C i₀ v i₀) v with h | h <;> simp [h]
    rw [h1]
    push_cast
    linarith
  have hcard := card_outVars hs hC hv
  have h1 : ∀ y : outVars C i₀ v → Fin (2 * b) → Bool,
      (c + (outSum ε C i₀ v (updateOn (outVars C i₀ v) z y) +
        posSign (extend C i₀ v i₀) v * shSum ε C i₀ (updateOn (outVars C i₀ v) z y)) = 0 ↔
      ∑ i ∈ outVars C i₀ v, σ i * coinVal (updateOn (outVars C i₀ v) z y i) = t) := by
    intro y
    have h2 : shSum ε C i₀ (updateOn (outVars C i₀ v) z y) = shSum ε C i₀ z :=
      shSum_congr ε fun U hU =>
        updateOn_of_notMem (disjoint_left.1 (disjoint_shVars_outVars hv) hU)
    have h3 : outSum ε C i₀ v (updateOn (outVars C i₀ v) z y) =
        ∑ i ∈ outVars C i₀ v, σ i * coinVal (updateOn (outVars C i₀ v) z y i) :=
      hsum fun i => coinVal (updateOn (outVars C i₀ v) z y i)
    rw [h2, h3, ht]
    constructor <;> intro h <;> linarith
  rw [filter_congr fun y _ => h1 y, card_updateOn_sum_eq _ σ hσ z t (by
    rw [hcard]
    have := (abs_le.1 hta).1
    have h4 : ((T + (s + 1) ^ (r - 1) : ℕ) : ℤ) ≤ (b * (s * (s + 1) ^ (r - 1)) : ℕ) := by
      exact_mod_cast hT
    linarith), hcard]
  refine le_of_eq_of_le ?_ (hp t hta)
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  congr 1
  ring

/-- **Proposition B.5 of arXiv:2612.30206 from four estimates.** Let `ℓ = s (s + 1)^{r - 1}`,
`h = (s + 1)^{r - 1}`, `n = N + 1`. Suppose that
* a centered binomial variable `Bin(2 b ℓ, 1/2) - b ℓ` takes every value `a`, `|a| ≤ T + h`, with
  probability at least `p`;
* a signed sum of `h` variables `Bin(2b, 1/2) - b` exceeds `T` in absolute value with probability at
  most `β`;
* `(1 - p) ^ (n - D) ≤ q` for `D = r (s + 1) - 1`;
* the bounds `β` and `q` for the events with a common variable satisfy the condition of the local
  lemma. -/
theorem exists_signs_of_bounds {T : ℕ} {β p q : ℝ} (hs : 1 ≤ s) (hn : r * (s + 1) ≤ N + 1)
    (hT : T + (s + 1) ^ (r - 1) ≤ b * (s * (s + 1) ^ (r - 1))) (hp1 : p ≤ 1)
    (hp : ∀ a : ℤ, |a| ≤ (T + (s + 1) ^ (r - 1) : ℕ) → p * 4 ^ (b * (s * (s + 1) ^ (r - 1))) ≤
      (2 * (b * (s * (s + 1) ^ (r - 1)))).choose
        ((b * (s * (s + 1) ^ (r - 1)) : ℕ) + a).toNat)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hβ : ∀ (Y : Finset (Finset (Finset (Fin (N + 1))))) (σ : Finset (Finset (Fin (N + 1))) → ℤ),
      (∀ i ∈ Y, σ i = 1 ∨ σ i = -1) → #Y = (s + 1) ^ (r - 1) →
      (#{z : Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool |
        (T : ℤ) < |∑ i ∈ Y, σ i * coinVal (z i)|} : ℝ) ≤
      β * Fintype.card (Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool))
    (hq : (1 - p) ^ (N + 1 - (r * (s + 1) - 1)) ≤ q) (hq1 : q < 1 / 2)
    (hsum : ((N + 1 : ℕ) * (s * (s + 1) ^ (r - 1) : ℕ) : ℝ) *
      ((r * (r ! * (N + 1) ^ (r - 1)) : ℕ) * β +
        ((r * (r ! * (N + 1) ^ (r - 1)) : ℕ) + (r * (r ! * ((N + 1) ^ r * s)) : ℕ)) * q) ≤ 1 / 4)
    {c₀ : (Fin r → Finset (Fin (N + 1))) → ℤ}
    (hc₀ : ∀ A, IsTuple (s + 1) A → |c₀ A| ≤ (s + 1) ^ (r - 1))
    {ε : (Fin r → Finset (Fin (N + 1))) → ℤ} (hε : ∀ U, ε U = 1 ∨ ε U = -1) :
    ∃ z : Finset (Finset (Fin (N + 1))) → ℤ,
      ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r), IsShort s C i₀ →
        ∃ v, (∀ i, v ∉ C i) ∧ c₀ (extend C i₀ v) +
          ∑ w ∈ Fintype.piFinset (extend C i₀ v), facetSign (extend C i₀ v) w *
            (ε (facets (extend C i₀ v) w) *
              z (univ.image (facets (extend C i₀ v) w))) = 0 := by
  classical
  have hq0 : 0 ≤ q := (pow_nonneg (sub_nonneg.2 hp1) _).trans hq
  -- the extension by `v` has intersection number `0`
  let good : Fin r × (Fin r → Finset (Fin (N + 1))) → Fin (N + 1) →
      (Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool) → Prop := fun c v z =>
    c₀ (extend c.2 c.1 v) + (outSum ε c.2 c.1 v z +
      posSign (extend c.2 c.1 v c.1) v * shSum ε c.2 c.1 z) = 0
  -- the two bad events of a family
  let bad : Bool × Fin r × (Fin r → Finset (Fin (N + 1))) →
      (Finset (Finset (Fin (N + 1))) → Fin (2 * b) → Bool) → Prop := fun j z =>
    if j.1 = true then (T : ℤ) < |shSum ε j.2.2 j.2.1 z|
    else |shSum ε j.2.2 j.2.1 z| ≤ T ∧ ∀ v ∈ outside j.2.2, ¬ good j.2 v z
  let S : Bool × Fin r × (Fin r → Finset (Fin (N + 1))) →
      Finset (Finset (Finset (Fin (N + 1)))) := fun j =>
    if j.1 = true then shVars j.2.2 j.2.1
    else shVars j.2.2 j.2.1 ∪ (outside j.2.2).biUnion fun v => outVars j.2.2 j.2.1 v
  let P : Bool × Fin r × (Fin r → Finset (Fin (N + 1))) → ℝ := fun j => if j.1 = true then β else q
  let F : Finset (Bool × Fin r × (Fin r → Finset (Fin (N + 1)))) := {j | IsShort s j.2.2 j.2.1}
  have hF : ∀ j ∈ F, IsShort s j.2.2 j.2.1 := fun j hj => (mem_filter.1 hj).2
  -- a family has an outside vertex
  have hr : ∀ i₀ : Fin r, 1 ≤ r * (s + 1) := fun i₀ => Nat.mul_pos i₀.pos (Nat.succ_pos s)
  have hout : ∀ (C : Fin r → Finset (Fin (N + 1))) (i₀ : Fin r), IsShort s C i₀ →
      ∃ v, ∀ i, v ∉ C i := by
    intro C i₀ hC
    have h1 := card_outside hC
    have h2 := hr i₀
    obtain ⟨v, hv⟩ : (outside C).Nonempty := card_pos.1 (by omega)
    exact ⟨v, mem_outside.1 hv⟩
  have key := LocalLemma.exists_forall_not_of_card_mul_le (F := F) bad S ?_ P
    (fun j _ => by simp only [P]; split_ifs <;> assumption)
    (fun j _ => by simp only [P]; split_ifs <;> assumption) ?_
    ((N + 1 : ℕ) * (s * (s + 1) ^ (r - 1) : ℕ) : ℝ) ?_ ?_
  · obtain ⟨z, hz⟩ := key
    refine ⟨fun U => coinVal (z U), fun C i₀ hC => ?_⟩
    have h1 : ¬ (T : ℤ) < |shSum ε C i₀ z| := by
      simpa [bad] using hz (true, i₀, C) (mem_filter.2 ⟨mem_univ _, hC⟩)
    have h2 := hz (false, i₀, C) (mem_filter.2 ⟨mem_univ _, hC⟩)
    simp only [bad, Bool.false_eq_true, ite_false, not_and, not_forall, not_not] at h2
    obtain ⟨v, hv, hg⟩ := h2 (not_lt.1 h1)
    have hv := mem_outside.1 hv
    refine ⟨v, hv, ?_⟩
    rw [sum_extend_eq ε (hv i₀) z]
    exact hg
  · -- the variables of an event
    rintro ⟨a, i₀, C⟩ hj z z' h
    cases a with
    | true =>
      simp only [S, ite_true] at h
      simp only [bad, ite_true]
      rw [shSum_congr ε fun U hU => h U hU]
    | false =>
      simp only [S, Bool.false_eq_true, ite_false] at h
      simp only [bad, Bool.false_eq_true, ite_false, good]
      rw [shSum_congr ε fun U hU => h U (mem_union_left _ hU)]
      refine congrArg _ (propext (forall₂_congr fun v hv => ?_))
      rw [outSum_congr ε fun U hU => h U (mem_union_right _ (mem_biUnion.2 ⟨v, hv, hU⟩))]
  · -- the probabilities of the events
    rintro ⟨a, i₀, C⟩ hj
    have hC := hF _ hj
    dsimp only at hC
    cases a with
    | true =>
      obtain ⟨v, hv⟩ := hout C i₀ hC
      obtain ⟨σ, hσ, hsum⟩ := exists_sign_image (shIdx C i₀)
        (fun w => univ.image (shFacets C i₀ w)) (injOn_shVars hs hC hv) (shSign ε C i₀)
        fun w _ => shSign_eq_one_or hε w
      have h1 := hβ (shVars C i₀) σ hσ (card_shVars hs hC hv)
      simp only [bad, P, ite_true]
      refine le_of_eq_of_le ?_ h1
      congr 2
      refine filter_congr fun z _ => ?_
      rw [shSum, hsum fun U => coinVal (z U)]
      rfl
    | false =>
      have h1 := card_forall_not_good_le (T := Fin (2 * b) → Bool)
        (fun v z => (T : ℤ) < |shSum ε C i₀ z| ∨ good (i₀, C) v z)
        (fun v => outVars C i₀ v) p hp1 (outside C) (fun v hv z => ?_)
        fun v hv v' hv' hvv' z z' h => ?_
      · simp only [bad, P, Bool.false_eq_true, ite_false]
        refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
        · refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
          obtain ⟨h2, h3⟩ := (mem_filter.1 hz).2
          simp only [mem_filter, mem_univ, true_and]
          exact fun v hv => not_or.2 ⟨not_lt.2 h2, h3 v hv⟩
        · rw [card_outside hC]
          exact hq
      · have hv := mem_outside.1 hv
        by_cases hz : |shSum ε C i₀ z| ≤ T
        · refine (le_card_updateOn hε hs hC hv hT hp
            (hc₀ _ (isTuple_update_insert hC.1 hC.2.1 hC.2.2 hv)) z hz).trans ?_
          refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
          rw [mem_filter] at hy ⊢
          exact ⟨mem_univ _, Or.inr hy.2⟩
        · rw [filter_eq_self.2 fun y _ => Or.inl ?_]
          · rw [card_univ, Fintype.card_fun (α := outVars C i₀ v), Fintype.card_coe, Nat.cast_pow]
            exact mul_le_of_le_one_left (by positivity) hp1
          · rw [shSum_congr ε fun U hU =>
              updateOn_of_notMem (disjoint_left.1 (disjoint_shVars_outVars hv) hU)]
            exact not_le.1 hz
      · have hv := mem_outside.1 hv
        have h2 : shSum ε C i₀ z' = shSum ε C i₀ z := shSum_congr ε fun U hU =>
          h U (disjoint_left.1 (disjoint_shVars_outVars hv) hU)
        have h3 : outSum ε C i₀ v' z' = outSum ε C i₀ v' z := outSum_congr ε fun U hU =>
          h U (disjoint_right.1 (disjoint_outVars hv hvv') hU)
        simp only [good, h2, h3]
        exact id
  · -- the number of variables of an event
    rintro ⟨a, i₀, C⟩ hj
    have hC := hF _ hj
    dsimp only at hC
    obtain ⟨v, hv⟩ := hout C i₀ hC
    have h1 : #(S (a, i₀, C)) ≤
        #(shVars C i₀ ∪ (outside C).biUnion fun v => outVars C i₀ v) := by
      cases a with
      | true => simpa [S] using card_le_card subset_union_left
      | false => simp [S]
    have h2 : #((outside C).biUnion fun v => outVars C i₀ v) ≤ N * (s * (s + 1) ^ (r - 1)) := by
      refine (card_biUnion_le.trans (sum_le_card_nsmul _ _ (s * (s + 1) ^ (r - 1)) fun v hv =>
        (card_outVars hs hC (mem_outside.1 hv)).le)).trans ?_
      rw [smul_eq_mul, card_outside hC]
      refine Nat.mul_le_mul_right _ ?_
      have : 1 * (1 + 1) ≤ r * (s + 1) := Nat.mul_le_mul i₀.pos (by omega)
      omega
    have h3 : #(S (a, i₀, C)) ≤ (N + 1) * (s * (s + 1) ^ (r - 1)) := by
      refine h1.trans ((card_union_le _ _).trans ?_)
      rw [card_shVars hs hC hv, add_mul, one_mul, add_comm]
      exact add_le_add h2 (Nat.le_mul_of_pos_left _ hs)
    exact_mod_cast h3
  · -- the events with a given variable
    intro U
    have h1 : ∑ j ∈ F with U ∈ S j, P j =
        #{c : Fin r × (Fin r → Finset (Fin (N + 1))) | IsShort s c.2 c.1 ∧ U ∈ shVars c.2 c.1} * β +
        #{c : Fin r × (Fin r → Finset (Fin (N + 1))) | IsShort s c.2 c.1 ∧
          U ∈ shVars c.2 c.1 ∪ (outside c.2).biUnion fun v => outVars c.2 c.1 v} * q := by
      rw [filter_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [S, P, ite_true, Bool.false_eq_true, ite_false]
      rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h2 : #{c : Fin r × (Fin r → Finset (Fin (N + 1))) | IsShort s c.2 c.1 ∧
          U ∈ shVars c.2 c.1 ∪ (outside c.2).biUnion fun v => outVars c.2 c.1 v} ≤
        r * (r ! * (N + 1) ^ (r - 1)) + r * (r ! * ((N + 1) ^ r * s)) := by
      refine le_trans (card_le_card fun c hc => ?_) ((card_union_le _ _).trans
        (add_le_add (card_filter_mem_shVars_le hs hn U) (card_filter_mem_outVars_le hs U)))
      obtain ⟨hC, h⟩ := (mem_filter.1 hc).2
      rw [mem_union, mem_filter, mem_filter]
      rcases mem_union.1 h with h | h
      · exact Or.inl ⟨mem_univ _, hC, h⟩
      · obtain ⟨v, hv, hU⟩ := mem_biUnion.1 h
        exact Or.inr ⟨mem_univ _, hC, v, mem_outside.1 hv, hU⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsum
    rw [h1]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hβ0) (mul_le_mul_of_nonneg_right ?_ hq0)
    · exact_mod_cast card_filter_mem_shVars_le hs hn U
    · exact_mod_cast h2

end TopComb.TolerantTverberg.Dimension
