module

public import TopComb.CrossIndexG.UnionMaps
public import TopComb.CrossIndexG.Bounds
public import TopComb.CrossIndexG.ExamplePG
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The cross-index of a union

arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of
the cross-index*), Section 3.2 and 3.3: Lemma 3.11, Theorem 1.4, Definition 3.13 (`μ(G)`),
Theorems 3.14 and 3.15, Example 3.17.

`P` is a `G`-poset covered by two `G`-invariant subposets `A, B : SubMulAction G P`
(`∀ p, p ∈ A ∨ p ∈ B`). The inequalities are stated in the shifted form `WithBot.succ (xind …)`
(that is `xind + 1`, with `0` for the empty poset), which also covers empty parts and infinite
cross-indices, and in the printed form for nonempty parts.

* `succ_xind_le_of_downClosed`, `xind_le_of_downClosed` (**Lemma 3.11**): if `A` is downward closed,
  `xind P ≤ xind A + xind B + 1`.
* `succ_xind_union_le`, `xind_union_le` (**Theorem 1.4 (a)**): `xind P ≤ xind A + 2 (xind B + 1)`.
  It holds for every group; the printed hypothesis `|G| ≥ 3` is not needed.
* `succ_xind_union_le_of_card_two`, `xind_union_le_of_card_two` (**Theorem 1.4 (b)**): for
  `Nat.card G = 2`, `xind P ≤ xind A + xind B + 1`.
* `mu G` (**Definition 3.13**): the supremum of `xind P` over `G`-posets `P = A ∪ B` with
  `xind A = xind B = 0`; `mu_le_two` (**Theorem 3.14**), `mu_eq_one` (**Theorem 3.15**,
  `μ(ℤ/2) = 1`, for every group of order two).
* `xind_Qn_lower_upper` (**Example 3.17**): `Q_n G = Q_m G ∪ Q_{n-m-1} G` attains (b).

The case `xind B = 0` is `isXMap_union_zero` (resp. `isXMap_union_zero_of_order_two`) of
`TopComb.CrossIndexG.UnionMaps`; the general case peels off the levels of `B` as in the paper.
-/

@[expose] public section

namespace TopComb.CrossIndexG

open TopComb.Z2

/-! ### Arithmetic in `WithBot ℕ∞` -/

section Arith

/-- Finite bounds `c ≤ m + k (n + 1)` and the empty-part bounds give the shifted inequality
`succ c ≤ succ a + k · succ b` (for `k ≥ 1`). -/
theorem withBotSucc_le_add_mul_of_nat_bounds {a b c : WithBot ℕ∞} {k : ℕ} (hk : 1 ≤ k)
    (ha : a = ⊥ → c ≤ b) (hb : b = ⊥ → c ≤ a)
    (h : ∀ m n : ℕ, a ≤ m → b ≤ n → c ≤ (m + k * (n + 1) : ℕ)) :
    WithBot.succ c ≤ WithBot.succ a + k * WithBot.succ b := by
  cases a using WithBot.recBotCoe with
  | bot =>
    have h1 := WithBot.succ_le_succ (ha rfl)
    have h2 : WithBot.succ b ≤ (k : ℕ∞) * WithBot.succ b :=
      le_mul_of_one_le_left' (by exact_mod_cast hk)
    simpa using h1.trans h2
  | coe a =>
    cases b using WithBot.recBotCoe with
    | bot => simpa using WithBot.succ_le_succ (hb rfl)
    | coe b =>
      induction a using ENat.recTopCoe with
      | top => simp
      | coe m =>
        induction b using ENat.recTopCoe with
        | top =>
          have : (k : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by exact_mod_cast (by omega : k ≠ 0))
          simp [this]
        | coe n =>
          have hs := WithBot.succ_le_succ (h m n le_rfl le_rfl)
          rw [withBotSucc_natCast] at hs
          simp only [WithBot.succ_coe, Order.succ_eq_add_one]
          refine hs.trans_eq ?_
          push_cast
          ring

/-- The printed form of a shifted bound, for nonempty parts. -/
theorem le_add_mul_of_withBotSucc_le {a b c : WithBot ℕ∞} {k : ℕ} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (h : WithBot.succ c ≤ WithBot.succ a + k * WithBot.succ b) : c ≤ a + k * (b + 1) := by
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
  cases c using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe c =>
    simp only [WithBot.succ_coe, Order.succ_eq_add_one] at h
    have h' : c + 1 ≤ (a + k * (b + 1)) + 1 := h.trans_eq (by ring)
    have := (ENat.add_le_add_iff_right ENat.one_ne_top).mp h'
    exact_mod_cast this

end Arith

/-! ### Unions -/

section Union

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
  {A B : SubMulAction G P}

/-- A map on `A ∪ B` is a map on `P` when `A ∪ B` covers `P`. -/
theorem xind_le_of_isXMap_union (hAB : ∀ p, p ∈ A ∨ p ∈ B) {s : P → G} {v : P → ℕ} {n : ℕ}
    (h : IsXMap ((A : Set P) ∪ B) s v n) : xind G P ≤ n :=
  xind_le_iff_isXMap_univ.mpr ⟨s, v, h.subset fun p _ => hAB p⟩

/-- If `A` is empty, `P` is covered by `B`. -/
theorem xind_le_of_xind_eq_bot_left (hAB : ∀ p, p ∈ A ∨ p ∈ B) (hA : xind G A = ⊥) :
    xind G P ≤ xind G B := by
  have : IsEmpty A := xind_eq_bot_iff.mp hA
  rw [← xind_top]
  exact xind_mono_of_le fun p _ => (hAB p).resolve_left fun h => this.false ⟨p, h⟩

/-- If `B` is empty, `P` is covered by `A`. -/
theorem xind_le_of_xind_eq_bot_right (hAB : ∀ p, p ∈ A ∨ p ∈ B) (hB : xind G B = ⊥) :
    xind G P ≤ xind G A :=
  xind_le_of_xind_eq_bot_left (fun p => (hAB p).symm) hB

/-- **Lemma 3.11** of arXiv:2605.12909 (shifted form): if `P = A ∪ B` with `A` downward closed,
then `xind P + 1 ≤ (xind A + 1) + (xind B + 1)`. -/
theorem succ_xind_le_of_downClosed (hAB : ∀ p, p ∈ A ∨ p ∈ B)
    (hdown : ∀ x y : P, y ∈ A → x ≤ y → x ∈ A) :
    WithBot.succ (xind G P) ≤ WithBot.succ (xind G A) + WithBot.succ (xind G B) := by
  refine withBotSucc_le_add_of_nat_bounds (xind_le_of_xind_eq_bot_left hAB)
    (xind_le_of_xind_eq_bot_right hAB) fun m n hm hn => ?_
  obtain ⟨sA, vA, hA⟩ := (xind_le_iff_isXMap A).mp hm
  obtain ⟨sB, vB, hB⟩ := (xind_le_iff_isXMap B).mp hn
  exact xind_le_of_isXMap_union hAB
    (isXMap_union_of_downClosed hA hB fun x _ y hy hxy => hdown x y hy hxy)

/-- **Lemma 3.11** of arXiv:2605.12909: if `P = A ∪ B` with `A` downward closed and `A, B`
nonempty, then `xind P ≤ xind A + xind B + 1`. -/
theorem xind_le_of_downClosed [Nonempty A] [Nonempty B] (hAB : ∀ p, p ∈ A ∨ p ∈ B)
    (hdown : ∀ x y : P, y ∈ A → x ≤ y → x ∈ A) :
    xind G P ≤ xind G A + xind G B + 1 := by
  have := le_add_mul_of_withBotSucc_le (k := 1) xind_ne_bot xind_ne_bot
    (by simpa using succ_xind_le_of_downClosed hAB hdown)
  simpa [add_assoc] using this

variable [CovariantClass G P (· • ·) (· ≤ ·)]

/-- Maps to `Q_n G` on `A` and `Q_m G` on `B` give a map to `Q_{n + 2(m+1)} G` on `A ∪ B`. -/
theorem exists_isXMap_union {sA sB : P → G} {vA vB : P → ℕ} {n m : ℕ}
    (hA : IsXMap (A : Set P) sA vA n) (hB : IsXMap (B : Set P) sB vB m) :
    ∃ (s : P → G) (v : P → ℕ), IsXMap ((A : Set P) ∪ B) s v (n + 2 * (m + 1)) :=
  isXMap_union_of_step 2 (fun _ _ _ _ _ _ _ hA' hB' => ⟨_, _, isXMap_union_zero hA' hB'⟩) hA hB

/-- **Theorem 1.4 (a)** of arXiv:2605.12909 (shifted form): if `P = A ∪ B` for `G`-invariant
`A, B`, then `xind P + 1 ≤ (xind A + 1) + 2 (xind B + 1)`. This holds for every group `G`. -/
theorem succ_xind_union_le (hAB : ∀ p, p ∈ A ∨ p ∈ B) :
    WithBot.succ (xind G P) ≤ WithBot.succ (xind G A) + 2 * WithBot.succ (xind G B) := by
  refine withBotSucc_le_add_mul_of_nat_bounds (k := 2) (by omega)
    (xind_le_of_xind_eq_bot_left hAB) (xind_le_of_xind_eq_bot_right hAB) fun m n hm hn => ?_
  obtain ⟨sA, vA, hA⟩ := (xind_le_iff_isXMap A).mp hm
  obtain ⟨sB, vB, hB⟩ := (xind_le_iff_isXMap B).mp hn
  obtain ⟨s, v, h⟩ := exists_isXMap_union hA hB
  exact xind_le_of_isXMap_union hAB h

/-- **Theorem 1.4 (a)** of arXiv:2605.12909: if `P = A ∪ B` for nonempty `G`-invariant `A, B`,
then `xind P ≤ xind A + 2 (xind B + 1)`. The paper assumes `|G| ≥ 3`; the bound holds for every
group. -/
theorem xind_union_le [Nonempty A] [Nonempty B] (hAB : ∀ p, p ∈ A ∨ p ∈ B) :
    xind G P ≤ xind G A + 2 * (xind G B + 1) :=
  le_add_mul_of_withBotSucc_le (k := 2) xind_ne_bot xind_ne_bot
    (by exact_mod_cast succ_xind_union_le hAB)

/-- In a group of order two, any two distinct elements differ by the non-identity element. -/
theorem exists_mul_of_card_eq_two (hG : Nat.card G = 2) :
    ∃ t : G, ∀ u w : G, u ≠ w → u = w * t := by
  obtain ⟨t, ht, hu⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hG
  refine ⟨t, fun u w huw => ?_⟩
  have : w⁻¹ * u = t := hu _ fun h => huw (by rw [inv_mul_eq_one] at h; exact h.symm)
  rw [← this, mul_inv_cancel_left]

/-- Maps to `Q_n G` on `A` and `Q_m G` on `B` give a map to `Q_{n + m + 1} G` on `A ∪ B` for a
group of order two. -/
theorem exists_isXMap_union_of_card_two (hG : Nat.card G = 2) {sA sB : P → G} {vA vB : P → ℕ}
    {n m : ℕ} (hA : IsXMap (A : Set P) sA vA n) (hB : IsXMap (B : Set P) sB vB m) :
    ∃ (s : P → G) (v : P → ℕ), IsXMap ((A : Set P) ∪ B) s v (n + m + 1) := by
  obtain ⟨t, ht⟩ := exists_mul_of_card_eq_two hG
  obtain ⟨s, v, h⟩ := isXMap_union_of_step 1
    (fun _ _ _ _ _ _ _ hA' hB' => ⟨_, _, isXMap_union_zero_of_order_two ht hA' hB'⟩) hA hB
  exact ⟨s, v, h.le (by omega)⟩

/-- **Theorem 1.4 (b)** of arXiv:2605.12909 (shifted form): for a group of order two, if
`P = A ∪ B` for `G`-invariant `A, B`, then `xind P + 1 ≤ (xind A + 1) + (xind B + 1)`. -/
theorem succ_xind_union_le_of_card_two (hG : Nat.card G = 2) (hAB : ∀ p, p ∈ A ∨ p ∈ B) :
    WithBot.succ (xind G P) ≤ WithBot.succ (xind G A) + WithBot.succ (xind G B) := by
  refine withBotSucc_le_add_of_nat_bounds (xind_le_of_xind_eq_bot_left hAB)
    (xind_le_of_xind_eq_bot_right hAB) fun m n hm hn => ?_
  obtain ⟨sA, vA, hA⟩ := (xind_le_iff_isXMap A).mp hm
  obtain ⟨sB, vB, hB⟩ := (xind_le_iff_isXMap B).mp hn
  obtain ⟨s, v, h⟩ := exists_isXMap_union_of_card_two hG hA hB
  exact xind_le_of_isXMap_union hAB h

/-- **Theorem 1.4 (b)** of arXiv:2605.12909: for a group of order two (`G = ℤ/2`), if `P = A ∪ B`
for nonempty `G`-invariant `A, B`, then `xind P ≤ xind A + xind B + 1`. -/
theorem xind_union_le_of_card_two [Nonempty A] [Nonempty B] (hG : Nat.card G = 2)
    (hAB : ∀ p, p ∈ A ∨ p ∈ B) : xind G P ≤ xind G A + xind G B + 1 := by
  have := le_add_mul_of_withBotSucc_le (k := 1) xind_ne_bot xind_ne_bot
    (by simpa using succ_xind_union_le_of_card_two hG hAB)
  simpa [add_assoc] using this

end Union

/-! ### Unions of two parts of cross-index zero: `μ(G)` -/

section Mu

universe u

/-- **Definition 3.13** of arXiv:2605.12909: `μ(G)` is the supremum of `xind P` over the
`G`-posets `P` (in the universe of `G`) that are the union of two `G`-invariant subposets of
cross-index `0`. -/
noncomputable def mu (G : Type u) [Group G] : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ (P : Type u) (_ : PartialOrder P) (_ : MulAction G P)
    (_ : CovariantClass G P (· • ·) (· ≤ ·)) (A B : SubMulAction G P),
    (∀ p, p ∈ A ∨ p ∈ B) ∧ xind G A = 0 ∧ xind G B = 0 ∧ xind G P = k}

variable {G : Type u} [Group G]

/-- A union of two parts of cross-index `0` gives a lower bound for `μ(G)`. -/
theorem le_mu {P : Type u} [PartialOrder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    {A B : SubMulAction G P} (hAB : ∀ p, p ∈ A ∨ p ∈ B) (hA : xind G A = 0) (hB : xind G B = 0)
    {k : ℕ∞} (hk : xind G P = k) : k ≤ mu G :=
  le_sSup ⟨P, inferInstance, inferInstance, inferInstance, A, B, hAB, hA, hB, hk⟩

/-- An upper bound for all unions of two parts of cross-index `0` bounds `μ(G)`. -/
theorem mu_le_of_forall {n : ℕ}
    (h : ∀ (P : Type u) [PartialOrder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
      (A B : SubMulAction G P), (∀ p, p ∈ A ∨ p ∈ B) → xind G A ≤ 0 → xind G B ≤ 0 →
        xind G P ≤ n) : mu G ≤ n := by
  refine sSup_le ?_
  rintro k ⟨P, _, _, _, A, B, hAB, hA, hB, hk⟩
  have := h P A B hAB hA.le hB.le
  rw [hk] at this
  exact_mod_cast this

/-- **Theorem 3.14** of arXiv:2605.12909: `μ(G) ≤ 2` for every group `G`. -/
theorem mu_le_two : mu G ≤ 2 := by
  refine mu_le_of_forall (n := 2) fun P _ _ _ A B hAB hA hB => ?_
  obtain ⟨sA, vA, hA⟩ := (xind_le_iff_isXMap A).mp (by exact_mod_cast hA)
  obtain ⟨sB, vB, hB⟩ := (xind_le_iff_isXMap B).mp (by exact_mod_cast hB)
  exact xind_le_of_isXMap_union hAB ((isXMap_union_zero hA hB).le (by omega))

/-- The two levels of `Q_1 G`: the elements of value `i`. -/
def Qn.levelSub (n : ℕ) (i : Fin (n + 1)) : SubMulAction G (Qn G n) where
  carrier := {p | p.val = i}
  smul_mem' _ _ h := h

/-- A nonempty `G`-poset with a sign constant on comparable pairs has cross-index `0`. -/
theorem xind_eq_zero_of_sign {P : Type*} [Preorder P] [MulAction G P] [Nonempty P]
    (s : P → G) (hs : ∀ (g : G) p, s (g • p) = g * s p) (hc : ∀ p q, p ≤ q → s p = s q) :
    xind G P = 0 :=
  le_antisymm (xind_le_zero_iff.mpr ⟨s, hs, hc⟩)
    (by rw [show (0 : WithBot ℕ∞) = ((0 : ℕ) : WithBot ℕ∞) from rfl, natCast_le_xind_iff]
        intro m hm; omega)

theorem xind_Qn_levelSub (n : ℕ) (i : Fin (n + 1)) : xind G (Qn.levelSub (G := G) n i) = 0 := by
  have : Nonempty (Qn.levelSub (G := G) n i) := ⟨⟨⟨1, i⟩, rfl⟩⟩
  refine xind_eq_zero_of_sign (fun p => p.1.sign) (fun _ _ => rfl) fun p q h => ?_
  have := Qn.eq_of_le_of_val_eq (show p.1 ≤ q.1 from h) (p.2.trans q.2.symm)
  rw [this]

/-- **Theorem 3.15** of arXiv:2605.12909: `μ(ℤ/2) = 1`, for every group of order two. -/
theorem mu_eq_one (hG : Nat.card G = 2) : mu G = 1 := by
  refine le_antisymm (mu_le_of_forall (n := 1) fun P _ _ _ A B hAB hA hB => ?_) ?_
  · obtain ⟨sA, vA, hA⟩ := (xind_le_iff_isXMap A).mp (by exact_mod_cast hA)
    obtain ⟨sB, vB, hB⟩ := (xind_le_iff_isXMap B).mp (by exact_mod_cast hB)
    obtain ⟨t, ht⟩ := exists_mul_of_card_eq_two hG
    exact xind_le_of_isXMap_union hAB (isXMap_union_zero_of_order_two ht hA hB)
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial (α := G)]
      omega
    refine le_mu (P := Qn G 1) (A := Qn.levelSub 1 0) (B := Qn.levelSub 1 1)
      (fun p => ?_) (xind_Qn_levelSub 1 0) (xind_Qn_levelSub 1 1) (xind_Qn 1)
    rcases Qn.val_eq_zero_or_one p with h | h
    exacts [.inl h, .inr h]

end Mu

/-! ### Example 3.17 -/

section Example

variable {G : Type*} [Group G]

/-- The elements of `Q_n G` of value at most `m`. -/
def Qn.lowerSub (n m : ℕ) : SubMulAction G (Qn G n) where
  carrier := {p | (p.val : ℕ) ≤ m}
  smul_mem' _ _ h := h

/-- The elements of `Q_n G` of value greater than `m`. -/
def Qn.upperSub (n m : ℕ) : SubMulAction G (Qn G n) where
  carrier := {p | m < (p.val : ℕ)}
  smul_mem' _ _ h := h

theorem mem_lowerSub_or_mem_upperSub (n m : ℕ) (p : Qn G n) :
    p ∈ Qn.lowerSub (G := G) n m ∨ p ∈ Qn.upperSub (G := G) n m :=
  le_or_gt (p.val : ℕ) m

/-- `Q_m G` inside `Q_n G` has cross-index `m`. -/
theorem xind_Qn_lowerSub [Nontrivial G] {n m : ℕ} (hmn : m ≤ n) :
    xind G (Qn.lowerSub (G := G) n m) = m := by
  rw [← xind_Qn (G := G) m]
  refine xind_eq_of_maps
    (GMap.ofSignVal (fun p => p.1.sign) (fun p => ⟨p.1.val, Nat.lt_succ_of_le p.2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) fun p q h => ?_)
    ⟨⟨fun q => ⟨⟨q.sign, ⟨q.val, by omega⟩⟩, Nat.lt_succ_iff.mp q.val.isLt⟩, fun q q' h => ?_⟩,
      fun _ _ => rfl⟩
  · rcases Qn.le_iff.mp (show p.1 ≤ q.1 from h) with h | h
    · exact .inl ⟨congrArg Qn.sign h, Fin.ext (congrArg (fun r : Qn G n => (r.val : ℕ)) h)⟩
    · exact .inr h
  · rcases Qn.le_iff.mp h with rfl | h
    · exact le_rfl
    · exact Qn.le_iff.mpr (.inr h)

/-- The elements of value above `m` in `Q_n G` form a copy of `Q_{n-m-1} G`. -/
theorem xind_Qn_upperSub [Nontrivial G] {n m : ℕ} (hmn : m < n) :
    xind G (Qn.upperSub (G := G) n m) = (n - m - 1 : ℕ) := by
  rw [← xind_Qn (G := G) (n - m - 1)]
  refine xind_eq_of_maps
    (GMap.ofSignVal (fun p => p.1.sign)
      (fun p => ⟨p.1.val - m - 1, by have := p.1.val.isLt; omega⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) fun p q h => ?_)
    ⟨⟨fun q => ⟨⟨q.sign, ⟨q.val + m + 1, by have := q.val.isLt; omega⟩⟩,
      show m < (q.val : ℕ) + m + 1 by omega⟩, fun q q' h => ?_⟩, fun _ _ => rfl⟩
  · rcases Qn.le_iff.mp (show p.1 ≤ q.1 from h) with h | h
    · exact .inl ⟨congrArg Qn.sign h,
        Fin.ext (congrArg (fun r : Qn G n => (r.val : ℕ) - m - 1) h)⟩
    · refine .inr (show (p.1.val : ℕ) - m - 1 < (q.1.val : ℕ) - m - 1 from ?_)
      have hp : m < (p.1.val : ℕ) := p.2
      have hq : m < (q.1.val : ℕ) := q.2
      have : (p.1.val : ℕ) < q.1.val := h
      omega
  · rcases Qn.le_iff.mp h with rfl | h
    · exact le_rfl
    · refine Qn.le_iff.mpr (.inr (show (q.val : ℕ) + m + 1 < (q'.val : ℕ) + m + 1 from ?_))
      have : (q.val : ℕ) < q'.val := h; omega

/-- **Example 3.17** of arXiv:2605.12909: for `m < n`, `Q_n G = Q_m G ∪ Q_{n-m-1} G` (values
`≤ m` and `> m`) with `xind Q_n G = xind Q_m G + xind Q_{n-m-1} G + 1`, so Theorem 1.4 (b) is
attained. The paper takes `G = ℤ/2`; this holds for every nontrivial group. -/
theorem xind_Qn_eq_lower_add_upper [Nontrivial G] {n m : ℕ} (hmn : m < n) :
    xind G (Qn.lowerSub (G := G) n m) = m ∧
    xind G (Qn.upperSub (G := G) n m) = (n - m - 1 : ℕ) ∧
    xind G (Qn G n) =
      xind G (Qn.lowerSub (G := G) n m) + xind G (Qn.upperSub (G := G) n m) + 1 := by
  refine ⟨xind_Qn_lowerSub hmn.le, xind_Qn_upperSub hmn, ?_⟩
  rw [xind_Qn_lowerSub hmn.le, xind_Qn_upperSub hmn, xind_Qn]
  norm_cast
  omega

/-- **Example 3.17** of arXiv:2605.12909 (shifted form, also `m = n` with the second part
empty): `xind Q_n G + 1 = (xind Q_m G + 1) + (xind Q_{n-m-1} G + 1)`. -/
theorem succ_xind_Qn_eq_lower_add_upper [Nontrivial G] {n m : ℕ} (hmn : m ≤ n) :
    WithBot.succ (xind G (Qn G n)) = WithBot.succ (xind G (Qn.lowerSub (G := G) n m)) +
      WithBot.succ (xind G (Qn.upperSub (G := G) n m)) := by
  rcases hmn.lt_or_eq with hmn | rfl
  · obtain ⟨h1, h2, h3⟩ := xind_Qn_eq_lower_add_upper (G := G) hmn
    rw [xind_Qn, h1, h2]
    simp only [withBotSucc_natCast]
    norm_cast
    omega
  · have : IsEmpty (Qn.upperSub (G := G) m m) :=
      ⟨fun p => absurd p.2 (by have := p.1.val.isLt; show ¬ m < (p.1.val : ℕ); omega)⟩
    rw [xind_eq_bot (P := Qn.upperSub (G := G) m m), xind_Qn, xind_Qn_lowerSub le_rfl]
    simp

end Example

end TopComb.CrossIndexG
