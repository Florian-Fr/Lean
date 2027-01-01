module

public import TopComb.LayerBounds.Layers

/-!
# The binomial layer estimate

The two outer ranges are chosen just long enough that their supports intersect
outside the pinned face. The common vertex supplies a smaller link covering
the middle range. This gives the recurrence without rounding loss.
-/

@[expose] public section

open Finset

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {F : ℕ → Set (Finset ι)} {T W : Finset ι}
  {a b d i j e : ℕ}

/-- A linear bound once a face of size at least `e` has been fixed. -/
def LinearBase (F : ℕ → Set (Finset ι)) (d e : ℕ) : Prop :=
  ∀ {T a b W}, Segment F d T a b W → e ≤ T.card → b - a + 1 ≤ W.card - d + 1

theorem linear_rank_one (F : ℕ → Set (Finset ι)) (d : ℕ) : LinearBase F d (d - 1) := by
  intro T a b W h ht
  by_cases he : d ≤ T.card
  · rw [h.tight (.inr he)]; omega
  exact h.rank_one (by omega)

namespace Segment

theorem crossing (h : Segment F d T a b W) (hai : a ≤ i) (hij : i ≤ j) (hjb : j ≤ b)
    (h₁ : W.card + T.card < 2 * (used F W T a i).card)
    (h₂ : W.card + T.card < 2 * (used F W T j b).card) :
    ∃ x ∉ T, Segment F d (insert x T) i j W := by
  let L := used F W T a i
  let R := used F W T j b
  have hu : L ∪ R ⊆ W := union_subset used_subset used_subset
  have hn : ¬ L ∩ R ⊆ T := by
    intro hs
    have := card_union_add_card_inter L R
    have h₃ := card_le_card hu
    have h₄ := card_le_card hs
    change W.card + T.card < 2 * L.card at h₁
    change W.card + T.card < 2 * R.card at h₂
    omega
  obtain ⟨x, hx, hT⟩ := not_subset.mp hn
  obtain ⟨hxL, hxR⟩ := mem_inter.mp hx
  obtain ⟨_, u, hu, hui, A, hA, hTA, hxA⟩ := used_spec.mp hxL
  obtain ⟨_, v, hjv, hv, B, hB, hTB, hxB⟩ := used_spec.mp hxR
  have hh := h.pin (ssubset_insert hT) hu (hui.trans (hij.trans hjv)) hv
    ⟨A, hA, insert_subset hxA hTA⟩ ⟨B, hB, insert_subset hxB hTB⟩
  exact ⟨x, hT, h.pin (ssubset_insert hT) hai hij hjb (hh.hit i hui (hij.trans hjv))
    (hh.hit j (hui.trans hij) hjv)⟩

theorem pascal_aux (base : LinearBase F d e) (p L x : ℕ)
    (h : Segment F d T a b W) (hp : e ≤ T.card + p) (hm : W.card - d + 1 ≤ x)
    (hx : x < 2 ^ (L + 1)) : b - a + 1 ≤ x * (L + p).choose p := by
  induction p generalizing L x T W a b with
  | zero => simpa using (base h hp).trans hm
  | succ p rank =>
    have hc := h.sizes.2.2
    have ht := h.sizes.2.1
    induction L generalizing x a b W with
    | zero =>
      rw [zero_add, Nat.choose_self, Nat.mul_one, h.tight (.inl (by simp at hx; omega))]
      omega
    | succ L half =>
      let B := (L + (p + 1)).choose (p + 1)
      let C := (L + (p + 1)).choose p
      let t := x / 2 * B
      have hsplit : x * (L + 1 + (p + 1)).choose (p + 1) = x * C + x * B := by
        rw [show L + 1 + (p + 1) = (L + (p + 1)).succ by omega, Nat.choose_succ_succ,
          Nat.mul_add]
      rw [hsplit]
      have bound : 2 * t ≤ x * B := by
        dsimp [t]
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      by_cases he : d ≤ T.card
      · have : 0 < x * C := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
        rw [h.tight (.inr he)]; omega
      by_contra! big
      have hab := h.le
      have key (i j : ℕ) (hi : a ≤ i) (hj : j ≤ b) (hij : j = i + t) :
          W.card + T.card < 2 * (used F W T i j).card := by
        by_contra! hs
        have hu := h.sub hi (by omega : i ≤ j) hj
        have huc := hu.sizes.2.2
        have hpow : x / 2 < 2 ^ (L + 1) := by rw [pow_succ] at hx; omega
        have hk : j - i + 1 ≤ t :=
          half (x / 2) hu (by omega) hpow huc
        omega
      obtain ⟨v, hv, h'⟩ := h.crossing (i := a + t) (j := b - t)
        (by omega) (by omega) (by omega) (key _ _ le_rfl (by omega) rfl)
        (key _ _ (by omega) le_rfl (by omega))
      have hs := rank (L + 1) x h' (by rw [card_insert_of_notMem hv]; omega) hm hx
      rw [show L + 1 + p = L + (p + 1) by omega] at hs
      change b - t - (a + t) + 1 ≤ x * C at hs
      omega

/-- The product form of the Kalai–Kleitman bound, including the conditional base. -/
theorem pascal (h : Segment F d T a b W) (base : LinearBase F d e) {p : ℕ}
    (hp : e ≤ T.card + p) :
    b - a + 1 ≤ (W.card - d + 1) * (Nat.log 2 (W.card - d + 1) + p).choose p :=
  pascal_aux base p _ _ h hp le_rfl (Nat.lt_pow_succ_log_self (by decide) _)

/-- Theorem 2.1, binomial estimate for the layers of a uniform family. -/
theorem kleitman (h : Segment F d T a b W) :
    b - a + 1 ≤ (W.card - d + 1) *
      (Nat.log 2 (W.card - d + 1) + (d - T.card - 1)).choose (d - T.card - 1) :=
  h.pascal (linear_rank_one F d) (by omega)

end Segment

end TopComb.LayerBounds
