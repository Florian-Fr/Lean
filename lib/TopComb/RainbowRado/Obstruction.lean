module

public import TopComb.RainbowRado.Chains

/-! # The obstruction from a fixed ratio (arXiv:1404.1537, §2) -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset

variable {a b k : ℕ}

/-- Reserve the terms congruent to 1 modulo `b` above `a N / b`.
None can occur in a solution of `a x = b y` in the interval. -/
theorem block_ratio_lt (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℕ → Fin k, Equitable n c ∧
      ∀ x ∈ Icc 1 (k * n), ∀ y ∈ Icc 1 (k * n), a * x = b * y → c x = c y := by
  have hb : 0 < b := ha.trans hab
  have hr : 1 < (b : ℚ) / a := (one_lt_div (by positivity)).mpr (by exact_mod_cast hab)
  obtain ⟨L, hL, hpow⟩ := progression_bound hr (k * (b * b))
  let n := b * b * L
  let N := k * n
  let t := a * k * L
  let R := (range (k * L)).image fun i => b * (t + i) + 1
  have hn : L ≤ n := le_mul_of_one_le_left (by omega) (Nat.mul_pos hb hb)
  have he : (N : ℚ) < ((b : ℚ) / a) ^ L := by
    rw [show N = k * (b * b) * L by unfold N n; ring, Nat.cast_mul]
    exact hpow
  obtain ⟨f, hf, hff⟩ := progression_labels hr he
  have hR : R ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hj' := mem_range.mp hj
    have hj'' : t + j < b * k * L := by
      have h := Nat.mul_le_mul_right L (Nat.mul_le_mul_right k hab)
      unfold t
      rw [Nat.succ_mul, add_mul] at h
      omega
    exact mem_Icc.mpr ⟨by omega, (Nat.mul_lt_mul_of_pos_left hj'' hb).trans_eq
      (show b * (b * k * L) = N by unfold N n; ring)⟩
  have hRc : #R = k * L := by
    rw [show R = _ from rfl, card_image_of_injective _ (by
      intro i j h
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h))),
      card_range]
  let g : ℕ → ℕ ⊕ ℚ := fun x => if x ∈ R then .inl x else .inr (f x)
  have hg (x) (hx : x ∈ R) (y) (e : g y = g x) : y = x := by
    by_cases hy : y ∈ R <;> simp [g, hx, hy] at e
    exact e
  have hm : #(Icc 1 N \ R) ≤ k * (n - L) := by
    rw [card_sdiff_of_subset hR, Nat.card_Icc, hRc, Nat.mul_sub]
    simp [N]
  have hl (x) (_ : x ∈ Icc 1 N) : #{y ∈ Icc 1 N | g y = g x} ≤ L := by
    by_cases hx : x ∈ R
    · refine le_trans (b := 1) (card_le_one.mpr ?_) hL
      exact fun y hy z hz => (hg x hx _ (mem_filter.mp hy).2).trans
        (hg x hx _ (mem_filter.mp hz).2).symm
    · refine le_trans (card_le_card ?_) (hf (f x))
      intro y hy
      obtain ⟨hy, e⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy, ?_⟩
      by_cases hy' : y ∈ R <;> simp [g, hx, hy'] at e
      exact e
  obtain ⟨c, hc, hcc⟩ := pack hk hn g R (Icc 1 N) (by simp [Nat.card_Icc, N]) hm
    hl (fun x _ hx y _ => hg x hx y)
  refine ⟨n, hL.trans_le hn, c, equitable_of_le hc, fun x hx y hy e => hcc x hx y hy ?_⟩
  have hx' : x ∉ R := by
    intro h
    obtain ⟨j, -, rfl⟩ := mem_image.mp h
    have hd : b ∣ a * (b * (t + j) + 1) := ⟨y, e⟩
    rw [mul_add, mul_one, Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right b _) _)] at hd
    exact hab.not_ge (Nat.le_of_dvd ha hd)
  have hy' : y ∉ R := by
    intro h
    obtain ⟨j, -, rfl⟩ := mem_image.mp h
    have h₁ : a * x ≤ b * (b * t) :=
      (Nat.mul_le_mul_left a (mem_Icc.mp hx).2).trans_eq (by unfold t n; ring)
    have h₂ := Nat.mul_le_mul_left b (Nat.mul_le_mul_left b (Nat.le_add_right t j))
    rw [mul_add b _ 1, mul_one] at e
    omega
  have heq : (x : ℚ) = (b : ℚ) / a * y := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
    exact_mod_cast e
  simp [g, hx', hy', hff x hx y hy heq]

/-- Every positive rational ratio can be made monochromatic for any number of colors. -/
theorem block_ratio (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℕ → Fin k, Equitable n c ∧
      ∀ x ∈ Icc 1 (k * n), ∀ y ∈ Icc 1 (k * n), a * x = b * y → c x = c y := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact block_ratio_lt ha h hk
  · obtain ⟨n, hn, c, hc, -⟩ := block_ratio_lt (by decide : 0 < 1) (by decide : 1 < 2) hk
    exact ⟨n, hn, c, hc, fun _ _ _ _ e => congrArg c (Nat.eq_of_mul_eq_mul_left ha e)⟩
  · obtain ⟨n, hn, c, hc, hcc⟩ := block_ratio_lt hb h hk
    exact ⟨n, hn, c, hc, fun x hx y hy e => (hcc y hy x hx e.symm).symm⟩

/-- The implication (i) to (iv) of Theorem 1.5. -/
theorem necessary {ρ ι : Type*} [Fintype ι] {A : Matrix ρ ι ℚ} (h : Regular A) :
    (∃ x, Positive A x) ∧ Separates A := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hk0, hp⟩ := hk k le_rfl
  obtain ⟨n, hn, c, hc, -⟩ := block_ratio hk0 hk0 hk0
  obtain ⟨x, hx, -⟩ := hp n hn c hc
  refine ⟨⟨x, hx⟩, fun i j hij => ?_⟩
  obtain ⟨m, hm, d, hd, hdd⟩ := block_ratio (hx.1 i) (hx.1 j) hk0
  obtain ⟨y, hy, hy', hr⟩ := hp m hm d hd
  refine ⟨_, _, hx.2, hy.2, fun e => hij (hr (hdd _ (mem_Icc.mpr ⟨hy.1 j, hy' j⟩)
    _ (mem_Icc.mpr ⟨hy.1 i, hy' i⟩) ?_).symm)⟩
  exact_mod_cast e

end TopComb.RainbowRado
