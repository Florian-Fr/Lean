module

public import TopComb.Discrepancy.Chaining
public import TopComb.Discrepancy.Defs
public import TopComb.Discrepancy.Multicolor

/-!
# Rounding of corrected rows

`TopComb.Discrepancy.exists_rounding_of_packingCond` (**Lemma 3.2**): Boolean rows with the packing
condition (3.1) of exponent `k`, corrected by functions `θ g a` with values in `[0, 1]` that are
supported on the marked sets `T g`, are distributed evenly by a coloring with `r` colors, up to
`O(ρ + |T g| / √ρ)`, `ρ = n ^ (1/2 - 1/(2k))`.

As in Appendix C, a row gets a weight `2 ^ (-e)` of order `(1 + |T g| / B)⁻¹`, `B = ρ ^ (3/2)`. The
packing condition bounds the separated sets of the weighted rows (`card_le_of_separated`), partial
colorings of these rows are iterated (`exists_signs_of_partialColorings`), and the signs on all
subsets give a coloring with `r` colors.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Appendix C.
-/

@[expose] public section

open Finset Real

namespace TopComb.Discrepancy

/-! ### Iteration of partial colorings -/

section Iteration

variable {S L : Type*}

/-- A partial coloring of the subtype of a finite set, as a function on the whole type. -/
private theorem exists_extend [DecidableEq S] (W : Finset S) (x : W → ℤ)
    (hx : ∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) (hc : #W ≤ 8 * #{s | x s ≠ 0}) :
    ∃ x' : S → ℤ, (∀ s, x' s = -1 ∨ x' s = 0 ∨ x' s = 1) ∧ #W ≤ 8 * #{s ∈ W | x' s ≠ 0} ∧
      ∀ f : S → ℝ, ∑ s ∈ W, (x' s : ℝ) * f s = ∑ s : W, (x s : ℝ) * f s := by
  let x' : S → ℤ := fun s => if h : s ∈ W then x ⟨s, h⟩ else 0
  have hx' : ∀ s : W, x' s = x s := fun s => by simp [x']
  refine ⟨x', fun s => ?_, ?_, fun f => ?_⟩
  · by_cases h : s ∈ W
    · simpa [x', h] using hx ⟨s, h⟩
    · simp [x', h]
  · convert hc using 2
    rw [card_filter, card_filter, ← sum_coe_sort W]
    simp_rw [hx']
  · rw [← sum_coe_sort W]
    simp_rw [hx']

/-- **Iteration.** Partial colorings of all finite sets with at least an eighth of the values
nonzero and errors `C m ^ α + R` give signs with errors `O(C m ^ α + R (1 + log m))`. -/
theorem exists_signs_of_partialColorings (v : L → S → ℝ) {α C R q : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hqα : 1 + q * (7 / 8) ^ α ≤ q)
    (h : ∀ W : Finset S, W.Nonempty → ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧
      #W ≤ 8 * #{s ∈ W | x s ≠ 0} ∧ ∀ i, |∑ s ∈ W, x s * v i s| ≤ C * (#W : ℝ) ^ α + R)
    (W : Finset S) : ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧
      ∀ i, |∑ s ∈ W, x s * v i s| ≤ C * q * (#W : ℝ) ^ α + 8 * R * (1 + log #W) := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hW
    · refine ⟨fun _ => 1, fun _ => Or.inr rfl, fun i => ?_⟩
      have : 0 ≤ C * q * ((#(∅ : Finset S) : ℕ) : ℝ) ^ α := by positivity
      simp only [sum_empty, abs_zero, card_empty, Nat.cast_zero, log_zero, add_zero, mul_one]
        at this ⊢
      positivity
    obtain ⟨x, hx1, hx2, hx3⟩ := h W hW
    set W' := W.filter fun s => ¬ x s ≠ 0 with hW'
    have hcard := card_filter_add_card_filter_not (s := W) (fun s => x s ≠ 0)
    rw [← hW'] at hcard
    have hpos := hW.card_pos
    have hm : (1 : ℝ) ≤ #W := by exact_mod_cast hpos
    have h78 : (#W' : ℝ) ≤ 7 / 8 * #W := by
      have : 8 * #W' ≤ 7 * #W := by omega
      have : (8 * #W' : ℝ) ≤ 7 * #W := by exact_mod_cast this
      linarith
    obtain ⟨y, hy1, hy2⟩ := ih W' ((filter_subset _ _).ssubset_of_ne fun he => by
      rw [hW', he] at hcard
      omega)
    refine ⟨fun s => if x s ≠ 0 then x s else y s, fun s => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hs
      · rcases hx1 s with h1 | h1 | h1
        · exact Or.inl h1
        · exact absurd h1 hs
        · exact Or.inr h1
      · exact hy1 s
    have hsplit : ∑ s ∈ W, ((if x s ≠ 0 then x s else y s : ℤ) : ℝ) * v i s =
        ∑ s ∈ W, (x s : ℝ) * v i s + ∑ s ∈ W', (y s : ℝ) * v i s := by
      rw [hW', sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : x s = 0 <;> simp [hs]
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 := hx3 i
    have hlog : 0 ≤ log #W := log_nonneg hm
    have hmα : (0 : ℝ) ≤ (#W : ℝ) ^ α := by positivity
    have hCm : 0 ≤ C * (#W : ℝ) ^ α := by positivity
    have hq1 : 1 ≤ q := by
      have : 0 ≤ q * (7 / 8 : ℝ) ^ α := by positivity
      linarith
    rcases W'.eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty, abs_zero, add_zero]
      refine h1.trans ?_
      nlinarith [mul_nonneg hR hlog, mul_le_mul_of_nonneg_left hq1 hCm]
    · have h2 := hy2 i
      have h0 : (0 : ℝ) < #W' := by exact_mod_cast hne.card_pos
      have h3 : (#W' : ℝ) ^ α ≤ (7 / 8) ^ α * (#W : ℝ) ^ α := by
        rw [← mul_rpow (by norm_num) (by positivity)]
        exact rpow_le_rpow h0.le h78 hα
      have h4 : log #W' ≤ log #W - 1 / 8 := by
        have h5 := log_le_log h0 h78
        rw [log_mul (by norm_num) (by positivity)] at h5
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * q)
      have h6 := mul_le_mul_of_nonneg_left hqα hCm
      have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * R)
      nlinarith

end Iteration

/-! ### Separated sets of weighted rows -/

private theorem weight_sq_mul_le {ω u B : ℝ} (hω : 0 < ω) (hu : 0 ≤ u) (hB : 0 < B)
    (h : ω * (1 + u / B) ≤ 1) : ω ^ 2 * u ≤ B / 4 := by
  have h2 : ω * (B + u) ≤ B := by
    have h3 := mul_le_mul_of_nonneg_right h hB.le
    have h4 : ω * (1 + u / B) * B = ω * (B + u) := by field_simp
    linarith
  have h3 : (ω * (B + u)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : ω ^ 2 * (4 * B * u) ≤ ω ^ 2 * (B + u) ^ 2 := by
    gcongr
    nlinarith [sq_nonneg (B - u)]
  have h5 : B * (4 * (ω ^ 2 * u)) ≤ B * B := by nlinarith
  have := le_of_mul_le_mul_left h5 hB
  linarith

/-- The square of the difference of two corrected values with the same weight `ω`. -/
private theorem sq_sub_le {ω i j a b d ta tb : ℝ} (hab : 0 ≤ a * b) (hij : (i - j) ^ 2 ≤ d)
    (ha : a ^ 2 ≤ ta) (hb : b ^ 2 ≤ tb) :
    (ω * (i + a) - ω * (j + b)) ^ 2 ≤ 2 * ω ^ 2 * d + 2 * ω ^ 2 * (ta + tb) := by
  have h3 : ((i - j) + (a - b)) ^ 2 ≤ 2 * (d + (ta + tb)) := by
    nlinarith [sq_nonneg ((i - j) - (a - b))]
  have h4 : (ω * (i + a) - ω * (j + b)) ^ 2 = ω ^ 2 * ((i - j) + (a - b)) ^ 2 := by ring
  rw [h4]
  have := mul_le_mul_of_nonneg_left h3 (sq_nonneg ω)
  linarith

/-- The Hamming distance of two Boolean rows whose corrected versions with the same weight `ω` are
far apart. -/
private theorem le_card_ne {S : Type*} [DecidableEq S] {ω B t : ℝ} (hω : 0 < ω) (W : Finset S)
    (x x' : S → Bool) (θ θ' : S → ℝ) (T T' : Finset S)
    (hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 ∧ (s ∉ T → θ s = 0))
    (hθ' : ∀ s, 0 ≤ θ' s ∧ θ' s ≤ 1 ∧ (s ∉ T' → θ' s = 0))
    (hT : ω ^ 2 * #T ≤ B / 4) (hT' : ω ^ 2 * #T' ≤ B / 4) (ht : 2 * B ≤ t)
    (h : t ≤ ∑ s ∈ W, (ω * ((if x s then 1 else 0) + θ s) -
      ω * ((if x' s then 1 else 0) + θ' s)) ^ 2) :
    t / (4 * ω ^ 2) ≤ #{s ∈ W | x s ≠ x' s} := by
  have hsq : ∀ (θ : S → ℝ) (T : Finset S), (∀ s, 0 ≤ θ s ∧ θ s ≤ 1 ∧ (s ∉ T → θ s = 0)) →
      ∀ s, θ s ^ 2 ≤ if s ∈ T then 1 else 0 := by
    intro θ T hθ s
    obtain ⟨a0, a1, a2⟩ := hθ s
    split_ifs with h
    · nlinarith
    · rw [a2 h]; norm_num
  have h2 : ∀ s ∈ W, (ω * ((if x s then 1 else 0) + θ s) -
      ω * ((if x' s then 1 else 0) + θ' s)) ^ 2 ≤
      2 * ω ^ 2 * (if x s ≠ x' s then 1 else 0) +
        2 * ω ^ 2 * ((if s ∈ T then 1 else 0) + if s ∈ T' then 1 else 0) := by
    intro s _
    refine sq_sub_le (mul_nonneg (hθ s).1 (hθ' s).1) ?_ (hsq θ T hθ s) (hsq θ' T' hθ' s)
    cases x s <;> cases x' s <;> norm_num
  have h3 := h.trans (sum_le_sum h2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_boole, sum_boole,
    sum_boole] at h3
  have h4 : ∀ T : Finset S, (#{s ∈ W | s ∈ T} : ℝ) ≤ #T := fun T => by
    exact_mod_cast card_le_card fun s hs => (mem_filter.1 hs).2
  have h5 := mul_le_mul_of_nonneg_left (add_le_add (h4 T) (h4 T')) (by positivity : 0 ≤ 2 * ω ^ 2)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The size of a set `D` of rows with the same weight `ω`. -/
private theorem card_level_le {S G A : Type} [DecidableEq S] {k E : ℕ} (hk : 1 ≤ k)
    {C η B t ω : ℝ} (hη : 0 < η) (hω : 0 < ω) (hω1 : ω ≤ 1) (ht : 0 < t) (htη : B ≤ η * t)
    {I : G → A → S → Bool} {T : G → Finset S} (hpack : PackingCond k E C η I T) (W : Finset S)
    (D : Finset (G × A)) (hT : ∀ p ∈ D, ω ^ 2 * #(T p.1) ≤ B / 4)
    (hsep : ∀ p ∈ D, ∀ p' ∈ D, p ≠ p' →
      t / (4 * ω ^ 2) ≤ #{s ∈ W | I p.1 p.2 s ≠ I p'.1 p'.2 s})
    (hone : ∀ p ∈ D, 1 ≤ 16 * ω ^ 2 * (#W / t)) :
    (#D : ℝ) ≤ (|C| + 1) * 16 ^ (k + E) *
      ((#W / t) ^ k * max 1 ((#W : ℝ) ^ (1 - 1 / (k : ℝ)) / t) ^ E) * ω ^ 2 := by
  set m : ℝ := (#W : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  set Y : ℝ := m ^ (1 - 1 / (k : ℝ)) / t with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmax : (1 : ℝ) ≤ max 1 Y ^ E := one_le_pow₀ (le_max_left _ _)
  have hω21 : ω ^ 2 ≤ 1 := pow_le_one₀ hω.le hω1
  have hωk : (ω ^ 2) ^ k ≤ ω ^ 2 := pow_le_of_le_one (by positivity) hω21 (by omega)
  rcases Nat.lt_or_ge 1 #D with hD1 | hD1
  · set h : ℕ := ⌈t / (4 * ω ^ 2)⌉₊ with hh
    have hq0 : 0 < t / (4 * ω ^ 2) := by positivity
    have hh0 : 1 ≤ h := Nat.ceil_pos.2 hq0
    have hh1 : t / (4 * ω ^ 2) ≤ h := Nat.le_ceil _
    have hh0' : (0 : ℝ) < h := by exact_mod_cast hh0
    have hsep' : ∀ p ∈ D, ∀ p' ∈ D, p ≠ p' →
        h ≤ #{s ∈ W | I p.1 p.2 s ≠ I p'.1 p'.2 s} :=
      fun p hp p' hp' hne => Nat.ceil_le.2 (hsep p hp p' hp' hne)
    have hhW : h ≤ #W := by
      obtain ⟨p, hp, p', hp', hne⟩ := one_lt_card.1 hD1
      exact (hsep' p hp p' hp' hne).trans (card_filter_le _ _)
    have h1 := hpack W h hh0 hhW D (fun p hp => by
      have h2 := hT p hp
      have h0 : (0 : ℝ) ≤ ω ^ 2 * #(T p.1) := by positivity
      calc (#(T p.1) : ℝ) ≤ η * t / (4 * ω ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
        _ = η * (t / (4 * ω ^ 2)) := by ring
        _ ≤ η * h := by gcongr) hsep'
    have h2 : ∀ z : ℝ, 0 ≤ z → z / h ≤ 4 * ω ^ 2 * (z / t) := by
      intro z hz
      calc z / h ≤ z / (t / (4 * ω ^ 2)) := by gcongr
        _ = _ := by field_simp
    have h3 : (m / h) ^ k ≤ 4 ^ k * ω ^ 2 * (m / t) ^ k := by
      calc (m / h) ^ k ≤ (4 * ω ^ 2 * (m / t)) ^ k := by gcongr; exact h2 m hm0
        _ = 4 ^ k * (ω ^ 2) ^ k * (m / t) ^ k := by rw [mul_pow, mul_pow]
        _ ≤ _ := by gcongr
    have h4 : max 1 (m ^ (1 - 1 / (k : ℝ)) / h) ^ E ≤ 4 ^ E * max 1 Y ^ E := by
      rw [← mul_pow]
      gcongr
      refine max_le (by have := le_max_left 1 Y; linarith) ?_
      refine (h2 _ (by positivity)).trans ?_
      calc 4 * ω ^ 2 * Y ≤ 4 * 1 * max 1 Y := by gcongr; exact le_max_right _ _
        _ = _ := by ring
    have h5 : (4 : ℝ) ^ (k + E) ≤ 16 ^ (k + E) := by gcongr; norm_num
    calc (#D : ℝ) ≤ C * (m / h) ^ k * max 1 (m ^ (1 - 1 / (k : ℝ)) / h) ^ E := h1
      _ ≤ |C| * (4 ^ k * ω ^ 2 * (m / t) ^ k) * (4 ^ E * max 1 Y ^ E) := by
          gcongr
          exact le_abs_self C
      _ = |C| * 4 ^ (k + E) * ((m / t) ^ k * max 1 Y ^ E) * ω ^ 2 := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; linarith
  · rcases D.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0, card_empty, Nat.cast_zero]
      positivity
    have h16 : (16 : ℝ) ^ k ≤ 16 ^ (k + E) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (#D : ℝ) ≤ 1 := by exact_mod_cast hD1
      _ ≤ (16 * ω ^ 2 * (m / t)) ^ k := one_le_pow₀ (hone p hp)
      _ = 1 * 16 ^ k * ((m / t) ^ k * 1) * (ω ^ 2) ^ k := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by
          gcongr
          linarith [abs_nonneg C]

/-- The packing number of the corrected rows with weights `2 ^ (-e g)`. -/
private theorem card_le_of_separated {S G A : Type} [DecidableEq S] {k E : ℕ} (hk : 1 ≤ k)
    {C η B t : ℝ} (hη : 0 < η) (hB : 0 < B) {I : G → A → S → Bool} {T : G → Finset S}
    (hpack : PackingCond k E C η I T) {θ : G → A → S → ℝ}
    (hθ : ∀ g a s, 0 ≤ θ g a s ∧ θ g a s ≤ 1 ∧ (s ∉ T g → θ g a s = 0)) {e : G → ℕ}
    (he : ∀ g, (1 / 2 : ℝ) ^ e g * (1 + #(T g) / B) ≤ 1) (W : Finset S)
    (ht1 : 2 * B ≤ t) (ht2 : B ≤ η * t) (P : Finset (G × A))
    (hP : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → t ≤ ∑ s ∈ W,
      ((1 / 2) ^ e p.1 * ((if I p.1 p.2 s then 1 else 0) + θ p.1 p.2 s) -
        (1 / 2) ^ e p'.1 * ((if I p'.1 p'.2 s then 1 else 0) + θ p'.1 p'.2 s)) ^ 2) :
    (#P : ℝ) ≤ 2 * (|C| + 1) * 16 ^ (k + E) * (1 + (#W / t) ^ k *
      max 1 ((#W : ℝ) ^ (1 - 1 / (k : ℝ)) / t) ^ E) := by
  classical
  have ht : 0 < t := by linarith
  set X : ℝ := (#W / t) ^ k * max 1 ((#W : ℝ) ^ (1 - 1 / (k : ℝ)) / t) ^ E with hX
  have hX0 : 0 ≤ X := by positivity
  let V : G × A → S → ℝ := fun p s =>
    (1 / 2) ^ e p.1 * ((if I p.1 p.2 s then 1 else 0) + θ p.1 p.2 s)
  have hV0 : ∀ p s, 0 ≤ V p s := fun p s => by
    have := (hθ p.1 p.2 s).1
    dsimp only [V]
    split_ifs <;> positivity
  have hu : ∀ g, ((1 / 2 : ℝ) ^ e g) ^ 2 * #(T g) ≤ B / 4 := fun g =>
    weight_sq_mul_le (by positivity) (by positivity) hB (he g)
  -- the rows of small norm
  let big : G × A → Prop := fun p => t ≤ 4 * ∑ s ∈ W, V p s ^ 2
  have hsmall : #(P.filter fun p => ¬ big p) ≤ 1 := by
    refine card_le_one.2 fun p hp p' hp' => ?_
    by_contra hne
    obtain ⟨hp, hp2⟩ := mem_filter.1 hp
    obtain ⟨hp', hp2'⟩ := mem_filter.1 hp'
    have h1 : t ≤ ∑ s ∈ W, (V p s - V p' s) ^ 2 := hP p hp p' hp' hne
    have h2 : ∑ s ∈ W, (V p s - V p' s) ^ 2 ≤ ∑ s ∈ W, V p s ^ 2 + ∑ s ∈ W, V p' s ^ 2 := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun s _ => by nlinarith [mul_nonneg (hV0 p s) (hV0 p' s)]
    have h3 : 4 * ∑ s ∈ W, V p s ^ 2 < t := not_le.1 hp2
    have h4 : 4 * ∑ s ∈ W, V p' s ^ 2 < t := not_le.1 hp2'
    linarith
  -- the rows with one weight
  have hlevel : ∀ i : ℕ, (#{p ∈ P.filter big | e p.1 = i} : ℝ) ≤
      (|C| + 1) * 16 ^ (k + E) * X * (1 / 4) ^ i := by
    intro i
    have hω2 : ((1 / 2 : ℝ) ^ i) ^ 2 = (1 / 4) ^ i := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hDP : ∀ p ∈ {p ∈ P.filter big | e p.1 = i}, p ∈ P ∧ big p ∧ e p.1 = i := fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, h2⟩
    rw [← hω2]
    refine card_level_le hk hη (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ht ht2
      hpack W _ (fun p hp => ?_) (fun p hp p' hp' hne => ?_) fun p hp => ?_
    · rw [← (hDP p hp).2.2]
      exact hu p.1
    · obtain ⟨a1, -, a3⟩ := hDP p hp
      obtain ⟨b1, -, b3⟩ := hDP p' hp'
      have h1 := hP p a1 p' b1 hne
      have h2 := hu p.1
      have h3 := hu p'.1
      rw [a3] at h1 h2
      rw [b3] at h1 h3
      exact le_card_ne (by positivity) W _ _ _ _ _ _ (hθ p.1 p.2) (hθ p'.1 p'.2) h2 h3 ht1 h1
    · obtain ⟨-, a2, a3⟩ := hDP p hp
      have h1 : ∑ s ∈ W, V p s ^ 2 ≤ #W * (4 * ((1 / 2 : ℝ) ^ i) ^ 2) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun s _ => ?_
        obtain ⟨b0, b1, -⟩ := hθ p.1 p.2 s
        have h2 : V p s ≤ (1 / 2) ^ i * 2 := by
          dsimp only [V]
          rw [a3]
          gcongr
          split_ifs <;> linarith
        have := pow_le_pow_left₀ (hV0 p s) h2 2
        linarith
      have h2 : t ≤ 4 * ∑ s ∈ W, V p s ^ 2 := a2
      rw [mul_div_assoc', one_le_div ht]
      linarith
  -- sum over the weights
  have hbigsum : (#(P.filter big) : ℝ) ≤ (|C| + 1) * 16 ^ (k + E) * X * 2 := by
    have h1 : (#(P.filter big) : ℝ) = ∑ i ∈ (P.filter big).image fun p => e p.1,
        (#{p ∈ P.filter big | e p.1 = i} : ℝ) := by
      exact_mod_cast card_eq_sum_card_image (fun p : G × A => e p.1) (P.filter big)
    rw [h1]
    refine (sum_le_sum fun i _ => hlevel i).trans ?_
    rw [← mul_sum]
    gcongr
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
      fun i _ => by positivity).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h1 : (#P : ℝ) = #(P.filter big) + #(P.filter fun p => ¬ big p) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := P) big).symm
  have h2 : (#(P.filter fun p => ¬ big p) : ℝ) ≤ 1 := by exact_mod_cast hsmall
  have h3 : (1 : ℝ) ≤ 2 * (|C| + 1) * 16 ^ (k + E) := by
    have h4 : (1 : ℝ) ≤ 16 ^ (k + E) := one_le_pow₀ (by norm_num)
    have := abs_nonneg C
    nlinarith
  rw [h1]
  linarith

/-! ### The rounding lemma -/

private theorem exists_weight {x : ℝ} (hx : 1 ≤ x) :
    ∃ e : ℕ, (1 / 2 : ℝ) ^ e * x ≤ 1 ∧ 1 ≤ 2 * x * (1 / 2) ^ e := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have h0 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  refine ⟨n + 1, ?_, ?_⟩
  · rw [one_div, inv_pow, inv_mul_le_iff₀ h0]
    linarith
  · rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div h0, pow_succ]
    linarith

/-- `log ^ 2` against a power. -/
private theorem one_add_log_sq_le {β n : ℝ} (hβ : 0 < β) (hn : 1 ≤ n) :
    (1 + log n) ^ 2 ≤ (1 + 2 / β) ^ 2 * n ^ β := by
  have h1 := log_le_rpow_div (by linarith : 0 ≤ n) (half_pos hβ)
  have h2 : 1 ≤ n ^ (β / 2) := one_le_rpow hn (half_pos hβ).le
  have h3 : n ^ β = (n ^ (β / 2)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  rw [h3, ← mul_pow]
  have h4 := log_nonneg hn
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h5 : n ^ (β / 2) / (β / 2) = 2 / β * n ^ (β / 2) := by field_simp
  rw [h5] at h1
  linarith

private theorem final_eq {z : ℝ} (hz : 0 < z) (u C D : ℝ) :
    2 * (1 + u / z ^ 6) * (C * (D * z ^ 4)) = 2 * C * D * (z ^ 4 + u / z ^ 2) := by
  field_simp

private theorem exponent_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < 1 / 2 - 1 / (2 * k) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [sub_pos]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- Signs on all subsets for the corrected rows with weights `2 ^ (-e g)`; here `z ^ 4 = ρ`. -/
private theorem exists_signs_of_packingCond (k E : ℕ) (hk : 2 ≤ k) (C η : ℝ) (hη : 0 < η) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (S G A : Type) [Fintype S] [DecidableEq S] [Fintype G] [Fintype A]
      (I : G → A → S → Bool) (T : G → Finset S), 0 < Fintype.card S → PackingCond k E C η I T →
      ∀ (z : ℝ), 0 < z → z ^ 4 = rho k (Fintype.card S) → ∀ (e : G → ℕ),
      (∀ g, (1 / 2 : ℝ) ^ e g * (1 + #(T g) / z ^ 6) ≤ 1) → ∀ (θ : G → A → S → ℝ),
      (∀ g a s, 0 ≤ θ g a s ∧ θ g a s ≤ 1 ∧ (s ∉ T g → θ g a s = 0)) → ∀ W : Finset S,
      ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧ ∀ p : G × A,
        |∑ s ∈ W, x s * ((1 / 2) ^ e p.1 * ((if I p.1 p.2 s then 1 else 0) + θ p.1 p.2 s))| ≤
          C₄ * (z ^ 4 + z ^ 3 * √(1 + log (1 + Fintype.card (G × A))) *
            (1 + log (Fintype.card S))) := by
  have hα0 := exponent_pos hk
  obtain ⟨C₂, hC₂, hA2⟩ :=
    exists_partialColoring_of_packing k E (by omega) (2 * (|C| + 1) * 16 ^ (k + E))
  have h78 : (7 / 8 : ℝ) ^ (1 / 2 - 1 / (2 * k) : ℝ) < 1 :=
    rpow_lt_one (by norm_num) (by norm_num) hα0
  obtain ⟨q, hq0, hq1⟩ : ∃ q : ℝ, 0 < q ∧
      1 + q * (7 / 8 : ℝ) ^ (1 / 2 - 1 / (2 * k) : ℝ) ≤ q := by
    refine ⟨1 / (1 - (7 / 8) ^ (1 / 2 - 1 / (2 * k) : ℝ)), one_div_pos.2 (by linarith), ?_⟩
    have := one_div_mul_cancel (sub_pos.2 h78).ne'
    linarith
  obtain ⟨c₁, hc₁0, hc₁2⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ^ 2 = 2 + 1 / η :=
    ⟨√(2 + 1 / η), by positivity, sq_sqrt (by positivity)⟩
  refine ⟨C₂ * q + 8 * (C₂ * c₁), by positivity, fun S G A _ _ _ _ I T hS hpack z hz0 hzρ e he
    θ hθ W => ?_⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
  have hB : (0 : ℝ) < z ^ 6 := by positivity
  let v : G × A → S → ℝ := fun p s =>
    (1 / 2) ^ e p.1 * ((if I p.1 p.2 s then 1 else 0) + θ p.1 p.2 s)
  have hv : ∀ p s, |v p s| ≤ 2 := by
    intro p s
    obtain ⟨a0, a1, -⟩ := hθ p.1 p.2 s
    have h1 : (1 / 2 : ℝ) ^ e p.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (if I p.1 p.2 s then 1 else 0) + θ p.1 p.2 s := by
      split_ifs <;> linarith
    have h3 : (if I p.1 p.2 s then (1 : ℝ) else 0) + θ p.1 p.2 s ≤ 2 := by
      split_ifs <;> linarith
    dsimp only [v]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left h2 h1).trans h3
  set Q : ℝ := √(1 + log (1 + Fintype.card (G × A))) with hQ
  have hQ0 : 0 ≤ Q := sqrt_nonneg _
  have hb0 : 0 < c₁ * z ^ 3 := by positivity
  have hb2 : (c₁ * z ^ 3) ^ 2 = (2 + 1 / η) * z ^ 6 := by rw [mul_pow, hc₁2]; ring
  have hR0 : 0 ≤ C₂ * (c₁ * z ^ 3 * Q) := by positivity
  -- partial colorings of all subsets
  have hpart : ∀ W : Finset S, W.Nonempty → ∃ x : S → ℤ,
      (∀ s, x s = -1 ∨ x s = 0 ∨ x s = 1) ∧ #W ≤ 8 * #{s ∈ W | x s ≠ 0} ∧
        ∀ i, |∑ s ∈ W, x s * v i s| ≤
          C₂ * (#W : ℝ) ^ (1 / 2 - 1 / (2 * k) : ℝ) + C₂ * (c₁ * z ^ 3 * Q) := by
    intro W hW
    obtain ⟨x, hx1, hx2, hx3⟩ := hA2 W (G × A) (fun p s => v p s) (c₁ * z ^ 3) hb0
      (by rw [Fintype.card_coe]; exact hW.card_pos) (fun p s => hv p s) (by
        intro P τ hτ hP
        rw [Fintype.card_coe]
        have h1 : (2 + 1 / η) * z ^ 6 ≤ τ ^ 2 := by
          rw [← hb2]
          exact pow_le_pow_left₀ hb0.le hτ 2
        have h2 : 0 ≤ 1 / η * z ^ 6 := by positivity
        refine card_le_of_separated (by omega) hη hB hpack hθ he W (by linarith) ?_ P ?_
        · have h3 : η * (1 / η * z ^ 6) = z ^ 6 := by field_simp
          rw [← h3]
          exact mul_le_mul_of_nonneg_left (by linarith) hη.le
        · intro p hp p' hp' hne
          have h4 := hP p hp p' hp' hne
          rwa [sum_coe_sort W fun s => (v p s - v p' s) ^ 2] at h4)
    rw [Fintype.card_coe] at hx2 hx3
    obtain ⟨x', h1, h2, h3⟩ := exists_extend W x hx1 hx2
    refine ⟨x', h1, h2, fun i => ?_⟩
    rw [h3, ← mul_add]
    exact hx3 i
  obtain ⟨x, hx1, hx2⟩ :=
    exists_signs_of_partialColorings v hα0.le hC₂.le hR0 hq0.le hq1 hpart W
  refine ⟨x, hx1, fun i => (hx2 i).trans ?_⟩
  have hWn : (#W : ℝ) ≤ Fintype.card S := by exact_mod_cast card_le_univ W
  have h1 : (#W : ℝ) ^ (1 / 2 - 1 / (2 * k) : ℝ) ≤ z ^ 4 := by
    rw [hzρ, rho]
    exact rpow_le_rpow (by positivity) hWn hα0.le
  have hlog := log_nonneg hn1
  have h2 : 1 + log #W ≤ 1 + log (Fintype.card S) := by
    rcases (Nat.cast_nonneg (α := ℝ) #W).eq_or_lt with h | h
    · rw [← h, log_zero, add_zero]
      linarith
    · have := log_le_log h hWn
      linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₂ * q)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * (C₂ * (c₁ * z ^ 3 * Q)))
  have h5 : 0 ≤ 8 * (C₂ * c₁) * z ^ 4 := by positivity
  have h6 : 0 ≤ C₂ * q * (z ^ 3 * Q * (1 + log (Fintype.card S))) := by positivity
  linarith

/-- The logarithmic factors for `|G| ≤ exp (c₀ Λ ^ 2)` rows with `r` letters. -/
private theorem sqrt_log_card_le {c₀ Λ : ℝ} {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hΛ : 1 ≤ Λ)
    (h : log (2 * a) ≤ c₀ * Λ ^ 2) :
    √(1 + log (1 + ((a * r : ℕ) : ℝ))) ≤ √(1 + log r + |c₀|) * Λ := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlogr : 0 ≤ log r := log_nonneg hr1
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity)]
  have h1 : log (1 + ((a * r : ℕ) : ℝ)) ≤ log r + log (2 * a) := by
    rw [← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul ha1 hr1 zero_le_one (by positivity)]
  have h2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have h3 : c₀ * Λ ^ 2 ≤ |c₀| * Λ ^ 2 := by gcongr; exact le_abs_self c₀
  have h4 := mul_le_mul_of_nonneg_left h2 hlogr
  linarith

/-- **Rounding lemma.** If the Boolean rows `I g a` satisfy the packing condition with exponent `k`,
then corrected rows `I g a + θ g a`, with `θ g a` supported on `T g`, are distributed evenly by a
coloring with `r` colors, up to `O(ρ + |T g| / √ρ)`, `ρ = n ^ (1/2 - 1/(2k))`. -/
theorem exists_rounding_of_packingCond (r k E : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (c₀ C η : ℝ)
    (hη : 0 < η) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (S G A : Type) [Fintype S] [DecidableEq S] [Fintype G] [Fintype A] [DecidableEq A]
      (I : G → A → S → Bool) (T : G → Finset S), 0 < Fintype.card S → Fintype.card A = r →
      log (2 * Fintype.card G) ≤ c₀ * log (exp 1 * Fintype.card S) ^ 2 →
      PackingCond k E C η I T → ∀ (U : Finset S) (θ : G → A → S → ℝ),
      (∀ g a s, 0 ≤ θ g a s ∧ θ g a s ≤ 1 ∧ (s ∉ T g → θ g a s = 0)) →
      ∃ χ : S → A, ∀ g a b,
        |∑ s ∈ U with χ s = b, ((if I g a s then 1 else 0) + θ g a s) -
          (1 / r : ℝ) * ∑ s ∈ U, ((if I g a s then 1 else 0) + θ g a s)| ≤
          C' * (rho k (Fintype.card S) + #(T g) / √(rho k (Fintype.card S))) := by
  have hα0 := exponent_pos hk
  obtain ⟨C₄, hC₄, hsig⟩ := exists_signs_of_packingCond k E hk C η hη
  obtain ⟨C₃, hC₃, hA3⟩ := exists_const_coloring_abs_sum_sub_le r hr
  obtain ⟨c₅, hc₅, hc₅0⟩ : ∃ c₅ : ℝ, c₅ = √(1 + log r + |c₀|) ∧ 0 ≤ c₅ :=
    ⟨_, rfl, sqrt_nonneg _⟩
  obtain ⟨c₆, hc₆, hc₆0⟩ : ∃ c₆ : ℝ,
      c₆ = (1 + 2 / ((1 / 2 - 1 / (2 * k) : ℝ) / 4)) ^ 2 ∧ 0 < c₆ := ⟨_, rfl, by positivity⟩
  obtain ⟨D₀, hD₀, hD₀0⟩ : ∃ D₀ : ℝ, D₀ = C₄ * (1 + c₅ * c₆) ∧ 0 < D₀ := ⟨_, rfl, by positivity⟩
  refine ⟨2 * C₃ * D₀, by positivity, fun S G A _ _ _ _ _ I T hS hA hG hpack U θ hθ => ?_⟩
  have hAne : Nonempty A := Fintype.card_pos_iff.1 (hA ▸ hr)
  rcases isEmpty_or_nonempty G with hGe | hGne
  · exact ⟨fun _ => Classical.arbitrary A, fun g => isEmptyElim g⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
  have hn0 : (0 : ℝ) < Fintype.card S := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (Fintype.card S : ℝ) ^ ((1 / 2 - 1 / (2 * k) : ℝ) / 4) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hρ : z ^ 4 = rho k (Fintype.card S) := by
    rw [rho, hz, ← rpow_natCast, ← rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  have hsρ : √(rho k (Fintype.card S)) = z ^ 2 := by
    rw [← hρ, show z ^ 4 = (z ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 1 + log (Fintype.card S) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by have := log_nonneg hn1; linarith
  have hΛe : log (exp 1 * Fintype.card S) = Λ := by
    rw [log_mul (exp_pos _).ne' hn0.ne', log_exp, hΛ]
  have hΛ2 : Λ ^ 2 ≤ c₆ * z := by
    rw [hΛ, hc₆, hz]
    exact one_add_log_sq_le (by positivity) hn1
  choose e he1 he2 using fun g : G =>
    exists_weight (x := 1 + #(T g) / z ^ 6) (by
      have : (0 : ℝ) ≤ #(T g) / z ^ 6 := by positivity
      linarith)
  have hsigns : ∀ W : Finset S, ∃ x : S → ℤ, (∀ s, x s = -1 ∨ x s = 1) ∧ ∀ p : G × A,
      |∑ s ∈ W, x s * ((1 / 2) ^ e p.1 * ((if I p.1 p.2 s then 1 else 0) + θ p.1 p.2 s))| ≤
        D₀ * z ^ 4 := by
    intro W
    obtain ⟨x, hx1, hx2⟩ := hsig S G A I T hS hpack z hz0 hρ e he1 θ hθ W
    refine ⟨x, hx1, fun i => (hx2 i).trans ?_⟩
    rw [hΛe] at hG
    have h1 := sqrt_log_card_le hr (Fintype.card_pos (α := G)) hΛ1 hG
    rw [Fintype.card_prod, hA, ← hΛ]
    rw [← hc₅] at h1
    calc _ ≤ C₄ * (z ^ 4 + z ^ 3 * (c₅ * Λ) * Λ) := by gcongr
      _ = C₄ * (z ^ 4 + z ^ 3 * c₅ * Λ ^ 2) := by ring
      _ ≤ C₄ * (z ^ 4 + z ^ 3 * c₅ * (c₆ * z)) := by gcongr
      _ = _ := by rw [hD₀]; ring
  obtain ⟨χ, hχ⟩ := hA3 S (G × A) A _ (D₀ * z ^ 4) hA (by positivity) hsigns U
  refine ⟨χ, fun g a b => ?_⟩
  have h1 := hχ (g, a) b
  have h2 := he2 g
  have hω0 : (0 : ℝ) < (1 / 2) ^ e g := by positivity
  dsimp only at h1
  rw [← mul_sum, ← mul_sum, mul_left_comm (1 / r : ℝ), ← mul_sub, abs_mul,
    abs_of_pos hω0] at h1
  rw [hsρ, ← hρ, ← final_eq hz0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) h2

end TopComb.Discrepancy
