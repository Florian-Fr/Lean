module

public import Mathlib.Algebra.Field.ZMod
public import TopComb.Girth.ExtremalNumber
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination

/-!
# Dense graphs without short cycles from finite fields

The bipartite graph of a relation has only even cycles, and its cycles of length `4` and `6` are
configurations of two or three elements on both sides. Two relations given by equations over a
finite field with `q` elements avoid them:

* the points and the lines that are not vertical of the affine plane, `y + b = a x`, with `2 q²`
  vertices, `q³` edges and no cycles of length at most `5`;
* the points and the lines of a part of a generalized quadrangle, `p₂ + l₂ = p₁ l₁` and
  `p₃ + l₃ = p₁ l₂`, with `2 q³` vertices, `q⁴` edges and no cycles of length at most `7`.

With Bertrand's postulate they give the order of `maxEdges ℓ n` for `ℓ = 4, 5` and `ℓ = 6, 7`.

## Main results

* `relGraph r`: the bipartite graph of a relation; `five_lt_egirth_relGraph` and
  `seven_lt_egirth_relGraph`: criteria for the absence of short cycles.
* `card_pow_three_le_maxEdges`, `card_pow_four_le_maxEdges`: the graphs over a finite field.
* `rpow_div_le_maxEdges_five`: `n^(1 + 1/2) / 32 ≤ maxEdges 5 n` for `n ≥ 2`.
* `rpow_div_le_maxEdges_seven`: `n^(1 + 1/3) / 64 ≤ maxEdges 7 n` for `n ≥ 2`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.3, p. 363.
* R. Wenger, *Extremal graphs with no C⁴'s, C⁶'s, or C¹⁰'s*, J. Combin. Theory Ser. B 52 (1991).
-/

public section

open Finset SimpleGraph

namespace TopComb.Girth

/-! ### The bipartite graph of a relation -/

section RelGraph

variable {α β : Type*}

/-- The bipartite graph of a relation `r` between `α` and `β` on the disjoint union. -/
@[expose] def relGraph (r : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl a, .inr b => r a b
    | .inr b, .inl a => r a b
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

variable {r : α → β → Prop}

@[simp] theorem relGraph_adj_inl_inr {a : α} {b : β} : (relGraph r).Adj (.inl a) (.inr b) ↔ r a b :=
  Iff.rfl

@[simp] theorem relGraph_adj_inr_inl {a : α} {b : β} : (relGraph r).Adj (.inr b) (.inl a) ↔ r a b :=
  Iff.rfl

@[simp] theorem not_relGraph_adj_inl_inl {a a' : α} : ¬(relGraph r).Adj (.inl a) (.inl a') := id

@[simp] theorem not_relGraph_adj_inr_inr {b b' : β} : ¬(relGraph r).Adj (.inr b) (.inr b') := id

/-- The two sides colour the graph of a relation. -/
@[expose] def relGraphColoring (r : α → β → Prop) : (relGraph r).Coloring Bool :=
  Coloring.mk Sum.isLeft (by rintro (a | b) (a' | b') h <;> first | exact h.elim | simp)

private theorem three_lt_egirth_relGraph (r : α → β → Prop) :
    ((3 : ℕ) : ℕ∞) < (relGraph r).egirth :=
  lt_egirth_of_coloring (k := 1) (relGraphColoring r)
    (lt_of_lt_of_le (by norm_num) three_le_egirth)

/-- If two different elements of `α` are never related to the same two different elements of `β`,
then the graph of the relation has no cycles of length at most `5`. -/
theorem five_lt_egirth_relGraph
    (h4 : ∀ a a' b b', r a b → r a b' → r a' b → r a' b' → a = a' ∨ b = b') :
    ((5 : ℕ) : ℕ∞) < (relGraph r).egirth := by
  refine lt_egirth_of_coloring (k := 2) (relGraphColoring r) ?_
  have h0 : ((2 * 2 : ℕ) : ℕ∞) < (5 : ℕ) := by exact_mod_cast Nat.lt_succ_self 4
  refine lt_of_lt_of_le h0 (le_egirth.2 fun x w hw => ?_)
  have h1 : 3 < w.length := by
    exact_mod_cast (three_lt_egirth_relGraph r).trans_le hw.egirth_le_length
  by_contra h2
  have h3 : w.length = 4 := by
    have : ¬5 ≤ w.length := fun h => h2 (by exact_mod_cast h)
    omega
  have hs := hw.support_nodup
  match w, h3, hs with
  | .cons (v := x₁) e₁ (.cons (v := x₂) e₂ (.cons (v := x₃) e₃ (.cons e₄ .nil))), _, hs =>
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hs
    obtain ⟨⟨-, h13, -⟩, ⟨-, h20⟩, -⟩ := hs
    rcases x with a | b <;> rcases x₁ with a₁ | b₁ <;> (try exact e₁.elim) <;>
      rcases x₂ with a₂ | b₂ <;> (try exact e₂.elim) <;> rcases x₃ with a₃ | b₃ <;>
      (try exact e₃.elim)
    · rcases h4 a a₂ b₁ b₃ e₁ e₄ e₂ e₃ with rfl | rfl
      exacts [h20 rfl, h13 rfl]
    · rcases h4 a₁ a₃ b b₂ e₁ e₂ e₄ e₃ with rfl | rfl
      exacts [h13 rfl, h20 rfl]

/-- If moreover three different elements of `α` and three different elements of `β` never form a
closed chain of length `6`, then the graph of the relation has no cycles of length at most `7`. -/
theorem seven_lt_egirth_relGraph
    (h4 : ∀ a a' b b', r a b → r a b' → r a' b → r a' b' → a = a' ∨ b = b')
    (h6 : ∀ a₁ a₂ a₃ b₁ b₂ b₃, r a₁ b₁ → r a₂ b₁ → r a₂ b₂ → r a₃ b₂ → r a₃ b₃ → r a₁ b₃ →
      (a₁ = a₂ ∨ a₂ = a₃ ∨ a₃ = a₁) ∨ b₁ = b₂ ∨ b₂ = b₃ ∨ b₃ = b₁) :
    ((7 : ℕ) : ℕ∞) < (relGraph r).egirth := by
  refine lt_egirth_of_coloring (k := 3) (relGraphColoring r) ?_
  have h0 : ((2 * 3 : ℕ) : ℕ∞) < (7 : ℕ) := by exact_mod_cast Nat.lt_succ_self 6
  refine lt_of_lt_of_le h0 (le_egirth.2 fun x w hw => ?_)
  have h1 : 5 < w.length := by
    exact_mod_cast (five_lt_egirth_relGraph h4).trans_le hw.egirth_le_length
  by_contra h2
  have h3 : w.length = 6 := by
    have : ¬7 ≤ w.length := fun h => h2 (by exact_mod_cast h)
    omega
  have hs := hw.support_nodup
  match w, h3, hs with
  | .cons (v := x₁) e₁ (.cons (v := x₂) e₂ (.cons (v := x₃) e₃ (.cons (v := x₄) e₄
      (.cons (v := x₅) e₅ (.cons e₆ .nil))))), _, hs =>
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hs
    obtain ⟨⟨-, h13, -, h15, -⟩, ⟨-, h24, -, h20⟩, ⟨-, h35, -⟩, ⟨-, h40⟩, -⟩ := hs
    rcases x with a | b <;> rcases x₁ with a₁ | b₁ <;> (try exact e₁.elim) <;>
      rcases x₂ with a₂ | b₂ <;> (try exact e₂.elim) <;> rcases x₃ with a₃ | b₃ <;>
      (try exact e₃.elim) <;> rcases x₄ with a₄ | b₄ <;> (try exact e₄.elim) <;>
      rcases x₅ with a₅ | b₅ <;> (try exact e₅.elim)
    · rcases h6 a a₂ a₄ b₁ b₃ b₅ e₁ e₂ e₃ e₄ e₅ e₆ with (rfl | rfl | rfl) | rfl | rfl | rfl
      exacts [h20 rfl, h24 rfl, h40 rfl, h13 rfl, h35 rfl, h15 rfl]
    · rcases h6 a₁ a₃ a₅ b₂ b₄ b e₂ e₃ e₄ e₅ e₆ e₁ with (rfl | rfl | rfl) | rfl | rfl | rfl
      exacts [h13 rfl, h35 rfl, h15 rfl, h24 rfl, h40 rfl, h20 rfl]

/-- The graph of a relation has at least as many edges as there are related pairs in an injective
family. -/
theorem card_le_ncard_edgeSet_relGraph [Finite α] [Finite β] {γ : Type*} [Fintype γ]
    (f : γ → α × β) (hf : Function.Injective f) (h : ∀ c, r (f c).1 (f c).2) :
    Fintype.card γ ≤ (relGraph r).edgeSet.ncard := by
  let g : γ → Sym2 (α ⊕ β) := fun c => s(.inl (f c).1, .inr (f c).2)
  have hg : Function.Injective g := fun c d hcd => hf (by
    have := Sym2.eq_iff.1 hcd
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self, or_false] at this
    exact Prod.ext this.1 this.2)
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hg]
  exact Set.ncard_le_ncard (by rintro _ ⟨c, rfl⟩; exact h c) (Set.toFinite _)

end RelGraph

/-! ### Graphs over a finite field -/

section Field

variable (F : Type*) [Field F] [Fintype F]

/-- **Points and lines of the affine plane.** Over a field with `q` elements the graph of the
relation `y + b = a x` between the points `(x, y)` and the lines `(a, b)` has `2 q²` vertices, `q³`
edges and no cycles of length at most `5`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 363.) -/
theorem card_pow_three_le_maxEdges :
    Fintype.card F ^ 3 ≤ maxEdges 5 (2 * Fintype.card F ^ 2) := by
  let r : F × F → F × F → Prop := fun p l => p.2 + l.2 = l.1 * p.1
  have h1 := card_le_ncard_edgeSet_relGraph (r := r)
    (fun c : F × F × F => ((c.1, c.2.1 * c.1 - c.2.2), c.2)) (by
      rintro ⟨x, a, b⟩ ⟨x', a', b'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1, h.2⟩) (fun c => by simp [r])
  refine le_trans (le_of_eq ?_) (h1.trans (ncard_edgeSet_le_maxEdges _
    (five_lt_egirth_relGraph ?_) (le_of_eq ?_)))
  · simp only [Fintype.card_prod]
    ring
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨a, b⟩ ⟨a', b'⟩ e₁ e₂ e₃ e₄
    simp only [r] at e₁ e₂ e₃ e₄
    have h : (x - x') * (a - a') = 0 := by linear_combination e₂ + e₃ - e₁ - e₄
    rcases mul_eq_zero.1 h with h | h
    · obtain rfl := sub_eq_zero.1 h
      exact .inl (Prod.ext rfl (by linear_combination e₁ - e₃))
    · obtain rfl := sub_eq_zero.1 h
      exact .inr (Prod.ext rfl (by linear_combination e₁ - e₂))
  · simp only [Fintype.card_sum, Fintype.card_prod]
    ring

/-- **A part of a generalized quadrangle.** Over a field with `q` elements the graph of the relation
`p₂ + l₂ = p₁ l₁`, `p₃ + l₃ = p₁ l₂` has `2 q³` vertices, `q⁴` edges and no cycles of length at most
`7`. (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 363.) -/
theorem card_pow_four_le_maxEdges :
    Fintype.card F ^ 4 ≤ maxEdges 7 (2 * Fintype.card F ^ 3) := by
  let r : F × F × F → F × F × F → Prop :=
    fun p l => p.2.1 + l.2.1 = p.1 * l.1 ∧ p.2.2 + l.2.2 = p.1 * l.2.1
  -- a point of a line is given by its first coordinate, a line through a point also
  have hp : ∀ p p' l, r p l → r p' l → p.1 = p'.1 → p = p' := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨a, b, c⟩ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ h
    simp only at h₁ h₂ h₃ h₄ h
    subst h
    exact Prod.ext rfl (Prod.ext (by linear_combination h₁ - h₃) (by linear_combination h₂ - h₄))
  have hl : ∀ p l l', r p l → r p l' → l.1 = l'.1 → l = l' := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ h
    simp only at h₁ h₂ h₃ h₄ h
    subst h
    have hb : b = b' := by linear_combination h₁ - h₃
    subst hb
    exact Prod.ext rfl (Prod.ext rfl (by linear_combination h₂ - h₄))
  have h1 := card_le_ncard_edgeSet_relGraph (r := r)
    (fun c : F × F × F × F =>
      ((c.1, c.1 * c.2.1 - c.2.2.1, c.1 * c.2.2.1 - c.2.2.2), c.2)) (by
      rintro ⟨x, l⟩ ⟨x', l'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1, h.2⟩) (fun c => by simp [r])
  refine le_trans (le_of_eq ?_) (h1.trans (ncard_edgeSet_le_maxEdges _
    (seven_lt_egirth_relGraph ?_ ?_) (le_of_eq ?_)))
  · simp only [Fintype.card_prod]
    ring
  · intro p p' l l' e₁ e₂ e₃ e₄
    have h : (p.1 - p'.1) * (l.1 - l'.1) = 0 := by
      linear_combination e₂.1 + e₃.1 - e₁.1 - e₄.1
    rcases mul_eq_zero.1 h with h | h
    exacts [.inl (hp _ _ _ e₁ e₃ (sub_eq_zero.1 h)), .inr (hl _ _ _ e₁ e₂ (sub_eq_zero.1 h))]
  · intro p₁ p₂ p₃ a b c A₁ A₂ B₁ B₂ C₁ C₂
    have e₁ : (p₁.1 - p₂.1) * (a.1 - c.1) + (p₂.1 - p₃.1) * (b.1 - c.1) = 0 := by
      linear_combination A₂.1 - A₁.1 + B₂.1 - B₁.1 + C₂.1 - C₁.1
    have e₂ : (p₁.1 - p₂.1) * (a.2.1 - c.2.1) + (p₂.1 - p₃.1) * (b.2.1 - c.2.1) = 0 := by
      linear_combination A₂.2 - A₁.2 + B₂.2 - B₁.2 + C₂.2 - C₁.2
    have h : (p₁.1 - p₂.1) * ((p₁.1 - p₃.1) * (a.1 - c.1)) = 0 := by
      linear_combination e₂ - p₃.1 * e₁ - (p₁.1 - p₂.1) * (A₁.1 - C₂.1) -
        (p₂.1 - p₃.1) * (B₂.1 - C₁.1)
    rcases mul_eq_zero.1 h with h | h
    · exact .inl (.inl (hp _ _ _ A₁ A₂ (sub_eq_zero.1 h)))
    rcases mul_eq_zero.1 h with h | h
    · exact .inl (.inr (.inr (hp _ _ _ C₁ C₂ (sub_eq_zero.1 h).symm)))
    · exact .inr (.inr (.inr (hl _ _ _ C₂ A₁ (sub_eq_zero.1 h).symm)))
  · simp only [Fintype.card_sum, Fintype.card_prod]
    ring

end Field

/-! ### All numbers of vertices -/

/-- If for every prime number `q` there are graphs with `2 q^d` vertices, `q^(d+1)` edges and
without cycles of length at most `ℓ`, then there are graphs with a number of edges of the order
`n^(1 + 1/d)` for all `n`. -/
theorem rpow_div_le_maxEdges_of_forall_prime {ℓ d : ℕ} (hd : 1 ≤ d)
    (h : ∀ q : ℕ, q.Prime → q ^ (d + 1) ≤ maxEdges ℓ (2 * q ^ d)) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 + 1 / (d : ℝ)) / 2 ^ (d + 3) ≤ maxEdges ℓ n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set t : ℝ := ((n : ℝ) / 2) ^ (1 / (d : ℝ)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ d = n / 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd0.ne',
      Real.rpow_one]
  have hP : (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ n * (2 * t) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    gcongr
    calc (n : ℝ) ^ (1 / (d : ℝ)) = (2 * (n / 2)) ^ (1 / (d : ℝ)) := by congr 1; ring
      _ = 2 ^ (1 / (d : ℝ)) * t := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 ^ (1 : ℝ) * t := by
        gcongr
        · norm_num
        · rw [div_le_one hd0]
          exact_mod_cast hd
      _ = 2 * t := by rw [Real.rpow_one]
  rw [div_le_iff₀ (by positivity)]
  refine hP.trans ?_
  rcases lt_or_ge t 2 with ht2 | ht2
  · have h1 : (n : ℝ) - 1 ≤ maxEdges ℓ n := by
      have := sub_one_le_maxEdges ℓ n
      rw [sub_le_iff_le_add]
      exact_mod_cast Nat.sub_le_iff_le_add.1 this
    have h8 : (8 : ℝ) ≤ 2 ^ (d + 3) := by
      rw [pow_add]
      nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := d)]
    calc (n : ℝ) * (2 * t) ≤ n * (2 * 2) := by gcongr
      _ ≤ (n - 1) * 8 := by linarith
      _ ≤ _ := mul_le_mul h1 h8 (by norm_num) (Nat.cast_nonneg _)
  · have hm : ⌊t / 2⌋₊ ≠ 0 := (Nat.floor_pos.2 (by linarith)).ne'
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul _ hm
    have hq3 : t / 2 ≤ q := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hq1)
    have hq4 : (q : ℝ) ≤ t := by
      have h1 : (q : ℝ) ≤ 2 * ⌊t / 2⌋₊ := by exact_mod_cast hq2
      linarith [Nat.floor_le (show 0 ≤ t / 2 by positivity)]
    have hq5 : 2 * q ^ d ≤ n := by
      have h1 : (2 : ℝ) * (q : ℝ) ^ d ≤ n := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg q) hq4 d
        linarith
      exact_mod_cast h1
    have h1 : (q : ℝ) ^ (d + 1) ≤ maxEdges ℓ n := by
      exact_mod_cast (h q hq).trans (maxEdges_mono hq5)
    calc (n : ℝ) * (2 * t) = 4 * t ^ (d + 1) := by rw [pow_succ, htd]; ring
      _ = (t / 2) ^ (d + 1) * 2 ^ (d + 3) := by rw [div_pow]; field_simp; ring
      _ ≤ (q : ℝ) ^ (d + 1) * 2 ^ (d + 3) := by gcongr
      _ ≤ _ := by gcongr

/-- **The order of `maxEdges 4 n` and `maxEdges 5 n`:** there are graphs with `n ≥ 2` vertices, at
least `n^(1 + 1/2) / 32` edges and without cycles of length at most `5`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 363.) -/
theorem rpow_div_le_maxEdges_five {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 + 1 / 2 : ℝ) / 32 ≤ maxEdges 5 n := by
  have := rpow_div_le_maxEdges_of_forall_prime (ℓ := 5) one_le_two (fun q hq => by
    have := Fact.mk hq
    simpa using card_pow_three_le_maxEdges (ZMod q)) hn
  norm_num at this ⊢
  exact this

/-- **The order of `maxEdges 6 n` and `maxEdges 7 n`:** there are graphs with `n ≥ 2` vertices, at
least `n^(1 + 1/3) / 64` edges and without cycles of length at most `7`.
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.3, p. 363.) -/
theorem rpow_div_le_maxEdges_seven {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 + 1 / 3 : ℝ) / 64 ≤ maxEdges 7 n := by
  have := rpow_div_le_maxEdges_of_forall_prime (ℓ := 7) (d := 3) (by norm_num) (fun q hq => by
    have := Fact.mk hq
    simpa using card_pow_four_le_maxEdges (ZMod q)) hn
  norm_num at this ⊢
  exact this

end TopComb.Girth
