module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

/-!
# Pairs of families over `𝔽₃` indexed by the nonzero vectors of `𝔽₂⁴`

There are no two families `u`, `v` of vectors in `𝔽₃⁴`, indexed by the nonzero vectors of `𝔽₂⁴`,
such that `det (u a, u b, v c, v d) ≠ 0` for every basis `(a, b, c, d)` of `𝔽₂⁴`. The proof has two
steps. First, `u (a + b)` lies in the span of `u a` and `u b`. Otherwise the determinants with the
columns `u a`, `u b`, `u (a + b)` separate the values of three coordinates of `v` on the cosets of
the span of `a` and `b`, and this is not possible with three values. Second, the seven vectors `u a`
for `a` in a subspace of dimension three would represent the Fano plane over `𝔽₃`.

## Main results

* `TopComb.QuasitoricManifolds.not_exists_mixed_families`: the statement, Lemma 2.1 of
  arXiv:2610.07631.

## References

* S. Choi, H. Jang, *A finite-geometric obstruction and a polytopal separation of Buchstaber
  invariants*, arXiv:2610.07631.
-/

@[expose] public section

open Matrix

namespace TopComb.QuasitoricManifolds

/-- The **mixed condition**: `det (u a, u b, v c, v d) ≠ 0` for every basis `(a, b, c, d)` of
`𝔽₂⁴`. -/
def IsMixedPair (u v : (Fin 4 → ZMod 2) → Fin 4 → ZMod 3) : Prop :=
  ∀ a b c d, LinearIndependent (ZMod 2) ![a, b, c, d] → (of ![u a, u b, v c, v d]).det ≠ 0

variable {u v : (Fin 4 → ZMod 2) → Fin 4 → ZMod 3}

/-! ### Invariance and independence -/

/-- An invertible linear map can be applied to all vectors. -/
theorem IsMixedPair.map (h : IsMixedPair u v) {P : Matrix (Fin 4) (Fin 4) (ZMod 3)}
    (hP : P.det ≠ 0) : IsMixedPair (fun a => u a ᵥ* P) fun a => v a ᵥ* P := by
  intro a b c d hi
  have : of ![u a ᵥ* P, u b ᵥ* P, v c ᵥ* P, v d ᵥ* P] = of ![u a, u b, v c, v d] * P := by
    ext i j
    fin_cases i <;> rfl
  rw [this, det_mul]
  exact mul_ne_zero (h a b c d hi) hP

theorem det_swap {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    (of ![a, b, c, d]).det = (of ![c, d, a, b]).det := by
  simp only [det_succ_row_zero, Fin.sum_univ_succ]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

/-- Interchanging the two vectors in the middle. -/
theorem det_swap_middle {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    (of ![a, b, c, d]).det = -(of ![a, c, b, d]).det := by
  simp only [det_succ_row_zero, Fin.sum_univ_succ]
  simp [Matrix.submatrix, Fin.succAbove]
  ring

theorem det_add_left {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    (of ![a + b, b, c, d]).det = (of ![a, b, c, d]).det := by
  have := det_updateRow_add_self (of ![a, b, c, d]) (i := 0) (j := 1) (by decide)
  rw [← this]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem det_add_right {R : Type*} [CommRing R] (a b c d : Fin 4 → R) :
    (of ![a, a + b, c, d]).det = (of ![a, b, c, d]).det := by
  have := det_updateRow_add_self (of ![a, b, c, d]) (i := 1) (j := 0) (by decide)
  rw [← this, add_comm a b]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem linearIndependent_iff_det_ne_zero {p : ℕ} [Fact p.Prime] (a b c d : Fin 4 → ZMod p) :
    LinearIndependent (ZMod p) ![a, b, c, d] ↔ (of ![a, b, c, d]).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  exact (linearIndependent_row_iff_isUnit (A := of ![a, b, c, d]))

theorem isMixedPair_iff : IsMixedPair u v ↔ ∀ a b c d,
    (of ![a, b, c, d]).det ≠ 0 → (of ![u a, u b, v c, v d]).det ≠ 0 :=
  forall₄_congr fun a b c d => by rw [linearIndependent_iff_det_ne_zero]

/-- The labels can be changed by an invertible linear map. -/
theorem IsMixedPair.comap (h : IsMixedPair u v) {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hM : M.det ≠ 0) : IsMixedPair (fun a => u (a ᵥ* M)) fun a => v (a ᵥ* M) := by
  rw [isMixedPair_iff] at h ⊢
  intro a b c d hi
  refine h _ _ _ _ ?_
  have : of ![a ᵥ* M, b ᵥ* M, c ᵥ* M, d ᵥ* M] = of ![a, b, c, d] * M := by
    ext i j
    fin_cases i <;> rfl
  rw [this, det_mul]
  exact mul_ne_zero hi hM

/-- The two families can be interchanged. -/
theorem IsMixedPair.symm (h : IsMixedPair u v) : IsMixedPair v u := by
  rw [isMixedPair_iff] at h ⊢
  intro a b c d hi
  rw [det_swap]
  exact h _ _ _ _ (by rwa [det_swap] at hi)

/-- The vectors of two distinct labels in the first family are linearly independent. -/
theorem IsMixedPair.linearIndependent (h : IsMixedPair u v) {a b c d : Fin 4 → ZMod 2}
    (hi : (of ![a, b, c, d]).det ≠ 0) : LinearIndependent (ZMod 3) ![u a, u b] := by
  have h₁ := (linearIndependent_iff_det_ne_zero _ _ _ _).mpr (isMixedPair_iff.mp h a b c d hi)
  have h₂ := h₁.comp (Fin.castLE (by omega : 2 ≤ 4)) (Fin.castLE_injective _)
  convert h₂ using 1
  ext i : 1
  fin_cases i <;> rfl

/-! ### The span relation -/

/-- Two disjoint sets of values in `𝔽₃` cannot both have two elements. -/
theorem eq_or_eq_of_forall_ne {α β : Type*} {f : α → ZMod 3} {g : β → ZMod 3}
    (h : ∀ i j, f i ≠ g j) : (∀ i i', f i = f i') ∨ ∀ j j', g j = g j' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, i', hi⟩, j, j', hj⟩ := hcon
  have key : ∀ x x' y y' : ZMod 3, x ≠ x' → y ≠ y' → x ≠ y → x ≠ y' → x' ≠ y →
      ¬ x' ≠ y' := by decide +kernel
  exact key _ _ _ _ hi hj (h i j) (h i j') (h i' j) (h i' j')

/-- Four distinct points of `𝔽₃³` do not lie on a line parallel to an axis. -/
theorem not_injective_of_forall_eq {f : Fin 4 → Fin 3 → ZMod 3} {k : Fin 3}
    (h : ∀ l ≠ k, ∀ i i', f i l = f i' l) : ¬ Function.Injective f := by
  intro hf
  have : Function.Injective fun i => f i k := fun i i' hi => hf (funext fun l => by
    by_cases hl : l = k
    · exact hl ▸ hi
    · exact h l hl i i')
  have := Fintype.card_le_of_injective _ this
  simp [ZMod.card] at this

/-- Two sets of four points of `𝔽₃³` have a common value in some coordinate. -/
theorem exists_apply_eq {f g : Fin 4 → Fin 3 → ZMod 3} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ i j k, f i k = g j k := by
  by_contra hcon
  push Not at hcon
  have h : ∀ k, (∀ i i', f i k = f i' k) ∨ ∀ j j', g j k = g j' k := fun k =>
    eq_or_eq_of_forall_ne fun i j => hcon i j k
  have key : ∀ p q : Fin 3 → Bool, (∀ k, p k = true ∨ q k = true) →
      (∃ k, ∀ l ≠ k, p l = true) ∨ ∃ k, ∀ l ≠ k, q l = true := by decide +kernel
  classical
  rcases key (fun k => decide (∀ i i', f i k = f i' k)) (fun k => decide (∀ j j', g j k = g j' k))
    (fun k => by simpa using h k) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact not_injective_of_forall_eq (fun l hl => by simpa using hk l hl) hf
  · exact not_injective_of_forall_eq (fun l hl => by simpa using hk l hl) hg

/-- The label number `j` in the coset number `i` of the span of the first two coordinate vectors. -/
def cosetLabel (i : Fin 3) (j : Fin 4) : Fin 4 → ZMod 2 :=
  ![![0, 1, 0, 1] j, ![0, 0, 1, 1] j, ![1, 0, 1] i, ![0, 1, 1] i]

theorem det_cosetLabel : ∀ i i' : Fin 3, i ≠ i' → ∀ j j' : Fin 4,
    (of ![![1, 0, 0, 0], ![0, 1, 0, 0], cosetLabel i j, cosetLabel i' j']).det ≠ 0 ∧
    (of ![![1, 0, 0, 0], ![1, 1, 0, 0], cosetLabel i j, cosetLabel i' j']).det ≠ 0 ∧
    (of ![![0, 1, 0, 0], ![1, 1, 0, 0], cosetLabel i j, cosetLabel i' j']).det ≠ 0 := by
  decide +kernel

theorem exists_det_cosetLabel : ∀ (i : Fin 3) (j j' : Fin 4), j ≠ j' → ∃ c d,
    (of ![cosetLabel i j, cosetLabel i j', c, d]).det ≠ 0 := by
  decide +kernel

/-- If the vectors of the labels `e₁`, `e₂`, `e₁ + e₂` are the first three coordinate vectors, the
mixed condition does not hold. -/
theorem IsMixedPair.false_of_coordinates (h : IsMixedPair u v)
    (h₁ : u ![1, 0, 0, 0] = ![1, 0, 0, 0])
    (h₂ : u ![0, 1, 0, 0] = ![0, 1, 0, 0]) (h₃ : u ![1, 1, 0, 0] = ![0, 0, 1, 0]) : False := by
  have hind := h.symm
  rw [isMixedPair_iff] at h
  let f : Fin 3 → Fin 4 → Fin 4 → ZMod 3 := fun i j => v (cosetLabel i j)
  -- the ratio inequalities
  have hr : ∀ i i', i ≠ i' → ∀ j j' (k : Fin 3),
      f i j k.castSucc * f i' j' 3 ≠ f i' j' k.castSucc * f i j 3 := by
    intro i i' hi j j' k he
    obtain ⟨d₁, d₂, d₃⟩ := det_cosetLabel i i' hi j j'
    have k₁ := h _ _ _ _ d₁
    have k₂ := h _ _ _ _ d₂
    have k₃ := h _ _ _ _ d₃
    rw [h₁, h₂] at k₁
    rw [h₁, h₃] at k₂
    rw [h₂, h₃] at k₃
    change (of ![_, _, f i j, f i' j']).det ≠ 0 at k₁ k₂ k₃
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at k₁ k₂ k₃
    fin_cases k
    · change f i j 0 * _ = f i' j' 0 * _ at he
      exact k₃ (by linear_combination he)
    · change f i j 1 * _ = f i' j' 1 * _ at he
      exact k₂ (by linear_combination -he)
    · change f i j 2 * _ = f i' j' 2 * _ at he
      exact k₁ (by linear_combination he)
  -- two cosets without a zero in the last coordinate
  obtain ⟨i, i', hi, hz, hz'⟩ : ∃ i i', i ≠ i' ∧ (∀ j, f i j 3 ≠ 0) ∧ ∀ j, f i' j 3 ≠ 0 := by
    have key : ∀ p : Fin 3 → Bool, (∀ i i', i ≠ i' → ¬ (p i = true ∧ p i' = true)) →
        ∃ i i', i ≠ i' ∧ p i = false ∧ p i' = false := by decide +kernel
    obtain ⟨i, i', hi, h₄, h₅⟩ := key (fun i => decide (∃ j, f i j 3 = 0))
        fun i i' hi ⟨h₄, h₅⟩ => by
      obtain ⟨j, hj⟩ := of_decide_eq_true h₄
      obtain ⟨j', hj'⟩ := of_decide_eq_true h₅
      exact hr i i' hi j j' 0 (by rw [hj, hj', mul_zero, mul_zero])
    exact ⟨i, i', hi, by simpa using h₄, by simpa using h₅⟩
  have hinj : ∀ i, (∀ j, f i j 3 ≠ 0) →
      Function.Injective fun j (k : Fin 3) => f i j k.castSucc / f i j 3 := by
    intro i hz j j' he
    by_contra hj
    obtain ⟨c, d, hd⟩ := exists_det_cosetLabel i j j' hj
    have h₄ := LinearIndependent.pair_iff.mp (hind.linearIndependent hd) (f i j' 3) (-f i j 3) (by
      ext l
      refine Fin.lastCases ?_ (fun k => ?_) l
      · change f i j' 3 * f i j 3 + -f i j 3 * f i j' 3 = 0
        ring
      · have := congrFun he k
        rw [div_eq_div_iff (hz j) (hz j')] at this
        change f i j' 3 * f i j k.castSucc + -f i j 3 * f i j' k.castSucc = 0
        linear_combination this)
    exact hz j' h₄.1
  obtain ⟨j, j', k, he⟩ := exists_apply_eq (hinj i hz) (hinj i' hz')
  rw [div_eq_div_iff (hz j) (hz' j')] at he
  exact hr i i' hi j j' k he

/-- **The span relation** for the first two coordinate vectors. -/
theorem IsMixedPair.not_linearIndependent_coordinates (h : IsMixedPair u v) :
    ¬ LinearIndependent (ZMod 3) ![u ![1, 0, 0, 0], u ![0, 1, 0, 0], u ![1, 1, 0, 0]] := by
  intro hi
  obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank hi (by simp)
  let Q := of ![u ![1, 0, 0, 0], u ![0, 1, 0, 0], u ![1, 1, 0, 0], w]
  have hQ : IsUnit Q.det := by
    rw [isUnit_iff_ne_zero]
    refine (linearIndependent_iff_det_ne_zero _ _ _ _).mp ?_
    convert hw using 1
    ext i : 1
    fin_cases i <;> rfl
  have hrow : ∀ i, Q i ᵥ* Q⁻¹ = (1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) i := fun i => by
    rw [← mul_nonsing_inv Q hQ]
    rfl
  refine (h.map (P := Q⁻¹) ?_).false_of_coordinates ((hrow 0).trans ?_) ((hrow 1).trans ?_)
    ((hrow 2).trans ?_)
  · exact ((isUnit_nonsing_inv_det_iff).mpr hQ).ne_zero
  all_goals decide +kernel

theorem vecMul_of_two {R : Type*} [CommRing R] (a b c d : Fin 4 → R) (x y : R) :
    ![x, y, 0, 0] ᵥ* of ![a, b, c, d] = x • a + y • b := by
  rw [vecMul_eq_sum]
  simp only [Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val, zero_smul, add_zero]
  rfl

/-- **The span relation.** For two labels `a`, `b` that are a part of a basis, `u (a + b)` is a
linear combination of `u a` and `u b`, and both coefficients are nonzero. -/
theorem IsMixedPair.exists_eq_add (h : IsMixedPair u v) {a b c d : Fin 4 → ZMod 2}
    (hi : (of ![a, b, c, d]).det ≠ 0) :
    ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ u (a + b) = x • u a + y • u b := by
  have h₁ : ¬ LinearIndependent (ZMod 3) ![u a, u b, u (a + b)] := by
    have := (h.comap hi).not_linearIndependent_coordinates
    simpa only [vecMul_of_two, one_smul, zero_smul, add_zero, zero_add] using this
  have h₃ : u (a + b) ∈ Submodule.span (ZMod 3) {u a, u b} := by
    by_contra hcon
    refine h₁ ?_
    have := linearIndependent_finSnoc.mpr
      ⟨h.linearIndependent hi, by simpa [Set.pair_comm] using hcon⟩
    convert this using 1
    ext i : 1
    fin_cases i <;> rfl
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp h₃
  have key : ∀ e f : Fin 4 → ZMod 2, (of ![e, f, c, d]).det = (of ![a, b, c, d]).det →
      LinearIndependent (ZMod 3) ![u e, u f] := fun e f he => h.linearIndependent (by rwa [he])
  have h₄ := LinearIndependent.pair_iff.mp (key (a + b) b (det_add_left a b c d))
  have h₅ := LinearIndependent.pair_iff.mp (key a (a + b) (det_add_right a b c d))
  refine ⟨x, y, ?_, ?_, hxy.symm⟩
  · rintro rfl
    exact one_ne_zero (h₄ 1 (-y) (by rw [← hxy]; module)).1
  · rintro rfl
    exact one_ne_zero (h₅ (-x) 1 (by rw [← hxy]; module)).2

/-! ### The Fano plane -/

/-- The determinant of the coordinates of two independent vectors is not zero. -/
theorem det_ne_zero_of_pair {p q s t : Fin 4 → ZMod 3} (h : LinearIndependent (ZMod 3) ![s, t])
    {a b c d : ZMod 3} (hs : s = a • p + b • q) (ht : t = c • p + d • q) : a * d - b * c ≠ 0 := by
  intro h₀
  have h₁ := LinearIndependent.pair_iff.mp h
  obtain ⟨hd, hb⟩ := h₁ d (-b) (by
    have : d • (a • p + b • q) + -b • (c • p + d • q) = (a * d - b * c) • p := by module
    rw [hs, ht, this, h₀, zero_smul])
  obtain ⟨hc, ha⟩ := h₁ c (-a) (by
    have : c • (a • p + b • q) + -a • (c • p + d • q) = -(a * d - b * c) • q := by module
    rw [hs, ht, this, h₀, neg_zero, zero_smul])
  refine one_ne_zero (h₁ 1 0 ?_).1
  rw [hs, neg_eq_zero.mp hb, neg_eq_zero.mp ha]
  module

/-- **There is no mixed pair.** -/
theorem not_isMixedPair (u v : (Fin 4 → ZMod 2) → Fin 4 → ZMod 3) : ¬ IsMixedPair u v := by
  intro h
  have e₁ : ![1, 0, 0, 0] + ![0, 1, 0, 0] = (![1, 1, 0, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have e₂ : ![1, 0, 0, 0] + ![0, 0, 1, 0] = (![1, 0, 1, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have e₃ : ![0, 1, 0, 0] + ![0, 0, 1, 0] = (![0, 1, 1, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have e₄ : ![1, 1, 0, 0] + ![0, 0, 1, 0] = (![1, 1, 1, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have e₅ : ![1, 0, 1, 0] + ![0, 1, 0, 0] = (![1, 1, 1, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have e₆ : ![0, 1, 1, 0] + ![1, 0, 0, 0] = (![1, 1, 1, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have e₇ : ![1, 1, 0, 0] + ![1, 0, 1, 0] = (![0, 1, 1, 0] : Fin 4 → ZMod 2) := by decide +kernel
  have key {a b : Fin 4 → ZMod 2} (h' : ∃ c d, (of ![a, b, c, d]).det ≠ 0) :
      LinearIndependent (ZMod 3) ![u a, u b] := let ⟨_, _, hi⟩ := h'; h.linearIndependent hi
  have key' {a b c : Fin 4 → ZMod 2} (e : a + b = c) (h' : ∃ c d, (of ![a, b, c, d]).det ≠ 0) :
      ∃ x y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ u c = x • u a + y • u b :=
    let ⟨_, _, hi⟩ := h'; e ▸ h.exists_eq_add hi
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := key' e₁ (by decide +kernel)
  obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := key' e₂ (by decide +kernel)
  obtain ⟨x₃, y₃, hx₃, hy₃, h₃⟩ := key' e₃ (by decide +kernel)
  obtain ⟨x₄, y₄, hx₄, hy₄, h₄⟩ := key' e₄ (by decide +kernel)
  obtain ⟨x₅, y₅, hx₅, hy₅, h₅⟩ := key' e₅ (by decide +kernel)
  obtain ⟨x₆, y₆, hx₆, hy₆, h₆⟩ := key' e₆ (by decide +kernel)
  obtain ⟨x₇, y₇, hx₇, hy₇, h₇⟩ := key' e₇ (by decide +kernel)
  have i₁ := key (a := ![1, 0, 0, 0]) (b := ![0, 1, 0, 0]) (by decide +kernel)
  have i₂ := key (a := ![1, 0, 0, 0]) (b := ![0, 0, 1, 0]) (by decide +kernel)
  have i₃ := key (a := ![0, 1, 0, 0]) (b := ![0, 0, 1, 0]) (by decide +kernel)
  have i₄ := key (a := ![0, 0, 1, 0]) (b := ![1, 1, 0, 0]) (by decide +kernel)
  have i₅ := key (a := ![0, 0, 1, 0]) (b := ![1, 0, 1, 0]) (by decide +kernel)
  have i₆ := key (a := ![1, 1, 0, 0]) (b := ![1, 0, 1, 0]) (by decide +kernel)
  have i₇ := key (a := ![1, 0, 0, 0]) (b := ![1, 0, 1, 0]) (by decide +kernel)
  have i₈ := key (a := ![0, 1, 0, 0]) (b := ![1, 0, 1, 0]) (by decide +kernel)
  generalize u ![1, 0, 0, 0] = p at *
  generalize u ![0, 1, 0, 0] = q at *
  generalize u ![0, 0, 1, 0] = r at *
  generalize u ![1, 1, 0, 0] = s at *
  generalize u ![1, 0, 1, 0] = t at *
  generalize u ![0, 1, 1, 0] = w at *
  generalize u ![1, 1, 1, 0] = z at *
  by_cases hr : r ∈ Submodule.span (ZMod 3) (Set.range ![p, q])
  · -- the vectors lie in a plane, which has only four lines through the origin
    obtain ⟨a, b, hr⟩ := Submodule.mem_span_pair.mp (by simpa [Set.pair_comm] using hr)
    have hp : p = (1 : ZMod 3) • p + (0 : ZMod 3) • q := by module
    have hq : q = (0 : ZMod 3) • p + (1 : ZMod 3) • q := by module
    have ht : t = (x₂ + y₂ * a) • p + (y₂ * b) • q := by rw [h₂, ← hr]; module
    have d₂ := det_ne_zero_of_pair i₂ hp hr.symm
    have d₃ := det_ne_zero_of_pair i₃ hq hr.symm
    have d₄ := det_ne_zero_of_pair i₄ hr.symm h₁
    have d₅ := det_ne_zero_of_pair i₅ hr.symm ht
    have d₆ := det_ne_zero_of_pair i₆ h₁ ht
    have d₇ := det_ne_zero_of_pair i₇ hp ht
    have d₈ := det_ne_zero_of_pair i₈ hq ht
    have : ∀ a b x y m n : ZMod 3, x ≠ 0 → y ≠ 0 → 1 * b - 0 * a ≠ 0 → 0 * b - 1 * a ≠ 0 →
        a * y - b * x ≠ 0 → a * n - b * m ≠ 0 → x * n - y * m ≠ 0 → 1 * n - 0 * m ≠ 0 →
        ¬ 0 * n - 1 * m ≠ 0 := by decide +kernel
    exact this _ _ _ _ _ _ hx₁ hy₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
  · -- the vectors span a space of dimension three
    have hi := linearIndependent_finSnoc.mpr ⟨i₁, hr⟩
    have hc : ∀ a b c : ZMod 3, a • p + b • q + c • r = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c habc
      have := Fintype.linearIndependent_iff.mp hi ![a, b, c] (by
        simpa [Fin.sum_univ_succ, Fin.snoc, add_assoc] using habc)
      exact ⟨this 0, this 1, this 2⟩
    obtain ⟨c₁, c₂, c₃⟩ := hc (x₄ * x₁ - x₅ * x₂) (x₄ * y₁ - y₅) (y₄ - x₅ * y₂) (by
      have := h₄.symm.trans h₅
      rw [h₁, h₂, ← sub_eq_zero] at this
      rw [← this]
      module)
    obtain ⟨c₄, c₅, c₆⟩ := hc (x₄ * x₁ - y₆) (x₄ * y₁ - x₆ * x₃) (y₄ - x₆ * y₃) (by
      have := h₄.symm.trans h₆
      rw [h₁, h₃, ← sub_eq_zero] at this
      rw [← this]
      module)
    obtain ⟨c₇, c₈, c₉⟩ := hc (x₇ * x₁ + y₇ * x₂) (x₇ * y₁ - x₃) (y₇ * y₂ - y₃) (by
      have := h₇.symm.trans h₃
      rw [h₁, h₂, ← sub_eq_zero] at this
      rw [← this]
      module)
    have k₁ : x₄ = x₆ * x₇ := mul_right_cancel₀ hy₁ (by linear_combination c₅ - x₆ * c₈)
    have k₂ : x₅ = x₆ * y₇ := mul_right_cancel₀ hy₂ (by linear_combination c₆ - c₃ - x₆ * c₉)
    have k₃ : (2 : ZMod 3) * (x₄ * x₁) = 0 := by
      linear_combination c₁ + x₆ * c₇ + x₁ * k₁ + x₂ * k₂
    exact mul_ne_zero (by decide) (mul_ne_zero hx₄ hx₁) k₃

/-- **Lemma 2.1 of arXiv:2610.07631.** There are no two families `u`, `v` of vectors in `𝔽₃⁴`,
indexed by the nonzero vectors of `𝔽₂⁴`, such that `det (u a, u b, v c, v d) ≠ 0` for every basis
`(a, b, c, d)` of `𝔽₂⁴`. -/
theorem not_exists_mixed_families :
    ¬ ∃ u v : {a : Fin 4 → ZMod 2 // a ≠ 0} → Fin 4 → ZMod 3, ∀ a b c d,
      LinearIndependent (ZMod 2) ![a.1, b.1, c.1, d.1] →
        (of ![u a, u b, v c, v d]).det ≠ 0 := by
  classical
  rintro ⟨u, v, h⟩
  let ext (f : {a : Fin 4 → ZMod 2 // a ≠ 0} → Fin 4 → ZMod 3) (a : Fin 4 → ZMod 2) :
    Fin 4 → ZMod 3 := if ha : a ≠ 0 then f ⟨a, ha⟩ else 0
  refine not_isMixedPair (ext u) (ext v) fun a b c d hi => ?_
  have ha : a ≠ 0 := hi.ne_zero 0
  have hb : b ≠ 0 := hi.ne_zero 1
  have hc : c ≠ 0 := hi.ne_zero 2
  have hd : d ≠ 0 := hi.ne_zero 3
  have e (f : {a : Fin 4 → ZMod 2 // a ≠ 0} → Fin 4 → ZMod 3) {a : Fin 4 → ZMod 2} (ha : a ≠ 0) :
    ext f a = f ⟨a, ha⟩ := dite_eq_left ha
  rw [e u ha, e u hb, e v hc, e v hd]
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hi

end TopComb.QuasitoricManifolds
