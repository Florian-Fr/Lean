module

public import TopComb.Tverberg.AlmostEmbedding

@[expose] public section

/-!
# The quantitative topological Radon theorem for linear maps

`(TR_d⁺)` [Sk16, §4] says that for a general position PL map `f : Δ_{d+1} → ℝ^d` the number of
unordered pairs `{x, y}` of points of complementary faces with `f(x) = f(y)` is odd. This file
proves the linear case in its sharp form (`TopComb.linear_radon_unique`): if the vertices
`p_0, …, p_{d+1} ∈ ℝ^d` are in general position (any `d + 1` of them affinely independent), the
linear map `x ↦ ∑ x_v p_v` has **exactly one** such pair. It is the uniqueness half of Radon's
theorem.

The proof is linear algebra. The affine dependences `λ` (`∑ λ_v = 0`, `∑ λ_v p_v = 0`) of the
`p_v` form a line (`TopComb.IsAffRel.eq_smul`), and a nonzero one has no zero coordinate
(`TopComb.IsAffRel.apply_ne_zero`). A pair `(x, y)` with `f(x) = f(y)` on complementary faces
`A`, `Aᶜ` gives the dependence `λ = x − y`, with `A = {λ > 0}`, `x = λ⁺`, `y = λ⁻`; the
normalization `∑ x = 1` and the choice `0 ∈ A` fix `λ`.

## References

* [Sk16] A. Skopenkov, *A user's guide to the topological Tverberg conjecture*, arXiv:1605.05141.
-/

noncomputable section

open Finset TopComb

namespace TopComb

variable {N d : ℕ}

/-- The linear map `Δ_N → ℝ^d`, `x ↦ ∑ x_v p_v`, with vertices `p_v`. -/
def linMap (p : Fin (N + 1) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) : Fin d → ℝ := ∑ v, x v • p v

/-- The points `p_0, …, p_{d+1} ∈ ℝ^d` are in general position: any `d + 1` of them are
affinely independent. -/
def InGenPos (p : Fin (d + 1 + 1) → Fin d → ℝ) : Prop :=
  ∀ w, AffineIndependent ℝ fun v : {v // v ≠ w} => p v.1

/-- Non-vacuity: two points of `ℝ⁰` are in general position. -/
theorem inGenPos_zero (p : Fin (0 + 1 + 1) → Fin 0 → ℝ) : InGenPos p := fun w => by
  have : Subsingleton {v : Fin (0 + 1 + 1) // v ≠ w} :=
    ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
  exact affineIndependent_of_subsingleton ℝ _

/-- `λ` is an affine dependence of the `p_v`: `∑ λ_v = 0` and `∑ λ_v p_v = 0`. -/
def IsAffRel (p : Fin (N + 1) → Fin d → ℝ) (l : Fin (N + 1) → ℝ) : Prop :=
  ∑ v, l v = 0 ∧ ∑ v, l v • p v = 0

theorem IsAffRel.sub {p : Fin (N + 1) → Fin d → ℝ} {l l' : Fin (N + 1) → ℝ} (h : IsAffRel p l)
    (h' : IsAffRel p l') : IsAffRel p (l - l') := by
  refine ⟨?_, ?_⟩
  · simp [sum_sub_distrib, h.1, h'.1]
  · simp [sub_smul, sum_sub_distrib, h.2, h'.2]

theorem IsAffRel.smul {p : Fin (N + 1) → Fin d → ℝ} {l : Fin (N + 1) → ℝ} (h : IsAffRel p l)
    (c : ℝ) : IsAffRel p (c • l) := by
  refine ⟨?_, ?_⟩
  · simp [← mul_sum, h.1]
  · simp [mul_smul, ← smul_sum, h.2]

section Rel

variable {p : Fin (d + 1 + 1) → Fin d → ℝ} {l l' : Fin (d + 1 + 1) → ℝ}

/-- In general position, an affine dependence vanishing at one vertex vanishes. -/
theorem IsAffRel.eq_zero_of_apply_eq_zero (hp : InGenPos p) (h : IsAffRel p l) {w}
    (hw : l w = 0) : l = 0 := by
  have hsR : ∑ v : {v // v ≠ w}, l v.1 = 0 := by
    have := Fintype.sum_eq_add_sum_subtype_ne l w
    rw [hw, zero_add, h.1] at this
    exact this.symm
  have hsV : ∑ v : {v // v ≠ w}, l v.1 • p v.1 = 0 := by
    have := Fintype.sum_eq_add_sum_subtype_ne (fun v => l v • p v) w
    rw [hw, zero_smul, zero_add, h.2] at this
    exact this.symm
  have := (affineIndependent_iff.1 (hp w)) univ (fun v => l v.1) hsR hsV
  funext v
  by_cases hv : v = w
  · subst hv; exact hw
  · exact this ⟨v, hv⟩ (mem_univ _)

/-- In general position, a nonzero affine dependence has no zero coordinate. -/
theorem IsAffRel.apply_ne_zero (hp : InGenPos p) (h : IsAffRel p l) (hne : l ≠ 0) (w) :
    l w ≠ 0 :=
  fun hw => hne (h.eq_zero_of_apply_eq_zero hp hw)

/-- In general position, the affine dependences form a line. -/
theorem IsAffRel.eq_smul (hp : InGenPos p) (h : IsAffRel p l) (h' : IsAffRel p l')
    (h0 : l 0 ≠ 0) : l' = (l' 0 / l 0) • l := by
  have hm := (h.smul (l' 0)).sub (h'.smul (l 0))
  have hz := hm.eq_zero_of_apply_eq_zero hp (w := 0) (by simp [mul_comm])
  funext v
  have := congrFun hz v
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  field_simp
  linarith

/-- `d + 2` points of `ℝ^d` have a nonzero affine dependence. -/
theorem exists_isAffRel (p : Fin (d + 1 + 1) → Fin d → ℝ) : ∃ l, IsAffRel p l ∧ l ≠ 0 := by
  have hni : ¬ AffineIndependent ℝ p := fun hi => by
    have := hi.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    simp at this h2
    omega
  rw [affineIndependent_iff] at hni
  push Not at hni
  obtain ⟨s, w, hs, hsum, e, he, hwe⟩ := hni
  refine ⟨fun v => if v ∈ s then w v else 0, ⟨?_, ?_⟩, fun h0 => hwe ?_⟩
  · simpa [sum_ite_mem] using hs
  · simpa [ite_smul, sum_ite_mem] using hsum
  · simpa [he] using congrFun h0 e

end Rel

/-! ### The theorem -/

section Radon

variable {p : Fin (d + 1 + 1) → Fin d → ℝ}

/-- A *Radon pair* for `p`: a face `A ∋ 0` of `Δ_{d+1}` and points `x ∈ A`, `y ∈ Aᶜ` with the
same image under the linear map. -/
def IsRadonPair (p : Fin (d + 1 + 1) → Fin d → ℝ)
    (q : Finset (Fin (d + 1 + 1)) × (Fin (d + 1 + 1) → ℝ) × (Fin (d + 1 + 1) → ℝ)) : Prop :=
  0 ∈ q.1 ∧ q.2.1 ∈ face q.1 ∧ q.2.2 ∈ face q.1ᶜ ∧ linMap p q.2.1 = linMap p q.2.2

/-- A Radon pair is determined by the dependence `λ = x − y`: `A = {λ > 0}`, `x = λ⁺`,
`y = λ⁻`. -/
theorem IsRadonPair.spec (hp : InGenPos p) {q} (hq : IsRadonPair p q) :
    IsAffRel p (q.2.1 - q.2.2) ∧ (∀ v, v ∈ q.1 ↔ 0 < (q.2.1 - q.2.2) v) ∧
      (∀ v, q.2.1 v = max ((q.2.1 - q.2.2) v) 0) ∧ ∀ v, q.2.2 v = max (-(q.2.1 - q.2.2) v) 0 := by
  obtain ⟨A, x, y⟩ := q
  obtain ⟨h0, ⟨⟨hx0, hx1⟩, hxA⟩, ⟨⟨hy0, hy1⟩, hyA⟩, hxy⟩ := hq
  simp only at h0 hxA hyA hxy hx0 hx1 hy0 hy1 ⊢
  have hxo : ∀ v, v ∉ A → x v = 0 := fun v hv => by
    by_contra h; exact hv (hxA (mem_supp.2 h))
  have hyo : ∀ v, v ∈ A → y v = 0 := fun v hv => by
    by_contra h; exact mem_compl.1 (hyA (mem_supp.2 h)) hv
  have hrel : IsAffRel p (x - y) := by
    refine ⟨by simp [sum_sub_distrib, hx1, hy1], ?_⟩
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
    exact sub_eq_zero.2 hxy
  have hne : x - y ≠ 0 := by
    intro h
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := x) (by rw [hx1]; simp)
    have hvA : v ∈ A := by by_contra hc; exact hv (hxo v hc)
    have := congrFun h v
    simp [hyo v hvA] at this
    exact hv this
  have hnz := hrel.apply_ne_zero hp hne
  have hpos : ∀ v, v ∈ A ↔ 0 < (x - y) v := fun v => by
    by_cases hv : v ∈ A
    · simp only [hv, true_iff, Pi.sub_apply, hyo v hv, sub_zero]
      exact (hx0 v).lt_of_ne' (by simpa [hyo v hv] using hnz v)
    · simp only [hv, false_iff, Pi.sub_apply, hxo v hv, zero_sub, not_lt, neg_nonpos]
      exact hy0 v
  refine ⟨hrel, hpos, fun v => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ A
    · simp [hyo v hv, hx0 v]
    · simp [hxo v hv, hy0 v]
  · by_cases hv : v ∈ A
    · simp [hyo v hv, hx0 v]
    · simp [hxo v hv, hy0 v]

/-- **The quantitative topological Radon theorem for linear maps** [Sk16, §4, `(TR_d⁺)`,
linear case]: if `p_0, …, p_{d+1} ∈ ℝ^d` are in general position, there is exactly one Radon
pair, i.e. exactly one unordered pair `{x, y}` of points of complementary faces of `Δ_{d+1}` with
`∑ x_v p_v = ∑ y_v p_v`. -/
theorem linear_radon_unique (hp : InGenPos p) : ∃! q, IsRadonPair p q := by
  -- existence
  obtain ⟨l₀, hl₀, hne₀⟩ := exists_isAffRel p
  have hl₀0 : l₀ 0 ≠ 0 := hl₀.apply_ne_zero hp hne₀ 0
  set l₁ := l₀ 0 • l₀ with hl₁
  have hl₁0 : 0 < l₁ 0 := by simp [hl₁, mul_self_pos.2 hl₀0]
  set S := ∑ v, max (l₁ v) 0 with hS
  have hSpos : 0 < S :=
    lt_of_lt_of_le (lt_max_of_lt_left hl₁0) (single_le_sum (f := fun v => max (l₁ v) 0)
      (fun v _ => le_max_right _ _) (mem_univ 0))
  set l := S⁻¹ • l₁ with hl
  have hrel : IsAffRel p l := (hl₀.smul _).smul _
  have hmax : ∀ c : ℝ, 0 < c → ∀ a : ℝ, max (c * a) 0 = c * max a 0 := fun c hc a => by
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
  have hsx : ∑ v, max (l v) 0 = 1 := by
    simp only [hl, Pi.smul_apply, smul_eq_mul, hmax _ (inv_pos.2 hSpos), ← mul_sum, ← hS]
    exact inv_mul_cancel₀ hSpos.ne'
  have hdec : ∀ a : ℝ, max a 0 - max (-a) 0 = a := fun a => by
    rcases le_total a 0 with h | h <;> simp [h]
  have hsy : ∑ v, max (-l v) 0 = 1 := by
    have : ∑ v, (max (l v) 0 - max (-l v) 0) = 0 := by simpa [hdec] using hrel.1
    rw [sum_sub_distrib, hsx] at this
    linarith
  let q₀ : Finset (Fin (d + 1 + 1)) × (Fin (d + 1 + 1) → ℝ) × (Fin (d + 1 + 1) → ℝ) :=
    (univ.filter fun v => 0 < l v, fun v => max (l v) 0, fun v => max (-l v) 0)
  have hq₀ : IsRadonPair p q₀ := by
    refine ⟨?_, ⟨⟨fun v => le_max_right _ _, hsx⟩, fun v hv => ?_⟩,
      ⟨⟨fun v => le_max_right _ _, hsy⟩, fun v hv => ?_⟩, ?_⟩
    · simp only [q₀, mem_filter, mem_univ, true_and, hl, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 hSpos) hl₁0
    · simp only [q₀, mem_filter, mem_univ, true_and]
      by_contra h
      exact mem_supp.1 hv (max_eq_right (not_lt.1 h))
    · simp only [q₀, mem_compl, mem_filter, mem_univ, true_and, not_lt]
      by_contra h
      exact mem_supp.1 hv (max_eq_right (by linarith))
    · simp only [linMap, q₀]
      rw [← sub_eq_zero, ← sum_sub_distrib]
      simp only [← sub_smul, hdec]
      exact hrel.2
  refine ⟨q₀, hq₀, fun q hq => ?_⟩
  -- uniqueness: both are determined by their dependences, which agree
  obtain ⟨hr, hA, hx, hy⟩ := hq.spec hp
  obtain ⟨hr₀, hA₀, hx₀, hy₀⟩ := hq₀.spec hp
  set m := q.2.1 - q.2.2
  set m₀ := q₀.2.1 - q₀.2.2
  have hm0 : 0 < m 0 := (hA 0).1 hq.1
  have hm₀0 : 0 < m₀ 0 := (hA₀ 0).1 hq₀.1
  have heq := hr.eq_smul hp hr₀ hm0.ne'
  set c := m₀ 0 / m 0
  have hc : 0 < c := div_pos hm₀0 hm0
  have hc1 : c = 1 := by
    have h1 : ∑ v, q₀.2.1 v = 1 := hq₀.2.1.1.2
    have h2 : ∑ v, q.2.1 v = 1 := hq.2.1.1.2
    simp only [hx₀, heq, Pi.smul_apply, smul_eq_mul, hmax c hc, ← mul_sum] at h1
    simp only [hx] at h2
    rw [h2, mul_one] at h1
    exact h1
  rw [hc1, one_smul] at heq
  obtain ⟨A, x, y⟩ := q
  obtain ⟨A₀, x₀, y₀⟩ := q₀
  simp only at hA hx hy hA₀ hx₀ hy₀ heq m m₀ ⊢
  have hxx : x = x₀ := funext fun v => by rw [hx v, hx₀ v, heq]
  have hyy : y = y₀ := funext fun v => by rw [hy v, hy₀ v, heq]
  have hAA : A = A₀ := by ext v; rw [hA v, hA₀ v, heq]
  rw [hxx, hyy, hAA]

end Radon

end TopComb
