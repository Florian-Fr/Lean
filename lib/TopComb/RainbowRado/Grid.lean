module

public import TopComb.RainbowRado.Counting
public import TopComb.RainbowRado.Plane

/-! # Many small solutions from two positive directions -/

@[expose] public section

namespace TopComb.RainbowRado
open Finset Matrix

variable {ρ ι : Type*} [Fintype ι] {A : Matrix ρ ι ℚ} {k N : ℕ}

omit [Fintype ι] in
/-- Two independent rows give an injective map on the parameter grid. -/
theorem parameter_injective (x y : ι → ℕ) {i j : ι}
    (h : x i * y j ≠ x j * y i) : Function.Injective
      (fun p : ℕ × ℕ => (p.1 * x i + p.2 * y i, p.1 * x j + p.2 * y j)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ he
  have e₁ : (a : ℤ) * x i + b * y i = c * x i + d * y i := by
    exact_mod_cast (Prod.mk.inj he).1
  have e₂ : (a : ℤ) * x j + b * y j = c * x j + d * y j := by
    exact_mod_cast (Prod.mk.inj he).2
  have hn : (x i : ℤ) * y j - x j * y i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  apply Prod.ext
  · suffices (a : ℤ) = c by exact_mod_cast this
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    linarith only [congrArg (· * (y j : ℤ)) e₁, congrArg (· * (y i : ℤ)) e₂]
  · suffices (b : ℤ) = d by exact_mod_cast this
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    linarith only [congrArg (· * (x i : ℤ)) e₂, congrArg (· * (x j : ℤ)) e₁]

theorem grid_bound {t L k N m d : ℕ} (ht : 0 < t) (hL : 0 < L) (hk : 0 < k)
    (hN : N ≤ 2 * t * L)
    (hm : (m : ℝ) ≤ (2 * ((d : ℝ) + 1) * L)⁻¹ * N / Real.sqrt k) :
    (d * d - d) * (k * m ^ 2) < 2 * t ^ 2 := by
  have hk' : 0 < Real.sqrt k := by positivity
  have h₁ := (le_div_iff₀ hk').mp hm
  rw [inv_mul_eq_div] at h₁
  have h₂ := (le_div_iff₀ (by positivity)).mp h₁
  have hN' : (N : ℝ) ≤ 2 * t * L := by exact_mod_cast hN
  have h₃ : (d : ℝ) * Real.sqrt k * m ≤ t := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 * L)
    linarith [show (0 : ℝ) ≤ (m : ℝ) * Real.sqrt k * L by positivity]
  have h₄ : (d : ℝ) * d * (k * (m : ℝ)^2) ≤ (t : ℝ)^2 := by
    have he := pow_le_pow_left₀ (by positivity) h₃ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (d : ℝ)] at he
    linarith
  have h₅ : d * d * (k * m ^ 2) ≤ t ^ 2 := by exact_mod_cast h₄
  exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans h₅)
    (by nlinarith)

/-- A finite-interval estimate uniform in the number of colors. Surjectivity is
unnecessary when the length is bounded below directly. -/
theorem small_classes (h : (∃ x, Positive A x) ∧ Separates A) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∀ {k N : ℕ}, 0 < k → L ≤ N →
      ∀ c : ℕ → Fin k, (∀ i, (#(part N c i) : ℝ) ≤ C * N / Real.sqrt k) → Rainbow A N c := by
  classical
  obtain ⟨⟨x, hx⟩, hs⟩ := h
  obtain ⟨y, hy, hxy⟩ := directions hx hs
  let L := univ.sup (fun i => x i + y i) + 1
  have hL : 0 < L := Nat.succ_pos _
  let d := Fintype.card ι
  refine ⟨(2 * ((d : ℝ) + 1) * L)⁻¹, L, by positivity, ?_⟩
  intro k N hk hN c hc
  by_contra hn
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨a, -, ha⟩ := univ.exists_max_image (fun i => #(part N c i)) univ_nonempty
  let t := N / L
  have ht : 0 < t := Nat.div_pos hN hL
  have hNt : N ≤ 2 * t * L := by
    have h₁ : N < t * L + L := Nat.lt_div_mul_add hL
    have h₂ : L ≤ t * L := le_mul_of_one_le_left hL.le ht
    linarith
  let s := Icc 1 t ×ˢ Icc 1 t
  let v := fun (p : ℕ × ℕ) i => p.1 * x i + p.2 * y i
  have hv (p) (hp : p ∈ s) : Positive A (v p) ∧ ∀ i, v p i ≤ N := by
    obtain ⟨hu, hw⟩ := mem_product.mp hp
    obtain ⟨hu₁, hu₂⟩ := mem_Icc.mp hu
    obtain ⟨-, hw₂⟩ := mem_Icc.mp hw
    refine ⟨⟨fun i => Nat.add_pos_left (Nat.mul_pos hu₁ (hx.1 i)) _, ?_⟩, fun i => ?_⟩
    · have he : (fun i => (v p i : ℚ)) =
          (p.1 : ℚ) • (fun i => (x i : ℚ)) + (p.2 : ℚ) • (fun i => (y i : ℚ)) := by
        ext i
        simp [v]
      rw [he, mulVec_add, mulVec_smul, mulVec_smul, hx.2, hy.2]
      simp
    · have hb : x i + y i ≤ L := le_trans
        (le_sup (f := fun j => x j + y j) (mem_univ i)) (Nat.le_succ _)
      calc
        _ ≤ t * x i + t * y i := Nat.add_le_add (Nat.mul_le_mul_right _ hu₂)
          (Nat.mul_le_mul_right _ hw₂)
        _ = t * (x i + y i) := (Nat.mul_add ..).symm
        _ ≤ t * L := Nat.mul_le_mul_left _ hb
        _ ≤ N := Nat.div_mul_le_self _ _
  have he := collision_bound s v hv (fun i j hij => parameter_injective x y (hxy i j hij))
    c (fun i => ha i (mem_univ i)) hn
  rw [show #s = t ^ 2 by simp [s, card_product, Nat.card_Icc, sq]] at he
  exact (grid_bound ht hL hk hNt (hc a)).not_ge he

end TopComb.RainbowRado
