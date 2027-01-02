import SphericalRips.RipsStationary

/-!
# The two-layer triangular stack at the nonagon scale (Lemma `lem:stack`)

Let `a = a_9`, `h = √((1-2a)/3)`, `z` the north pole and `f₀, f₁, f₂` regular-triangle
directions perpendicular to `z`. The seven points
```
  uᵢ = R_u fᵢ + h z,   vᵢ = R_v fᵢ - a z,   z,      R_u = √(1-h²), R_v = √(1-a²),
```
form the classical two-layer triangular stack. Because `a_9` is the root of
`3a³ + 9a² - 3a - 1` (`aP_nine_cubic`), `R_u R_v / 2 = a(1-h)`, the tight pairs are
`(uᵢ,uⱼ)`, `(uᵢ,vⱼ)` (`i ≠ j`) and `(z,vᵢ)`, all other pairs have inner product `> -a`, and the
stack carries the positive stress `B = 1` (cross pairs), `A = a(1-h)/(h(1+a))` (upper triangle),
`C = 2(a²-h)/(1-a²)` (apex to lower triangle). Hence `r_9` is a stationary diameter of `S²`
realized also by a seven-site support, not only by the regular nonagon pyramid.

We use the rational expression `h = (9a²-2a-1)/(6a²)`, equal to `√((1-2a)/3)` at `a = a_9`
(`stackH_sq`).
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

theorem inner_three (a b c d e f : ℝ) :
    ⟪!₂[a, b, c], !₂[d, e, f]⟫ = a * d + b * e + c * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-! ## Scalars -/

/-- `h = (9a²-2a-1)/(6a²)` at `a = a_9`. -/
def stackH : ℝ := (9 * aP 9 ^ 2 - 2 * aP 9 - 1) / (6 * aP 9 ^ 2)
/-- `R_v = √(1-a²)`. -/
def stackRv : ℝ := √(1 - aP 9 ^ 2)
/-- `R_u = 2a(1-h)/R_v`. -/
def stackRu : ℝ := 2 * aP 9 * (1 - stackH) / stackRv
/-- Upper-triangle stress weight. -/
def stackA : ℝ := aP 9 * (1 - stackH) / (stackH * (1 + aP 9))
/-- Apex-to-lower-triangle stress weight. -/
def stackC : ℝ := 2 * (aP 9 ^ 2 - stackH) / (1 - aP 9 ^ 2)

theorem a9_bounds : 12 / 25 < aP 9 ∧ aP 9 < 49 / 100 := twelve_div_lt_aP_nine

theorem stackH_mul : stackH * (6 * aP 9 ^ 2) = 9 * aP 9 ^ 2 - 2 * aP 9 - 1 := by
  have := a9_bounds.1
  unfold stackH; field_simp

theorem stackH_pos : 0 < stackH := by
  obtain ⟨h1, h2⟩ := a9_bounds
  unfold stackH; apply div_pos _ (by positivity); nlinarith

theorem stackH_lt : stackH < aP 9 ^ 2 := by
  obtain ⟨h1, h2⟩ := a9_bounds
  have hm := stackH_mul
  have : 0 < 6 * aP 9 ^ 2 := by positivity
  nlinarith [sq_nonneg (aP 9 ^ 2), mul_pos this this]

theorem stackH_sq : 3 * stackH ^ 2 = 1 - 2 * aP 9 := by
  obtain ⟨h1, h2⟩ := a9_bounds
  have hm := stackH_mul
  have hc := aP_nine_cubic
  have hpos : 0 < 6 * aP 9 ^ 2 := by positivity
  have : (3 * stackH ^ 2 - (1 - 2 * aP 9)) * (6 * aP 9 ^ 2) ^ 2 = 0 := by
    have e : (stackH * (6 * aP 9 ^ 2)) ^ 2 = (9 * aP 9 ^ 2 - 2 * aP 9 - 1) ^ 2 := by rw [hm]
    linear_combination 3 * e + 3 * (8 * aP 9 ^ 2 - aP 9 - 1) * hc
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h (by positivity)

theorem stackRv_sq : stackRv ^ 2 = 1 - aP 9 ^ 2 := by
  obtain ⟨h1, h2⟩ := a9_bounds
  unfold stackRv; rw [Real.sq_sqrt (by nlinarith)]

theorem stackRv_pos : 0 < stackRv := by
  obtain ⟨h1, h2⟩ := a9_bounds
  unfold stackRv; exact Real.sqrt_pos.mpr (by nlinarith)

theorem stackRu_mul_Rv : stackRu * stackRv = 2 * aP 9 * (1 - stackH) := by
  unfold stackRu; field_simp [stackRv_pos.ne']

theorem stackRu_sq : stackRu ^ 2 + stackH ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := a9_bounds
  have hR := stackRu_mul_Rv
  have hv := stackRv_sq
  have hs := stackH_sq
  have hc := aP_nine_cubic
  have hm := stackH_mul
  have hv0 := stackRv_pos
  -- `(R_u R_v)² = 4a²(1-h)²` and `R_v² = 1 - a²`
  have key : (stackRu ^ 2 + stackH ^ 2 - 1) * (1 - aP 9 ^ 2) = 0 := by
    have e : (stackRu * stackRv) ^ 2 = (2 * aP 9 * (1 - stackH)) ^ 2 := by rw [hR]
    have e2 : stackRu ^ 2 * (1 - aP 9 ^ 2) = 4 * aP 9 ^ 2 * (1 - stackH) ^ 2 := by
      rw [← hv]; linear_combination e
    -- reduce `h` using `6a² h = 9a² - 2a - 1` and `3h² = 1 - 2a`
    linear_combination e2 + (3 * aP 9 ^ 2 + 1) / 3 * hs + (-4 / 3 : ℝ) * hm
      + (-2 / 3 : ℝ) * hc
  rcases mul_eq_zero.mp key with h | h
  · linarith
  · nlinarith

theorem stackA_rel : stackA * (stackH * (1 + aP 9)) = aP 9 * (1 - stackH) := by
  have := stackH_pos; have := a9_bounds.1
  unfold stackA; field_simp

theorem stackA_pos : 0 < stackA := by
  have h0 := stackH_pos; have h1 := a9_bounds.1; have h2 := a9_bounds.2
  have : stackH < 1 := by nlinarith [stackH_lt]
  unfold stackA; apply div_pos <;> [nlinarith; positivity]

theorem stackC_rel : stackC * (1 - aP 9 ^ 2) = 2 * (aP 9 ^ 2 - stackH) := by
  have h1 := a9_bounds.1; have h2 := a9_bounds.2
  unfold stackC; field_simp [(by nlinarith : (0 : ℝ) < 1 - aP 9 ^ 2).ne']

theorem stackC_pos : 0 < stackC := by
  have h1 := a9_bounds.1; have h2 := a9_bounds.2; have := stackH_lt
  unfold stackC; apply div_pos <;> nlinarith

/-- The horizontal equilibrium identity at an upper site. -/
theorem stack_upper_horizontal :
    stackA * stackRu + stackRv = 2 * aP 9 * (stackA + 1) * stackRu := by
  have h0 := stackH_pos; have h1 := a9_bounds.1
  have hv0 := stackRv_pos
  have hT : (2 * aP 9 * stackA * (1 - stackH) + (1 - aP 9 ^ 2)
      - 4 * aP 9 ^ 2 * (stackA + 1) * (1 - stackH)) * (stackH * (1 + aP 9) * 6 * aP 9 ^ 2)
      = 0 := by
    have hA := stackA_rel; have hs := stackH_sq; have hm := stackH_mul
    have hc := aP_nine_cubic
    linear_combination (12 * aP 9 ^ 3 * (2 * aP 9 * stackH - 2 * aP 9 - stackH + 1)) * hA
      + (12 * aP 9 ^ 4) * hs + (3 * aP 9 ^ 3 - 9 * aP 9 ^ 2 + aP 9 + 1) * hm
      + (1 - 7 * aP 9 ^ 2) * hc
  have hT' : 2 * aP 9 * stackA * (1 - stackH) + (1 - aP 9 ^ 2)
      - 4 * aP 9 ^ 2 * (stackA + 1) * (1 - stackH) = 0 := by
    rcases mul_eq_zero.mp hT with h | h
    · exact h
    · exact absurd h (by positivity)
  have hR := stackRu_mul_Rv; have hv := stackRv_sq
  have : (stackA * stackRu + stackRv - 2 * aP 9 * (stackA + 1) * stackRu) * stackRv = 0 := by
    linear_combination (stackA - 2 * aP 9 * (stackA + 1)) * hR + hv + hT'
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hv0.ne'

/-! ## The configuration -/

/-- Regular triangle directions in the horizontal plane. -/
def triDir : Fin 3 → Eu 3 := ![!₂[1, 0, 0], !₂[-1 / 2, √3 / 2, 0], !₂[-1 / 2, -(√3 / 2), 0]]

/-- The north pole. -/
def zN : Eu 3 := !₂[0, 0, 1]

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem tri0 : triDir 0 = !₂[1, 0, 0] := rfl
theorem tri1 : triDir 1 = !₂[-1 / 2, √3 / 2, 0] := rfl
theorem tri2 : triDir 2 = !₂[-1 / 2, -(√3 / 2), 0] := rfl

theorem inner_triDir (i j : Fin 3) : ⟪triDir i, triDir j⟫ = if i = j then 1 else -1 / 2 := by
  have := sqrt3_sq
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, tri0, tri1, tri2,
      inner_three] <;> norm_num <;> nlinarith

theorem inner_triDir_zN (i : Fin 3) : ⟪triDir i, zN⟫ = 0 := by
  fin_cases i <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, tri0, tri1, tri2, zN,
      inner_three] <;> norm_num

theorem inner_zN_triDir (i : Fin 3) : ⟪zN, triDir i⟫ = 0 := by
  rw [real_inner_comm]; exact inner_triDir_zN i

theorem inner_zN_zN : ⟪zN, zN⟫ = 1 := by rw [zN, inner_three]; norm_num

theorem sum_triDir : ∑ i, triDir i = 0 := by
  simp only [Fin.sum_univ_three, tri0, tri1, tri2]
  ext k; fin_cases k <;> simp; ring

/-- The point `p fᵢ + q z`. -/
def stackPt (p q : ℝ) (i : Fin 3) : Eu 3 := p • triDir i + q • zN

theorem inner_stackPt (p q r s : ℝ) (i j : Fin 3) :
    ⟪stackPt p q i, stackPt r s j⟫ = p * r * (if i = j then 1 else -1 / 2) + q * s := by
  simp only [stackPt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_triDir, inner_triDir_zN, inner_zN_triDir, inner_zN_zN]
  ring

theorem inner_stackPt_zN (p q : ℝ) (i : Fin 3) : ⟪stackPt p q i, zN⟫ = q := by
  simp only [stackPt, inner_add_left, real_inner_smul_left, inner_triDir_zN, inner_zN_zN]; ring

theorem inner_zN_stackPt (p q : ℝ) (i : Fin 3) : ⟪zN, stackPt p q i⟫ = q := by
  rw [real_inner_comm]; exact inner_stackPt_zN p q i

theorem sum_stackPt (p q : ℝ) : ∑ j, stackPt p q j = (3 * q) • zN := by
  rw [Fin.sum_univ_three]
  simp only [stackPt]
  have h := sum_triDir
  rw [Fin.sum_univ_three] at h
  have : p • triDir 0 + q • zN + (p • triDir 1 + q • zN) + (p • triDir 2 + q • zN)
      = p • (triDir 0 + triDir 1 + triDir 2) + (3 * q) • zN := by module
  rw [this, h, smul_zero, zero_add]

theorem sum_ite_ne_smul (c : ℝ) (g : Fin 3 → Eu 3) (i : Fin 3) :
    ∑ j, (if i = j then 0 else c) • g j = c • (∑ j, g j - g i) := by
  have e : ∀ j, (if i = j then 0 else c) • g j = c • g j - (if i = j then c • g j else 0) := by
    intro j; split_ifs <;> simp
  simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, smul_sub, smul_sum]

theorem sum_ite_ne (c : ℝ) (i : Fin 3) : ∑ j : Fin 3, (if i = j then 0 else c) = 2 * c := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Index type: upper triangle, lower triangle, apex. -/
abbrev StackIdx := Fin 3 ⊕ (Fin 3 ⊕ Unit)

/-- The two-layer triangular stack. -/
def stack : StackIdx → Eu 3
  | .inl i => stackPt stackRu stackH i
  | .inr (.inl i) => stackPt stackRv (-aP 9) i
  | .inr (.inr _) => zN

/-- Its stress. -/
def stackW : StackIdx → StackIdx → ℝ
  | .inl i, .inl j => if i = j then 0 else stackA
  | .inl i, .inr (.inl j) => if i = j then 0 else 1
  | .inr (.inl i), .inl j => if i = j then 0 else 1
  | .inr (.inl _), .inr (.inr _) => stackC
  | .inr (.inr _), .inr (.inl _) => stackC
  | _, _ => 0

theorem stack_unit : IsUnit stack := by
  intro I
  apply norm_eq_one_of_sq
  rw [← real_inner_self_eq_norm_sq]
  rcases I with i | i | u
  · simp only [stack]; rw [inner_stackPt]
    simp only [ite_true]; nlinarith [stackRu_sq]
  · simp only [stack]; rw [inner_stackPt]
    simp only [ite_true]; nlinarith [stackRv_sq]
  · exact inner_zN_zN

theorem stack_pairBound : PairBound stack (aP 9) := by
  have h1 := a9_bounds.1; have h2 := a9_bounds.2
  have hR := stackRu_mul_Rv; have hs := stackH_sq; have hh := stackH_pos
  have hu := stackRu_sq; have hv := stackRv_sq
  have hlt1 : stackH < 1 := by nlinarith [stackH_lt]
  intro I J hIJ
  rcases I with i | i | u <;> rcases J with j | j | w
  · simp only [stack, inner_stackPt]
    have : i ≠ j := fun e => hIJ (by rw [e])
    simp only [this, ite_false]; nlinarith
  · simp only [stack, inner_stackPt]; split_ifs <;> nlinarith
  · simp only [stack, inner_stackPt_zN]; nlinarith
  · simp only [stack, inner_stackPt]; split_ifs <;> nlinarith
  · simp only [stack, inner_stackPt]; split_ifs <;> nlinarith
  · simp only [stack, inner_stackPt_zN]; nlinarith
  · simp only [stack, inner_zN_stackPt]; nlinarith
  · simp only [stack, inner_zN_stackPt]; nlinarith
  · exact absurd rfl hIJ

theorem stack_tight_uu {i j : Fin 3} (h : i ≠ j) : ⟪stack (.inl i), stack (.inl j)⟫ = -aP 9 := by
  simp only [stack, inner_stackPt, h, ite_false]
  linear_combination (-1 / 2 : ℝ) * stackRu_sq + (1 / 2 : ℝ) * stackH_sq

theorem stack_tight_uv {i j : Fin 3} (h : i ≠ j) :
    ⟪stack (.inl i), stack (.inr (.inl j))⟫ = -aP 9 := by
  simp only [stack, inner_stackPt, h, ite_false]
  linear_combination (-1 / 2 : ℝ) * stackRu_mul_Rv

/-- The two-layer triangular stack is a positively stressed support at diameter `r_9`
(Lemma `lem:stack`). -/
theorem stack_posStressed : PosStressed stack (aP 9) := by
  have hA := stackA_pos; have hC := stackC_pos
  have hdeg : ∀ I, ∑ J, stackW I J =
      match I with
      | .inl _ => 2 * stackA + 2
      | .inr (.inl _) => 2 + stackC
      | .inr (.inr _) => 3 * stackC := by
    intro I
    rcases I with i | i | u <;>
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, stackW, sum_ite_ne] <;>
      simp
  refine ⟨stackW, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro I J
    rcases I with i | i | u <;> rcases J with j | j | w <;> simp [stackW, eq_comm]
  · intro I J
    rcases I with i | i | u <;> rcases J with j | j | w <;> simp only [stackW] <;>
      (try split_ifs) <;> positivity
  · intro I J hIJ
    rcases I with i | i | u <;> rcases J with j | j | w <;> simp only [stackW] at hIJ
    · have hij : i ≠ j := by intro e; subst e; simp at hIJ
      exact ⟨fun e => hij (Sum.inl_injective e), stack_tight_uu hij⟩
    · have hij : i ≠ j := by intro e; subst e; simp at hIJ
      exact ⟨by simp, stack_tight_uv hij⟩
    · exact absurd rfl hIJ
    · have hij : i ≠ j := by intro e; subst e; simp at hIJ
      refine ⟨by simp, ?_⟩
      rw [real_inner_comm]; exact stack_tight_uv (Ne.symm hij)
    · exact absurd rfl hIJ
    · exact ⟨by simp, by simp only [stack, inner_stackPt_zN]⟩
    · exact absurd rfl hIJ
    · exact ⟨by simp, by simp only [stack, inner_zN_stackPt]⟩
    · exact absurd rfl hIJ
  · intro I
    rw [hdeg I]
    rcases I with i | i | u
    · simp only [Fintype.sum_sum_type, Fintype.sum_unique, stackW, stack, zero_smul, add_zero]
      rw [sum_ite_ne_smul, sum_ite_ne_smul, sum_stackPt, sum_stackPt]
      simp only [stackPt]
      have e1 := stack_upper_horizontal
      have e2 := stackA_rel
      linear_combination (norm := module) (-1 : ℝ) • e1 • triDir i + (2 : ℝ) • e2 • zN
    · simp only [Fintype.sum_sum_type, Fintype.sum_unique, stackW, stack, zero_smul,
        sum_const_zero, zero_add]
      rw [sum_ite_ne_smul, sum_stackPt]
      simp only [stackPt]
      have e3 := stackRu_mul_Rv
      have e4 := stackC_rel
      have hv := stackRv_sq
      have hv0 := stackRv_pos
      have e5 : stackRu = aP 9 * (2 + stackC) * stackRv := by
        have : (stackRu - aP 9 * (2 + stackC) * stackRv) * stackRv = 0 := by
          linear_combination e3 - aP 9 * e4 - aP 9 * (2 + stackC) * hv
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hv0.ne'
      linear_combination (norm := module) (-1 : ℝ) • e5 • triDir i + (1 : ℝ) • e4 • zN
    · simp only [Fintype.sum_sum_type, stackW, stack, zero_smul,
        sum_const_zero, zero_add, add_zero]
      rw [← smul_sum, sum_stackPt]
      module
  · intro I
    rw [hdeg I]
    rcases I with i | i | u <;> simp only <;> positivity

/-- `r_9` is a stationary diameter of `S²` realized by the seven-site two-layer stack. -/
theorem stationary_rP_nine_stack : StationaryDiam 2 (rP 9) := by
  refine ⟨rP_pos (by norm_num), rP_lt_pi (by norm_num), ?_⟩
  rw [cos_rP (by norm_num), neg_neg]
  obtain ⟨w, hw, hdeg⟩ := stack_posStressed
  exact ⟨StackIdx, inferInstance, stack, stack_unit, stack_pairBound, w, hw,
    posStressed_ne_zero hdeg⟩

theorem card_stackIdx : Fintype.card StackIdx = 7 := by simp

/-- The seven stack points are distinct. -/
theorem stack_injective : Function.Injective stack := by
  have h1 := a9_bounds.1; have h2 := a9_bounds.2
  have hR := stackRu_mul_Rv; have hs := stackH_sq; have hh := stackH_pos
  have hu := stackRu_sq; have hv := stackRv_sq
  have hlt1 : stackH < 1 := by nlinarith [stackH_lt]
  have hlt : ∀ I J, I ≠ J → ⟪stack I, stack J⟫ < 1 := by
    intro I J hIJ
    rcases I with i | i | u <;> rcases J with j | j | w
    · have : i ≠ j := fun e => hIJ (by rw [e])
      rw [stack_tight_uu this]; linarith
    · simp only [stack, inner_stackPt]; split_ifs <;> nlinarith
    · simp only [stack, inner_stackPt_zN]; linarith
    · simp only [stack, inner_stackPt]; split_ifs <;> nlinarith
    · simp only [stack, inner_stackPt]
      have : i ≠ j := fun e => hIJ (by rw [e])
      simp only [this, ite_false]; nlinarith
    · simp only [stack, inner_stackPt_zN]; linarith
    · simp only [stack, inner_zN_stackPt]; linarith
    · simp only [stack, inner_zN_stackPt]; linarith
    · exact absurd rfl hIJ
  intro I J hIJ
  by_contra hne
  have := hlt I J hne
  rw [hIJ, real_inner_self_eq_norm_sq, stack_unit J, one_pow] at this
  exact lt_irrefl _ this

end SphericalRips
