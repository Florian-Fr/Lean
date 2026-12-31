module

public import TopComb.LoopHomology.WordFiltration
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Generation of the homology of the lowest stage

Let `E₀ ⊆ E₁ ⊆ ⋯` be a filtration of a differential algebra `C` over `𝔽₂` by words in an element
`e` of degree `k ≥ 2` (`WordFiltration`). There are elements `c_s` with the leading terms `e^{2ˢ}`
and boundaries `z_s = dc_s ∈ E₀` of degree `2ˢk - 1` (`WordFiltration.exists_isLeading`).

* `WordFiltration.exists_decomposable`: **every cycle of `E₀` of positive degree is homologous in
  `E₀` to a sum of products `z_s·b` with cycles `b` of `E₀`.** So the algebra `H(E₀)` is generated
  by `H₀(E₀)` and the classes of `z_s`, `s ≥ 0`.
-/

namespace TopComb.LoopHomology.WordFiltration

variable {C : Type*} [Ring C] [Algebra (ZMod 2) C] (W : WordFiltration C)

/-- There are elements `c_s` with the leading terms `e^{2ˢ}` and boundary in `E₀`. -/
theorem exists_isLeading : ∃ c : ℕ → C, ∀ s, W.IsLeading (2 ^ s) (c s) := by
  have h (s : ℕ) : ∃ c, W.IsLeading (2 ^ s) c := by
    induction s with
    | zero => exact ⟨W.e, isLeading_e⟩
    | succ s ih =>
      obtain ⟨c, hc⟩ := ih
      rw [pow_succ']
      exact hc.exists_double Nat.one_le_two_pow
  exact ⟨fun s ↦ (h s).choose, fun s ↦ (h s).choose_spec⟩

/-- The sums of products `z_s·b` of degree `n` with cycles `b` of `E₀`, where `z_s = dc_s`. -/
def decomposables (c : ℕ → C) (n : ℤ) : Submodule (ZMod 2) C :=
  Submodule.span (ZMod 2) {x | ∃ s b, b ∈ W.F 1 (n + 1 - W.k * (2 ^ s : ℕ)) ∧ W.d b = 0 ∧
    x = W.d (c s) * b}

variable {W} {c : ℕ → C} (hc : ∀ s, W.IsLeading (2 ^ s) (c s))

include hc in
theorem mem_and_d_eq_zero_of_mem_decomposables {n : ℤ} {x : C} (hx : x ∈ W.decomposables c n) :
    x ∈ W.F 1 n ∧ W.d x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s, b, hb, hdb, rfl⟩ := h
    exact ⟨mul_mem (hc s).d_mem hb le_rfl (by ring),
      by rw [W.d_mul, W.d_d, hdb, zero_mul, mul_zero, add_zero]⟩
  | zero => exact ⟨zero_mem _, map_zero _⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  | smul r x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, by rw [map_smul, hx.2, smul_zero]⟩

/-- Every cycle of degree `0` of a stage is homologous to a cycle of `E₀`. -/
theorem exists_eq_add_d_of_zero (hk : 2 ≤ W.k) (l : ℕ) {x : C} (hx : x ∈ W.F (l + 1) 0) :
    ∃ a ∈ W.F 1 0, W.d a = 0 ∧ ∃ f ∈ W.F (l + 1) 1, x = a + W.d f := by
  induction l generalizing x with
  | zero =>
    have h := W.d_mem' _ _ _ hx
    rw [W.F_neg _ _ (by norm_num), Submodule.mem_bot] at h
    exact ⟨x, hx, h, 0, zero_mem _, by rw [map_zero, add_zero]⟩
  | succ l ih =>
    have h := W.d_mem' _ _ _ hx
    rw [W.F_neg _ _ (by norm_num), Submodule.mem_bot] at h
    obtain ⟨α, hα, -, y, hy, f, hf, rfl⟩ := W.surj (l + 1) 0 x hx (h ▸ zero_mem _)
    rw [W.F_neg _ _ (by push_cast; nlinarith), Submodule.mem_bot] at hα
    obtain ⟨a, ha, hda, g, hg, rfl⟩ := ih hf
    refine ⟨a, ha, hda, y + g, add_mem hy (W.mono (by omega) _ hg), ?_⟩
    rw [hα, zero_mul, zero_add, map_add]
    char_two

include hc in
/-- The generation statement for all stages `E_{2ʲ - 1}`. -/
theorem exists_decomposable_stage (hk : 2 ≤ W.k) (n : ℕ) (hn : n ≠ 0) (j : ℕ) {x : C}
    (hx : x ∈ W.F (2 ^ j) n) (hdx : W.d x = 0) :
    ∃ a ∈ W.decomposables c n, ∃ f ∈ W.F (2 ^ j) (n + 1), x = a + W.d f := by
  induction n using Nat.strong_induction_on generalizing j x with
  | _ n ih =>
  obtain ⟨L, hL⟩ := W.acyclic n (by exact_mod_cast Nat.pos_of_ne_zero hn)
  have key (t : ℕ) : ∀ i, j ≤ i → L ≤ i + t →
      ∃ a ∈ W.decomposables c n, ∃ f ∈ W.F (2 ^ i) (n + 1), x = a + W.d f := by
    induction t with
    | zero =>
      intro i hi hLi
      obtain ⟨y, hy, h⟩ := hL (2 ^ i) (hLi.trans Nat.lt_two_pow_self.le) x
        (W.mono (Nat.pow_le_pow_right two_pos hi) _ hx) hdx
      exact ⟨0, zero_mem _, y, hy, by rw [h, zero_add]⟩
    | succ t iht =>
      intro i hi hLi
      obtain ⟨a, ha, y, hy, h⟩ := iht (i + 1) (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      obtain ⟨ha₁, hda⟩ := mem_and_d_eq_zero_of_mem_decomposables hc ha
      have hdy : W.d y = x + a := by
        rw [h]
        char_two
      obtain ⟨m, hm, hdm, f, hf, h₁⟩ := (hc i).exists_eq_mul_add hpos (y := y) (n := n)
        (by rwa [← pow_succ']) (hdy ▸ add_mem (W.mono (Nat.pow_le_pow_right two_pos hi) _ hx)
          (W.mono hpos _ ha₁))
      -- the cycle `m` is homologous to a cycle of `E₀`
      obtain ⟨b, hb, hdb, g, hg, hmb⟩ : ∃ b ∈ W.F 1 (n + 1 - W.k * (2 ^ i : ℕ)), W.d b = 0 ∧
          ∃ g ∈ W.F (2 ^ i) (n + 1 - W.k * (2 ^ i : ℕ) + 1), m = b + W.d g := by
        have hlt : W.k * (2 ^ i : ℕ) ≥ 2 := by
          have : (1 : ℤ) ≤ (2 ^ i : ℕ) := by exact_mod_cast hpos
          nlinarith
        rcases lt_trichotomy (n + 1 - W.k * (2 ^ i : ℕ) : ℤ) 0 with h0 | h0 | h0
        · rw [W.F_neg _ _ h0, Submodule.mem_bot] at hm
          exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by rw [hm, map_zero, add_zero]⟩
        · rw [h0] at hm ⊢
          obtain ⟨r, hr⟩ : ∃ r, 2 ^ i = r + 1 := ⟨2 ^ i - 1, by omega⟩
          rw [hr] at hm ⊢
          exact exists_eq_add_d_of_zero hk r hm
        · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0.le
          rw [hN] at hm h0 ⊢
          obtain ⟨b, hb, g, hg, h⟩ := ih N (by omega) (by omega) i hm hdm
          exact ⟨b, (mem_and_d_eq_zero_of_mem_decomposables hc hb).1,
            (mem_and_d_eq_zero_of_mem_decomposables hc hb).2, g, hg, h⟩
      refine ⟨a + W.d (c i) * b, add_mem ha (Submodule.subset_span ⟨i, b, hb, hdb, rfl⟩),
        W.d (c i) * g + f, add_mem (mul_mem (hc i).d_mem hg (by omega) (by ring)) hf, ?_⟩
      have h₂ : x = a + W.d y := h
      rw [h₂, h₁, hmb, map_add, W.d_mul, W.d_d, zero_mul, zero_add, mul_add]
      char_two
  exact key L j le_rfl (by omega)

include hc in
/-- **Generation of the homology of the lowest stage**: every cycle of `E₀` of positive degree is
homologous in `E₀` to a sum of products `z_s·b` with cycles `b` of `E₀`. -/
theorem exists_decomposable (hk : 2 ≤ W.k) {n : ℕ} (hn : n ≠ 0) {x : C} (hx : x ∈ W.F 1 n)
    (hdx : W.d x = 0) : ∃ a ∈ W.decomposables c n, ∃ f ∈ W.F 1 (n + 1), x = a + W.d f :=
  exists_decomposable_stage hc hk n hn 0 hx hdx

end TopComb.LoopHomology.WordFiltration
