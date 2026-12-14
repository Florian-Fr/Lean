module

public import HyperplaneEOT.StrataCones
public import Mathlib.Order.Hom.Set

@[expose] public section

/-!
# arXiv:1509.02959, Theorem 3.11 without the CW structure

The join configuration space `X_{d,k} = (S^d)^{*k}` is the unit sphere of `ℝ^{(d+1)×k}`
(`joinSphere d k`: `∑ |z_i|² = 1`, with `λ_i = |z_i|²` and `v_i = z_i / |z_i|`). The strata of
Theorem 3.11 of arXiv:1509.02959 are the sets `D^S_I(σ) = C^S_I(σ) ∩ S(ℝ^{(d+1)×k})` (`cell`).
This module proves the statements of Theorem 3.11 that do not concern CW structures.

* `cell_nonempty_iff`, `sUnion_cell`, `cell_eq_or_disjoint`: the nonempty strata are those with
  `I ≠ (d + 2, …, d + 2)`; they partition the sphere.
* `wkAct_image_cell`, `wkAct_perm_image_cell`, `wkAct_flip_image_cell`,
  `wkAct_flip_image_cell_one`: the action of `W_k` on the strata (formulas (3.3), (3.4)).
* `joinNonFree`, `mem_joinNonFree_iff`: `X^{>1}` (points with `λ_i = 0` for some `i`, or
  `λ_r = λ_s`, `v_r = ±v_s` for some `r ≠ s`) is the set of points with a nontrivial stabilizer.
* `sUnion_cell_nonFree`: the union of the strata with some `i_s = d + 2` is `X^{>1}`.
* `cell_eq_cell_iff_of_free`: a stratum with all `i_t ≤ d + 1` determines its symbol, so the
  action of `W_k` on such strata is free (`wkAct_image_cell_eq_iff`).
* `cellDim_eq_N₁_iff`, `top_cells_one_orbit`: the strata of dimension `N₁ = (d + 1) k − 1` form
  one free `W_k`-orbit; `cellDim_eq_N₁_sub_one_iff`, `codim_one_cells_k_orbits`: for `d ≥ 1` the
  strata of dimension `N₁ − 1` form `k` free `W_k`-orbits. The dimension of a stratum is the
  dimension of its cone minus one (`cellDim`).
-/

noncomputable section

open Set Filter Topology TopComb.MassPartition
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree)

namespace HyperplaneEOT.Strata

variable {d k : ℕ}

/-! ### The join as a sphere -/

/-- The stratum `D^S_I(σ) = C^S_I(σ) ∩ S(ℝ^{(d+1)×k})` of Theorem 3.11 of arXiv:1509.02959. -/
def cell (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) : Set (Amb d k) :=
  cone σ I S ∩ joinSphere d k

theorem norm_signFlip {α : Type*} [SeminormedAddCommGroup α] (b : ZMod 2) (v : α) :
    ‖signFlip b v‖ = ‖v‖ := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem wkAct_wkAct_inv (g : Wk k) (y : Amb d k) : wkAct g (wkAct g⁻¹ y) = y := by
  rw [← isGroupAct_wkAct.mul, mul_inv_cancel, isGroupAct_wkAct.one]

theorem wkAct_inv_wkAct (g : Wk k) (y : Amb d k) : wkAct g⁻¹ (wkAct g y) = y := by
  rw [← isGroupAct_wkAct.mul, inv_mul_cancel, isGroupAct_wkAct.one]

theorem injective_wkAct (g : Wk k) : Function.Injective (wkAct (α := EuclideanSpace ℝ
    (Fin (d + 1))) g) := fun x y h => by
  rw [← wkAct_inv_wkAct g x, h, wkAct_inv_wkAct]

theorem wkAct_mem_joinSphere (g : Wk k) {z : Amb d k} (hz : z ∈ joinSphere d k) :
    wkAct g z ∈ joinSphere d k := by
  simp only [joinSphere, jnK, mem_ofPred_eq, wkAct, norm_signFlip] at hz ⊢
  rw [← hz]
  exact Equiv.sum_comp g.right.symm (fun i => ‖z i‖ ^ 2)

theorem wkAct_image_joinSphere (g : Wk k) : wkAct g '' joinSphere d k = joinSphere d k := by
  refine Subset.antisymm ?_ fun z hz => ⟨wkAct g⁻¹ z, wkAct_mem_joinSphere _ hz,
    wkAct_wkAct_inv g z⟩
  rintro _ ⟨z, hz, rfl⟩
  exact wkAct_mem_joinSphere g hz

/-! ### The action on the strata -/

/-- The action of `W_k` on the strata: `(β ⋊ π) · D^S_I(σ) = D^{S'}_I(πσ)` with
`s'_t = s_t + β_{π σ_t}`. -/
theorem wkAct_image_cell (g : Wk k) (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ)
    (S : Fin k → ZMod 2) :
    wkAct g '' cell (d := d) σ I S =
      cell (g.right * σ) I (fun t => S t + Multiplicative.toAdd g.left (g.right (σ t))) := by
  rw [cell, image_inter (injective_wkAct g), wkAct_image_cone, wkAct_image_joinSphere, cell]

/-- **Theorem 3.11**, formula (3.3) of arXiv:1509.02959: `π · D^S_I(σ) = D^S_I(πσ)`. -/
theorem wkAct_perm_image_cell (π σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    wkAct (Wk.perm π) '' cell (d := d) σ I S = cell (π * σ) I S := by
  rw [cell, image_inter (injective_wkAct _), wkAct_perm_image_cone, wkAct_image_joinSphere, cell]

/-- **Theorem 3.11**, formula (3.4) of arXiv:1509.02959, for the antipode `ε_r` on the column
`r`: the sign at the position `σ⁻¹(r)` changes. -/
theorem wkAct_flip_image_cell (r : Fin k) (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ)
    (S : Fin k → ZMod 2) :
    wkAct (Wk.flip r) '' cell (d := d) σ I S = cell σ I (S + Pi.single (σ.symm r) 1) := by
  rw [cell, image_inter (injective_wkAct _), wkAct_flip_image_cone, wkAct_image_joinSphere, cell]

/-- Formula (3.4) of arXiv:1509.02959 as printed, for `σ = id`:
`ε_t · D^{s_1,…,s_k}_I(id) = D^{s_1,…,−s_t,…,s_k}_I(id)`. -/
theorem wkAct_flip_image_cell_one (t : Fin k) (I : Fin k → ℕ) (S : Fin k → ZMod 2) :
    wkAct (Wk.flip t) '' cell (d := d) 1 I S = cell 1 I (S + Pi.single t 1) := by
  rw [wkAct_flip_image_cell]
  rfl

/-- `W_k` acts transitively on the strata with a given index `I`. -/
theorem exists_wkAct_image_cell (σ σ' : Equiv.Perm (Fin k)) (I : Fin k → ℕ)
    (S S' : Fin k → ZMod 2) : ∃ g : Wk k, wkAct g '' cell (d := d) σ I S = cell σ' I S' := by
  refine ⟨⟨Multiplicative.ofAdd ((S' - S) ∘ σ'.symm), σ' * σ⁻¹⟩, ?_⟩
  rw [wkAct_image_cell]
  congr 1
  · rw [mul_assoc, inv_mul_cancel, mul_one]
  · funext t
    simp

/-! ### Points of the cones -/

theorem chain_smul (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (c : ℝ) (x : Amb d k) (n : ℕ) :
    chain σ S (c • x) n = c • chain σ S x n := by
  rcases n with _ | n
  · simp
  · simp only [chain]
    split_ifs <;> simp [signFlip_smul]

@[simp] theorem chain_zero_pt (σ : Equiv.Perm (Fin k)) (S : Fin k → ZMod 2) (n : ℕ) :
    chain σ S (0 : Amb d k) n = 0 := by
  rcases n with _ | n
  · rfl
  · simp only [chain]
    split_ifs <;> simp [signFlip]

theorem lexPos_smul_iff {n i : ℕ} {c : ℝ} (hc : 0 < c) {v : Fin n → ℝ} :
    LexPos i (c • v) ↔ LexPos i v := by
  simp only [LexPos, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or,
    mul_pos_iff_of_pos_left hc]

theorem smul_mem_cone {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    {x : Amb d k} (hx : x ∈ cone σ I S) {c : ℝ} (hc : 0 < c) : c • x ∈ cone σ I S := by
  intro t
  rw [chain_smul, chain_smul, ← smul_sub, WithLp.ofLp_smul, lexPos_smul_iff hc]
  exact hx t

theorem runMin_eq_top {I : Fin k → ℕ} (hI : ∀ t, I t = d + 2) (a n : ℕ) :
    runMin d I a n = d + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runMin, ih]
    split_ifs with h
    · rw [hI]; simp
    · simp

theorem eq_zero_of_mem_cone {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    {x : Amb d k} (hx : x ∈ cone σ I S) (hI : ∀ t, I t = d + 2) : x = 0 := by
  funext r
  have h := lexPos_chain hx ((σ.symm r : ℕ) + 1) (by omega)
  rw [runMin_eq_top hI, lexPos_top, WithLp.ofLp_eq_zero] at h
  rw [apply_eq_chain' σ S x r, h]
  simp [signFlip]

theorem ne_zero_of_mem_cone {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) {t : Fin k} (ht : I t ≠ d + 2) {x : Amb d k} (hx : x ∈ cone σ I S) :
    x ≠ 0 := by
  rintro rfl
  have h := hx t
  have hIt := hI t
  simp only [mem_Icc] at hIt
  have := h.2 ⟨I t - 1, by omega⟩ (by simp; omega)
  simp at this

theorem cell_nonempty {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) {t : Fin k} (ht : I t ≠ d + 2) : (cell (d := d) σ I S).Nonempty := by
  obtain ⟨x, hx⟩ := cone_nonempty (d := d) σ I S
  have hx0 := ne_zero_of_mem_cone hI ht hx
  have hs : 0 < ∑ i, ‖x i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext h)
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  refine ⟨(Real.sqrt (∑ i, ‖x i‖ ^ 2))⁻¹ • x, smul_mem_cone hx (by positivity), ?_⟩
  simp only [joinSphere, jnK, mem_ofPred_eq, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum,
    norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hs), inv_pow,
    Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

theorem not_joinSphere_zero : (0 : Amb d k) ∉ joinSphere d k := by
  simp [joinSphere, jnK]

/-- The nonempty strata are those whose symbol is not `(σ | d+2, …, d+2 | S)`. -/
theorem cell_nonempty_iff {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) : (cell (d := d) σ I S).Nonempty ↔ ∃ t, I t ≠ d + 2 := by
  constructor
  · rintro ⟨x, hx, hxs⟩
    by_contra h
    push Not at h
    rw [eq_zero_of_mem_cone hx h] at hxs
    exact not_joinSphere_zero hxs
  · rintro ⟨t, ht⟩
    exact cell_nonempty S hI ht

/-- The strata `D^S_I(σ)`, `I ≠ (d + 2, …, d + 2)`, cover the join `X_{d,k}`. -/
theorem sUnion_cell :
    ⋃₀ {c | ∃ σ I S, IsSymbol d I ∧ (∃ t, I t ≠ d + 2) ∧ c = cell (d := d) (k := k) σ I S} =
      joinSphere d k := by
  refine Subset.antisymm (sUnion_subset ?_) fun z hz => ?_
  · rintro _ ⟨σ, I, S, -, -, rfl⟩
    exact inter_subset_right
  · obtain ⟨σ, I, S, hI, hz'⟩ := exists_mem_cone z
    refine ⟨cell σ I S, ⟨σ, I, S, hI, ?_, rfl⟩, hz', hz⟩
    by_contra h
    push Not at h
    rw [eq_zero_of_mem_cone hz' h] at hz
    exact not_joinSphere_zero hz

/-- Two strata are disjoint or equal. -/
theorem cell_eq_or_disjoint (σ σ' : Equiv.Perm (Fin k)) {I I' : Fin k → ℕ}
    (S S' : Fin k → ZMod 2) (hI : IsSymbol d I) (hI' : IsSymbol d I') :
    cell (d := d) σ I S = cell σ' I' S' ∨ Disjoint (cell (d := d) σ I S) (cell σ' I' S') := by
  by_cases h : (cell (d := d) σ I S ∩ cell σ' I' S').Nonempty
  · obtain ⟨x, ⟨hx, -⟩, hx', -⟩ := h
    left
    rw [cell, cell, cone_eq_of_mem hI hI' hx hx']
  · right
    exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 h)

/-! ### The non-free part -/

theorem eq_zero_of_eq_neg {v : EuclideanSpace ℝ (Fin (d + 1))} (h : v = -v) : v = 0 := by
  have : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    simp
  simpa using this

/-- `X^{>1}` is the set of points with a nontrivial stabilizer in `W_k`. -/
theorem mem_joinNonFree_iff {z : Amb d k} :
    z ∈ joinNonFree d k ↔ ∃ g : Wk k, g ≠ 1 ∧ wkAct g z = z := by
  constructor
  · rintro (⟨i, hi⟩ | ⟨r, s, hrs, h | h⟩)
    · refine ⟨Wk.flip i, fun h => ?_, ?_⟩
      · have := congrArg (fun g : Wk k => Multiplicative.toAdd g.left i) h
        simp [Wk.flip] at this
      · rw [wkAct_flip, hi, neg_zero, ← hi, Function.update_eq_self]
    · refine ⟨Wk.perm (Equiv.swap r s), fun h' => ?_, ?_⟩
      · have := congrArg (fun g : Wk k => g.right r) h'
        simp [Wk.perm, Equiv.swap_apply_left] at this
        exact hrs this.symm
      · rw [wkAct_perm]
        funext i
        simp only [Function.comp_apply, Equiv.symm_swap]
        rcases eq_or_ne i r with rfl | hir
        · rw [Equiv.swap_apply_left, h]
        · rcases eq_or_ne i s with rfl | his
          · rw [Equiv.swap_apply_right, h]
          · rw [Equiv.swap_apply_of_ne_of_ne hir his]
    · refine ⟨Wk.flip r * Wk.flip s * Wk.perm (Equiv.swap r s), fun h' => ?_, ?_⟩
      · have := congrArg (fun g : Wk k => g.right r) h'
        simp [Wk.perm, Wk.flip, Equiv.swap_apply_left] at this
        exact hrs this.symm
      · rw [isGroupAct_wkAct.mul, isGroupAct_wkAct.mul, wkAct_perm, wkAct_flip, wkAct_flip]
        funext i
        rcases eq_or_ne i r with rfl | hir
        · simp [Function.update_of_ne hrs, h]
        · rcases eq_or_ne i s with rfl | his
          · simp [Function.update_of_ne hrs.symm, h]
          · simp [Function.update_of_ne hir, Function.update_of_ne his,
              Equiv.swap_apply_of_ne_of_ne hir his]
  · rintro ⟨g, hg, hgz⟩
    by_cases hπ : g.right = 1
    · have hβ : Multiplicative.toAdd g.left ≠ 0 := by
        intro h
        apply hg
        ext1
        · exact Multiplicative.toAdd.injective h
        · exact hπ
      obtain ⟨i, hi⟩ : ∃ i, Multiplicative.toAdd g.left i ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ (funext h)
      have h1 : Multiplicative.toAdd g.left i = 1 := (zmod2_cases _).resolve_left hi
      left
      refine ⟨i, eq_zero_of_eq_neg ?_⟩
      have := congrFun hgz i
      simp only [wkAct, hπ, h1, signFlip_one] at this
      exact this.symm
    · obtain ⟨i, hi⟩ : ∃ i, g.right.symm i ≠ i := by
        by_contra h
        push Not at h
        apply hπ
        ext i
        have := h i
        rw [Equiv.symm_apply_eq] at this
        simp [← this]
      right
      refine ⟨i, g.right.symm i, hi.symm, ?_⟩
      have := congrFun hgz i
      simp only [wkAct] at this
      rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> rw [h] at this <;>
        simp at this
      · exact Or.inl this.symm
      · exact Or.inr this.symm

/-- On a cone, the chain is strictly increasing in the lexicographic order if all `i_t ≤ d + 1`. -/
theorem chain_toLex_lt {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) {x : Amb d k} (hx : x ∈ cone σ I S)
    {a b : ℕ} (hab : a < b) (hb : b ≤ k) :
    toLex ⇑(chain σ S x a) < toLex ⇑(chain σ S x b) := by
  have h := lexPos_chain_sub hx a (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at h
  have hm := runMin_mem hI a (b - a)
  have hle : runMin d I a (b - a) ≤ d + 1 :=
    (runMin_le (d := d) a (b - a) ⟨a, by omega⟩ le_rfl (by simp; omega)).trans (hfree _)
  have := h.toLex_pos (mem_Icc.1 hm).1 hle
  rwa [WithLp.ofLp_sub, toLex_sub, toLex_zero, sub_pos] at this

theorem chain_succ_toLex_pos {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) {x : Amb d k} (hx : x ∈ cone σ I S)
    (t : Fin k) : (0 : Lex (Fin (d + 1) → ℝ)) < toLex ⇑(chain σ S x ((t : ℕ) + 1)) := by
  have := chain_toLex_lt hI hfree hx (Nat.succ_pos t) (by omega)
  simpa using this

theorem strictMono_chain {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) {x : Amb d k} (hx : x ∈ cone σ I S) :
    StrictMono fun t : Fin k => toLex ⇑(chain σ S x ((t : ℕ) + 1)) := fun a b hab =>
  chain_toLex_lt hI hfree hx (by have := Fin.lt_def.1 hab; omega) b.isLt

theorem eq_zero_of_toLex_pos_signFlip {n : ℕ} {a b : ZMod 2} {v : Fin n → ℝ}
    (ha : (0 : Lex (Fin n → ℝ)) < toLex (signFlip a v))
    (hb : (0 : Lex (Fin n → ℝ)) < toLex (signFlip b v)) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · simp only [signFlip_zero, signFlip_one, toLex_neg] at ha hb
    exact absurd (neg_pos.1 hb) (not_lt.2 ha.le)
  · simp only [signFlip_zero, signFlip_one, toLex_neg] at ha hb
    exact absurd (neg_pos.1 ha) (not_lt.2 hb.le)
  · rfl

/-- On a cone, a point is in `X^{>1}` (on the sphere: in `X^{>1}_{d,k}`) iff some `i_t = d + 2`. -/
theorem mem_joinNonFree_iff_of_mem_cone {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ}
    {S : Fin k → ZMod 2} (hI : IsSymbol d I) {x : Amb d k} (hx : x ∈ cone σ I S) :
    x ∈ joinNonFree d k ↔ ∃ t, I t = d + 2 := by
  constructor
  · intro hnf
    by_contra hall
    push Not at hall
    have hfree : ∀ t, I t ≤ d + 1 := fun t => by
      have := hI t; simp only [mem_Icc] at this; have := hall t; omega
    have hpos := chain_succ_toLex_pos hI hfree hx
    have hmono := strictMono_chain hI hfree hx
    rcases hnf with ⟨i, hi⟩ | ⟨r, s, hrs, h⟩
    · have := hpos (σ.symm i)
      rw [chain_succ, Equiv.apply_symm_apply, hi] at this
      have h0 : signFlip (S (σ.symm i)) (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
        simp [signFlip]
      rw [h0, WithLp.ofLp_zero, toLex_zero] at this
      exact lt_irrefl _ this
    · obtain ⟨e, he⟩ : ∃ e : ZMod 2, x r = signFlip e (x s) :=
        h.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
      set p := σ.symm r
      set q := σ.symm s
      have hpq : p ≠ q := fun h => hrs (σ.symm.injective h)
      have key : chain σ S x ((p : ℕ) + 1) =
          signFlip (S p + e + S q) (chain σ S x ((q : ℕ) + 1)) := by
        rw [chain_succ, chain_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he,
          ← signFlip_add, ← signFlip_add, add_assoc (S p + e), zmod2_add_self, add_zero]
      rcases zmod2_cases (S p + e + S q) with hf | hf
      · rw [hf, signFlip_zero] at key
        exact hpq (hmono.injective (by simp only [key]))
      · have h1 := hpos p
        have h2 := hpos q
        rw [key, hf, ofLp_signFlip] at h1
        rw [← signFlip_zero (⇑(chain σ S x ((q : ℕ) + 1)))] at h2
        exact absurd (eq_zero_of_toLex_pos_signFlip h1 h2) (by decide)
  · rintro ⟨t, ht⟩
    have h := (lexPos_top (n := d + 1)).1 (ht ▸ hx t)
    rw [WithLp.ofLp_eq_zero, sub_eq_zero] at h
    rcases t with ⟨_ | u, hu⟩
    · left
      refine ⟨σ ⟨0, hu⟩, ?_⟩
      rw [apply_eq_chain σ S x ⟨0, hu⟩]
      simp only [Nat.zero_add] at h
      simp [h, signFlip]
    · right
      refine ⟨σ ⟨u + 1, hu⟩, σ ⟨u, by omega⟩, fun h' => ?_, ?_⟩
      · have := σ.injective h'
        simp [Fin.ext_iff] at this
      · rw [apply_eq_chain σ S x ⟨u + 1, hu⟩, apply_eq_chain σ S x ⟨u, by omega⟩]
        simp only at h ⊢
        rw [h]
        rcases zmod2_cases (S ⟨u + 1, hu⟩) with h1 | h1 <;>
          rcases zmod2_cases (S ⟨u, by omega⟩) with h2 | h2 <;> simp [h1, h2]

/-- **Theorem 3.11** of arXiv:1509.02959, last statement (without the CW structure): the union of
the strata `D^S_I(σ)` with `i_s = d + 2` for some `s` is `X^{>1}_{d,k}`. -/
theorem sUnion_cell_nonFree :
    ⋃₀ {c | ∃ σ I S, IsSymbol d I ∧ (∃ t, I t = d + 2) ∧ c = cell (d := d) (k := k) σ I S} =
      joinSphere d k ∩ joinNonFree d k := by
  refine Subset.antisymm (sUnion_subset ?_) fun z ⟨hz, hnf⟩ => ?_
  · rintro _ ⟨σ, I, S, hI, ht, rfl⟩ x ⟨hx, hxs⟩
    exact ⟨hxs, (mem_joinNonFree_iff_of_mem_cone hI hx).2 ht⟩
  · obtain ⟨σ, I, S, hI, hz'⟩ := exists_mem_cone z
    exact ⟨cell σ I S, ⟨σ, I, S, hI, (mem_joinNonFree_iff_of_mem_cone hI hz').1 hnf, rfl⟩,
      hz', hz⟩

/-! ### Free strata determine their symbol -/

/-- A point of a cone with all `i_t ≤ d + 1` lies in no other cone: the symbol is unique. -/
theorem symbol_unique {σ σ' : Equiv.Perm (Fin k)} {I I' : Fin k → ℕ} {S S' : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hI' : IsSymbol d I') (hfree : ∀ t, I t ≤ d + 1) {x : Amb d k}
    (hx : x ∈ cone σ I S) (hx' : x ∈ cone σ' I' S') : σ = σ' ∧ S = S' ∧ I = I' := by
  have hnf : x ∉ joinNonFree d k := fun h => by
    obtain ⟨t, ht⟩ := (mem_joinNonFree_iff_of_mem_cone hI hx).1 h
    have := hfree t
    omega
  have hfree' : ∀ t, I' t ≤ d + 1 := fun t => by
    have h1 := hI' t
    simp only [mem_Icc] at h1
    by_contra h2
    exact hnf ((mem_joinNonFree_iff_of_mem_cone hI' hx').2 ⟨t, by omega⟩)
  -- the lexicographically positive representative of `±x_r`
  have hS : ∀ r, S (σ.symm r) = S' (σ'.symm r) := by
    intro r
    have h1 := chain_succ_toLex_pos hI hfree hx (σ.symm r)
    have h2 := chain_succ_toLex_pos hI' hfree' hx' (σ'.symm r)
    rw [chain_succ, Equiv.apply_symm_apply, ofLp_signFlip] at h1 h2
    exact eq_zero_of_toLex_pos_signFlip h1 h2
  have hc : ∀ t : Fin k, toLex ⇑(chain σ S x ((t : ℕ) + 1)) =
      toLex ⇑(chain σ' S' x (((σ'.symm (σ t)) : ℕ) + 1)) := by
    intro t
    rw [chain_succ, chain_succ, Equiv.apply_symm_apply, ← hS, Equiv.symm_apply_apply]
  set τ : Equiv.Perm (Fin k) := σ.trans σ'.symm
  have hτ : ∀ t, τ t = σ'.symm (σ t) := fun t => rfl
  have hmono : StrictMono τ := by
    intro a b hab
    have h := strictMono_chain hI hfree hx hab
    simp only at h
    rw [hc, hc] at h
    rw [hτ, hτ]
    exact (strictMono_chain hI' hfree' hx').lt_iff_lt.1 h
  have hτ1 : ∀ t, τ t = t := fun t => by
    have := congrArg (fun e : Fin k ≃o Fin k => e t)
      (Subsingleton.elim (StrictMono.orderIsoOfSurjective τ hmono τ.surjective)
        (OrderIso.refl (Fin k)))
    simpa using this
  have hσ : σ = σ' := by
    ext t
    have := hτ1 t
    rw [hτ, Equiv.symm_apply_eq] at this
    rw [this]
  subst hσ
  have hSS : S = S' := funext fun t => by simpa using hS (σ t)
  subst hSS
  refine ⟨rfl, rfl, funext fun t => ?_⟩
  have h1 := hx t
  have h2 := hx' t
  rw [← signFlip_zero (⇑(chain σ S x ((t : ℕ) + 1) - chain σ S x t))] at h1 h2
  exact (LexPos.unique h1 h2 (hI t) (hI' t)).1

/-- Strata with all `i_t ≤ d + 1` determine their symbol. -/
theorem cell_eq_cell_iff_of_free {σ σ' : Equiv.Perm (Fin k)} {I I' : Fin k → ℕ}
    {S S' : Fin k → ZMod 2} (hk : 1 ≤ k) (hI : IsSymbol d I) (hI' : IsSymbol d I')
    (hfree : ∀ t, I t ≤ d + 1) :
    cell (d := d) σ I S = cell σ' I' S' ↔ σ = σ' ∧ S = S' ∧ I = I' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have ht : I ⟨0, hk⟩ ≠ d + 2 := by have := hfree ⟨0, hk⟩; omega
  obtain ⟨x, hx, hxs⟩ := cell_nonempty (σ := σ) S hI ht
  have hx' : x ∈ cell σ' I' S' := h ▸ ⟨hx, hxs⟩
  exact symbol_unique hI hI' hfree hx hx'.1

/-- The action of `W_k` on strata with all `i_t ≤ d + 1` is free. -/
theorem wkAct_image_cell_eq_iff {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hk : 1 ≤ k) (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) (g : Wk k) :
    wkAct g '' cell (d := d) σ I S = cell σ I S ↔ g = 1 := by
  refine ⟨fun h => ?_, by rintro rfl; simp [isGroupAct_wkAct.one]⟩
  rw [wkAct_image_cell, cell_eq_cell_iff_of_free hk hI hI hfree] at h
  obtain ⟨h1, h2, -⟩ := h
  have hπ : g.right = 1 := by
    have := congrArg (· * σ⁻¹) h1
    simpa using this
  ext1
  · apply Multiplicative.toAdd.injective
    funext r
    have := congrFun h2 (σ.symm r)
    simp only [hπ, Equiv.Perm.one_apply, Equiv.apply_symm_apply, add_eq_left] at this
    simpa using this
  · exact hπ

/-! ### Orbits in the top dimensions -/

/-- The dimension of the stratum `D^S_I(σ)`: the dimension of the cone `C^S_I(σ)` minus one
(`−1` for the empty stratum of the origin). -/
def cellDim (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2) : ℤ :=
  (coneDim (cone (d := d) σ I S) : ℤ) - 1

/-- `N₁ = (d + 1) k − 1`, the dimension of `X_{d,k}`. -/
def N₁ (d k : ℕ) : ℤ := ((d + 1) * k : ℕ) - 1

theorem cellDim_eq (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) :
    cellDim (d := d) σ I S = ((d + 1) * k : ℕ) - 1 - ((∑ t, (I t - 1) : ℕ) : ℤ) := by
  have h1 : ∑ t, I t = ∑ t, (I t - 1) + k := by
    have : ∑ t, I t = ∑ t, (I t - 1 + 1) := Finset.sum_congr rfl fun t _ => by
      have := hI t; simp only [mem_Icc] at this; omega
    rw [this, Finset.sum_add_distrib]; simp
  have h2 : ∑ t, (I t - 1) ≤ (d + 1) * k := by
    calc ∑ t, (I t - 1) ≤ ∑ _t : Fin k, (d + 1) := Finset.sum_le_sum fun t _ => by
            have := hI t; simp only [mem_Icc] at this; omega
      _ = (d + 1) * k := by simp [mul_comm]
  rw [cellDim, coneDim_cone σ S hI, h1]
  have : (d + 2) * k - (∑ t, (I t - 1) + k) = (d + 1) * k - ∑ t, (I t - 1) := by
    rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega
  rw [this]
  push_cast [h2]
  ring

/-- The strata of dimension `N₁` are those with `I = (1, …, 1)`. -/
theorem cellDim_eq_N₁_iff (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ} (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) : cellDim (d := d) σ I S = N₁ d k ↔ ∀ t, I t = 1 := by
  rw [cellDim_eq σ S hI, N₁]
  constructor
  · intro h t
    have h0 : ∑ t, (I t - 1) = 0 := by omega
    have := (Finset.sum_eq_zero_iff.1 h0) t (Finset.mem_univ _)
    have := hI t
    simp only [mem_Icc] at this
    omega
  · intro h
    simp [h]

/-- The strata of dimension `N₁ − 1` are those with `I = (1, …, 1, 2, 1, …, 1)`. -/
theorem cellDim_eq_N₁_sub_one_iff (σ : Equiv.Perm (Fin k)) {I : Fin k → ℕ}
    (S : Fin k → ZMod 2) (hI : IsSymbol d I) :
    cellDim (d := d) σ I S = N₁ d k - 1 ↔ ∃ t, I = Function.update (fun _ => 1) t 2 := by
  rw [cellDim_eq σ S hI, N₁]
  have hI1 : ∀ t, 1 ≤ I t := fun t => (mem_Icc.1 (hI t)).1
  constructor
  · intro h
    have h1 : ∑ t, (I t - 1) = 1 := by omega
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun t => I t - 1) (by omega)
    have h2 := Finset.add_sum_erase Finset.univ (fun t => I t - 1) (Finset.mem_univ t)
    rw [h1] at h2
    have hrest : ∑ s ∈ Finset.univ.erase t, (I s - 1) = 0 := by simp at ht; omega
    refine ⟨t, funext fun s => ?_⟩
    rcases eq_or_ne s t with rfl | hst
    · simp only [Function.update_self]
      have := hI1 s
      simp at ht
      omega
    · simp only [Function.update_of_ne hst]
      have := (Finset.sum_eq_zero_iff.1 hrest) s (by simp [hst])
      have := hI1 s
      omega
  · rintro ⟨t, rfl⟩
    have : ∑ s, (Function.update (fun _ : Fin k => 1) t 2 s - 1) = 1 := by
      have : (fun s => Function.update (fun _ : Fin k => 1) t 2 s - 1) = Pi.single t 1 := by
        funext s
        rcases eq_or_ne s t with rfl | hst
        · simp
        · simp [Function.update_of_ne hst, Pi.single_eq_of_ne hst]
      rw [this, Finset.sum_pi_single']
      simp
    rw [this]
    push_cast
    ring

/-- The representative `D^{+,…,+}_{1,…,1}(id)` of the top-dimensional orbit. -/
def topCell (d k : ℕ) : Set (Amb d k) := cell 1 (fun _ => 1) 0

/-- The representative `D^{+,…,+}_{1,…,2,…,1}(id)` (with `2` at the position `t`) of an orbit
of dimension `N₁ − 1`. -/
def codimOneCell (d : ℕ) (t : Fin k) : Set (Amb d k) := cell 1 (Function.update (fun _ => 1) t 2) 0

theorem isSymbol_one : IsSymbol d (fun _ : Fin k => 1) := fun _ => by simp

theorem isSymbol_update (t : Fin k) : IsSymbol d (Function.update (fun _ : Fin k => 1) t 2) :=
  fun s => by
    rcases eq_or_ne s t with rfl | h
    · simp
    · simp [Function.update_of_ne h]

/-- **Theorem 3.11** of arXiv:1509.02959 (without the CW structure): the strata of maximal
dimension `N₁ = (d + 1) k − 1` form one free `W_k`-orbit, the orbit of
`D^{+,…,+}_{1,…,1}(id)`. -/
theorem top_cells_one_orbit (hk : 1 ≤ k) :
    (∀ σ I S, IsSymbol d I → cellDim (d := d) σ I S = N₁ d k →
      ∃ g : Wk k, cell σ I S = wkAct g '' topCell d k) ∧
    (∀ g h : Wk k, wkAct g '' topCell d k = wkAct h '' topCell d k → g = h) := by
  refine ⟨fun σ I S hI hdim => ?_, fun g h hgh => ?_⟩
  · have hI1 : I = fun _ => 1 := funext ((cellDim_eq_N₁_iff σ S hI).1 hdim)
    subst hI1
    obtain ⟨g, hg⟩ := exists_wkAct_image_cell (d := d) 1 σ (fun _ => 1) 0 S
    exact ⟨g, hg.symm⟩
  · have := congrArg (wkAct h⁻¹ '' ·) hgh
    simp only [image_image, ← isGroupAct_wkAct.mul, inv_mul_cancel, isGroupAct_wkAct.one,
      image_id'] at this
    have h1 := (wkAct_image_cell_eq_iff (σ := 1) (S := 0) hk isSymbol_one (fun _ => by omega)
      (h⁻¹ * g)).1 this
    rw [inv_mul_eq_one] at h1
    exact h1.symm

/-- **Theorem 3.11** of arXiv:1509.02959 (without the CW structure): for `d ≥ 1` the strata of
dimension `N₁ − 1` form `k` free `W_k`-orbits, the orbits of
`D^{+,…,+}_{1,…,2,…,1}(id)` for the `k` positions of the `2`. -/
theorem codim_one_cells_k_orbits (hd : 1 ≤ d) :
    (∀ σ I S, IsSymbol d I → cellDim (d := d) σ I S = N₁ d k - 1 →
      ∃ (t : Fin k) (g : Wk k), cell σ I S = wkAct g '' codimOneCell d t) ∧
    (∀ (t t' : Fin k) (g g' : Wk k),
      wkAct g '' codimOneCell d t = wkAct g' '' codimOneCell d t' → t = t' ∧ g = g') := by
  refine ⟨fun σ I S hI hdim => ?_, fun t t' g g' hgg => ?_⟩
  · obtain ⟨t, rfl⟩ := (cellDim_eq_N₁_sub_one_iff σ S hI).1 hdim
    obtain ⟨g, hg⟩ := exists_wkAct_image_cell (d := d) 1 σ (Function.update (fun _ => 1) t 2) 0 S
    exact ⟨t, g, hg.symm⟩
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ t).elim0
    have hfree : ∀ t s, Function.update (fun _ : Fin k => 1) t 2 s ≤ d + 1 := fun t s => by
      rcases eq_or_ne s t with rfl | h
      · simp; omega
      · simp [Function.update_of_ne h]
    have := congrArg (wkAct g'⁻¹ '' ·) hgg
    simp only [image_image, ← isGroupAct_wkAct.mul, inv_mul_cancel, isGroupAct_wkAct.one,
      image_id'] at this
    have h2 : wkAct (g'⁻¹ * g) '' codimOneCell d t = codimOneCell d t' := this
    rw [codimOneCell, codimOneCell, wkAct_image_cell,
      cell_eq_cell_iff_of_free hk (isSymbol_update t) (isSymbol_update t') (hfree t)] at h2
    obtain ⟨-, -, hI⟩ := h2
    have htt : t = t' := by
      by_contra hne
      have := congrFun hI t
      simp [Function.update_of_ne hne] at this
    subst htt
    refine ⟨rfl, ?_⟩
    have h3 : wkAct (g'⁻¹ * g) '' codimOneCell d t = codimOneCell d t := this
    have := (wkAct_image_cell_eq_iff hk (isSymbol_update t) (hfree t) (g'⁻¹ * g)).1 h3
    rw [inv_mul_eq_one] at this
    exact this.symm

end HyperplaneEOT.Strata
