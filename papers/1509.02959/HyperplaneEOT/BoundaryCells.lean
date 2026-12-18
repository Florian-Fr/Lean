module

public import HyperplaneEOT.StrataCW
public import HyperplaneEOT.StrataExamples
public import TopComb.CW.ConeChains

@[expose] public section

/-!
# arXiv:1509.02959, Example 3.12: the facets of the cell `θ`

The cell `θ = D^{+,…,+}_{ℓ+1,1,…,1}(id)` of Example 3.12 is the stratum of the cone
`0 <_{ℓ+1} x_1 <_1 x_2 <_1 ⋯ <_1 x_k`. In the slice `S = {x_{1,1} = ⋯ = x_{ℓ,1} = 0}` (its span) it
is cut out by the `k` **gap functionals** `g_1 = x_{ℓ+1,1}` and `g_r = x_{1,r} − x_{1,r−1}`
(`gapL`): `θ = S ∩ {g_r > 0 for all r}` (`mem_thetaCone_iff`). The walls are `V_r = S ∩ ker g_r`.

This file shows that the facets of `θ` in the cone complex of `X_{d,k}` (the members of one
dimension less in its closure) are exactly the cells `γ` listed in Example 3.12
(`isFacet_iff`): a facet contains a point that lies on exactly one wall `V_r` and outside finitely
many further hyperplanes of `V_r` (`TopComb.CW.ConeChains.exists_mem_forall_notMem`), and such a
point lies in one of the listed cells (`mem_γ…`).

Columns and coordinates are numbered from `0`: the paper's `x_{t,r}` is `x (r − 1) (t − 1)`, the
wall `V_r` is `wallV hℓ (r − 1)`.
-/

noncomputable section

open Set Module Submodule Topology TopComb.MassPartition TopComb.CW TopComb.CW.ConeChains
open TopComb.Hyperoctahedral (Amb joinSphere jnK joinNonFree)

namespace HyperplaneEOT.Strata

variable {d k ℓ : ℕ}

/-! ### Lexicographic positivity in small indices -/

theorem lexPos_one_iff {v : Fin (d + 1) → ℝ} : LexPos 1 v ↔ 0 < v 0 := by
  constructor
  · intro h; exact h.2 0 rfl
  · intro h
    refine ⟨fun t ht => by omega, fun t ht => ?_⟩
    rwa [show t = 0 from Fin.ext (by simpa using ht)]

theorem lexPos_two_iff (hd : 1 ≤ d) {v : Fin (d + 1) → ℝ} :
    LexPos 2 v ↔ v 0 = 0 ∧ 0 < v ⟨1, by omega⟩ := by
  constructor
  · intro h
    exact ⟨h.1 0 (by simp), h.2 ⟨1, by omega⟩ rfl⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have : (t : ℕ) = 0 := by omega
      rwa [show t = 0 from Fin.ext (by rw [this]; rfl)]
    · rwa [show t = ⟨1, by omega⟩ from Fin.ext (by simp at ht ⊢; omega)]

theorem lexPos_succ_iff (hℓ : ℓ < d + 1) {v : Fin (d + 1) → ℝ} :
    LexPos (ℓ + 1) v ↔ (∀ j : Fin (d + 1), (j : ℕ) < ℓ → v j = 0) ∧ 0 < v ⟨ℓ, hℓ⟩ := by
  constructor
  · intro h
    exact ⟨fun j hj => h.1 j (by omega), h.2 ⟨ℓ, hℓ⟩ rfl⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun j hj => h0 j (by omega), fun j hj => ?_⟩
    rwa [show j = ⟨ℓ, hℓ⟩ from Fin.ext (by simp at hj ⊢; omega)]

/-! ### Coordinates, the slice and the gap functionals -/

/-- The coordinate `x r j` as a linear functional. -/
def coordL (r : Fin k) (j : Fin (d + 1)) : Amb d k →ₗ[ℝ] ℝ where
  toFun x := x r j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordL_apply (r : Fin k) (j : Fin (d + 1)) (x : Amb d k) :
    coordL r j x = x r j := rfl

/-- The index `ℓ` of a coordinate, for `ℓ < d`. -/
def jℓ (hℓ : ℓ < d) : Fin (d + 1) := ⟨ℓ, by omega⟩

/-- The index `ℓ + 1` of a coordinate, for `ℓ < d`. -/
def jℓ₁ (hℓ : ℓ < d) : Fin (d + 1) := ⟨ℓ + 1, by omega⟩

/-- The index `1` of a coordinate, for `ℓ < d`. -/
def j₁ (hℓ : ℓ < d) : Fin (d + 1) := ⟨1, by omega⟩

variable [NeZero k]

/-- The slice `S = {x_{0,j} = 0 for j < ℓ}`, the span of `θ`. -/
def sliceS (d k ℓ : ℕ) [NeZero k] : Submodule ℝ (Amb d k) where
  carrier := {x | ∀ j : Fin (d + 1), (j : ℕ) < ℓ → x 0 j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := by simp
  smul_mem' c x hx j hj := by simp [hx j hj]

theorem mem_sliceS {x : Amb d k} : x ∈ sliceS d k ℓ ↔ ∀ j : Fin (d + 1), (j : ℕ) < ℓ → x 0 j = 0 :=
  Iff.rfl

/-- The gap functionals: `g_0 = x_{0,ℓ}` and `g_r = x_{r,0} − x_{r−1,0}` for `r ≠ 0`. -/
def gapL (hℓ : ℓ < d) (r : Fin k) : Amb d k →ₗ[ℝ] ℝ :=
  if r = 0 then coordL 0 (jℓ hℓ) else coordL r 0 - coordL (prevCol r) 0

theorem gapL_zero (hℓ : ℓ < d) (x : Amb d k) : gapL hℓ 0 x = x 0 (jℓ hℓ) := by
  simp [gapL]

theorem gapL_ne (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (x : Amb d k) :
    gapL hℓ r x = x r 0 - x (prevCol r) 0 := by
  simp [gapL, hr]

/-- The wall `V_r = S ∩ ker g_r`. -/
def wallV (hℓ : ℓ < d) (r : Fin k) : Submodule ℝ (Amb d k) :=
  sliceS d k ℓ ⊓ LinearMap.ker (gapL hℓ r)

/-- A point of the wall `r` that lies on no other wall: `x ∈ S`, `g_r x = 0`, `g_t x > 0` for
`t ≠ r`. -/
def OnWall (hℓ : ℓ < d) (r : Fin k) (x : Amb d k) : Prop :=
  x ∈ sliceS d k ℓ ∧ gapL hℓ r x = 0 ∧ ∀ t, t ≠ r → 0 < gapL hℓ t x

theorem fin_ne_zero_iff {r : Fin k} : r ≠ 0 ↔ (r : ℕ) ≠ 0 :=
  ⟨fun h h' => h (Fin.ext (by simpa using h')), fun h h' => h (by simp [h'])⟩

/-- The cone of `θ`: `S ∩ {g_r > 0 for all r}`. -/
theorem mem_thetaCone_iff (hℓ : ℓ < d) {x : Amb d k} :
    x ∈ cone 1 (ex312ThetaIdx ℓ) 0 ↔ x ∈ sliceS d k ℓ ∧ ∀ r, 0 < gapL hℓ r x := by
  rw [ex312Theta_cone]
  simp only [mem_ofPred_eq]
  rw [lexPos_succ_iff (by omega)]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    refine ⟨h0, fun r => ?_⟩
    by_cases hr : r = 0
    · subst hr; rw [gapL_zero]; exact h1
    · rw [gapL_ne hℓ hr]
      have := lexPos_one_iff.1 (h r (fin_ne_zero_iff.1 hr))
      simpa using this
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, by simpa [gapL_zero, jℓ] using h 0⟩, fun r hr => ?_⟩
    rw [lexPos_one_iff]
    have := h r
    rw [gapL_ne hℓ (fin_ne_zero_iff.2 hr)] at this
    simpa using this

theorem onWall_of (hℓ : ℓ < d) {r : Fin k} {y : Amb d k} (hS : y ∈ sliceS d k ℓ)
    (hr : gapL hℓ r y = 0) (h0 : r ≠ 0 → 0 < y 0 (jℓ hℓ))
    (h : ∀ t : Fin k, t ≠ 0 → t ≠ r → y (prevCol t) 0 < y t 0) : OnWall hℓ r y := by
  refine ⟨hS, hr, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; rw [gapL_zero]; exact h0 (Ne.symm ht)
  · rw [gapL_ne hℓ ht0]; linarith [h t ht0 ht]

theorem OnWall.gap_pos (hℓ : ℓ < d) {r t : Fin k} {x : Amb d k} (hx : OnWall hℓ r x)
    (ht0 : t ≠ 0) (htr : t ≠ r) : x (prevCol t) 0 < x t 0 := by
  have := hx.2.2 t htr
  rw [gapL_ne hℓ ht0] at this
  linarith

theorem OnWall.gap_eq (hℓ : ℓ < d) {r : Fin k} {x : Amb d k} (hx : OnWall hℓ r x)
    (hr0 : r ≠ 0) : x r 0 = x (prevCol r) 0 := by
  have := hx.2.1
  rw [gapL_ne hℓ hr0] at this
  linarith

theorem OnWall.zero_pos (hℓ : ℓ < d) {r : Fin k} {x : Amb d k} (hx : OnWall hℓ r x)
    (hr0 : r ≠ 0) : 0 < x 0 (jℓ hℓ) := by
  have := hx.2.2 0 (Ne.symm hr0)
  rwa [gapL_zero] at this

/-- On the wall `0`, `x_{0,0} = 0`. -/
theorem OnWall.zero_zero (hℓ : ℓ < d) {x : Amb d k} (hx : OnWall hℓ 0 x) : x 0 0 = 0 := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · have := hx.2.1
    rw [gapL_zero] at this
    convert this
    exact Fin.ext (by simp [jℓ, h])
  · exact hx.1 0 (by simpa using h)

/-- On the wall `1`, for `ℓ ≥ 1`, `x_{0,0} = x_{1,0} = 0`. -/
theorem OnWall.one_zero (hℓ : ℓ < d) (hℓ1 : 1 ≤ ℓ) {r : Fin k} (hr : (r : ℕ) = 1) {x : Amb d k}
    (hx : OnWall hℓ r x) : x 0 0 = 0 ∧ x r 0 = 0 := by
  have h0 : x 0 0 = 0 := hx.1 0 (by simp; omega)
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  refine ⟨h0, ?_⟩
  rw [hx.gap_eq hℓ hr0, show prevCol r = 0 from Fin.ext (by simp [prevCol, hr]), h0]

/-! ### The cells of the walls -/

omit [NeZero k] in
theorem prevCol_val (r : Fin k) : (prevCol r : ℕ) = r - 1 := rfl

omit [NeZero k] in
theorem wkAct_flip_self {α : Type*} [Neg α] (i : Fin k) (x : Fin k → α) :
    wkAct (Wk.flip i) x i = -x i := by
  rw [wkAct_flip, Function.update_self]

omit [NeZero k] in
theorem wkAct_flip_ne {α : Type*} [Neg α] {i t : Fin k} (h : t ≠ i) (x : Fin k → α) :
    wkAct (Wk.flip i) x t = x t := by
  rw [wkAct_flip, Function.update_of_ne h]

omit [NeZero k] in
theorem wkAct_swap_apply {α : Type*} [Neg α] (a b t : Fin k) (x : Fin k → α) :
    wkAct (Wk.perm (Equiv.swap a b)) x t = x (Equiv.swap a b t) := by
  rw [wkAct_perm, Function.comp_apply, Equiv.symm_swap]

omit [NeZero k] in
theorem mem_wkAct_image_of {g : Wk k} {c : Set (Amb d k)} {x : Amb d k}
    (h : wkAct g⁻¹ x ∈ c) : x ∈ wkAct g '' c :=
  ⟨_, h, wkAct_wkAct_inv g x⟩

omit [NeZero k] in
theorem wkAct_inv_of_involutive {g : Wk k} (hg : ∀ y : Amb d k, wkAct g (wkAct g y) = y)
    (x : Amb d k) : wkAct g⁻¹ x = wkAct g x := by
  conv_lhs => rw [← hg x]
  exact wkAct_inv_wkAct g _

omit [NeZero k] in
theorem wkAct_flip_flip (i : Fin k) (y : Amb d k) :
    wkAct (Wk.flip i) (wkAct (Wk.flip i) y) = y := by
  funext t
  by_cases h : t = i
  · subst h; rw [wkAct_flip_self, wkAct_flip_self, neg_neg]
  · rw [wkAct_flip_ne h, wkAct_flip_ne h]

omit [NeZero k] in
theorem wkAct_swap_swap (a b : Fin k) (y : Amb d k) :
    wkAct (Wk.perm (Equiv.swap a b)) (wkAct (Wk.perm (Equiv.swap a b)) y) = y := by
  funext t
  rw [wkAct_swap_apply, wkAct_swap_apply, Equiv.swap_apply_self]

/-- The cone of `γ_1 = D^{+,…,+}_{ℓ+2,1,…,1}(id)`. -/
def γ₁C (d ℓ : ℕ) : Set (Amb d k) := cone 1 (ex312Idx₁ ℓ) 0

/-- The cone of `γ_2 = D^{−,+,…,+}_{ℓ+2,1,…,1}(id)`. -/
def γ₂C (d ℓ : ℕ) : Set (Amb d k) := cone 1 (ex312Idx₁ ℓ) (Pi.single 0 1)

/-- The cone of `γ_{2r+1}` (`2` at the `0`-based position `r`). -/
def γOddC (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) := cone 1 (ex312Idx ℓ r) 0

/-- The cone of `γ_{2r+2}`, the permutation exchanging `r − 1` and `r`. -/
def γEvenC (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) :=
  cone (Equiv.swap (prevCol r) r) (ex312Idx ℓ r) 0

/-- The cone of `D^{+,−,+,…,+}_{ℓ+1,2,1,…,1}(id)` (`γ_4` for `ℓ ≥ 2`, `γ_{31}` for `ℓ = 1`). -/
def γSignC (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) := cone 1 (ex312Idx ℓ r) (Pi.single r 1)

/-- The cone of `γ_{33} = D^{−,+,…,+}_{2,2,1,…,1}(2,1,3,…,k)` (for `ℓ = 1`). -/
def γ33C (d ℓ : ℕ) (r : Fin k) : Set (Amb d k) :=
  cone (Equiv.swap (prevCol r) r) (ex312Idx ℓ r) (Pi.single (prevCol r) 1)

theorem image_γ₁C : wkAct (Wk.flip 0) '' γ₁C (k := k) d ℓ = γ₂C d ℓ := by
  rw [γ₁C, wkAct_flip_image_cone, zero_add]
  rfl

omit [NeZero k] in
theorem image_γOddC (r : Fin k) :
    wkAct (Wk.perm (Equiv.swap (prevCol r) r)) '' γOddC d ℓ r = γEvenC d ℓ r := by
  rw [γOddC, wkAct_perm_image_cone, mul_one]
  rfl

omit [NeZero k] in
theorem image_γOddC_flip (r : Fin k) : wkAct (Wk.flip r) '' γOddC d ℓ r = γSignC d ℓ r := by
  rw [γOddC, wkAct_flip_image_cone, zero_add]
  rfl

theorem image_γOddC_flip_perm {r : Fin k} (hr : (r : ℕ) = 1) :
    wkAct (Wk.perm (Equiv.swap 0 r) * Wk.flip 0) '' γOddC d ℓ r = γ33C d ℓ r := by
  have h0 : prevCol r = 0 := Fin.ext (by simp [prevCol, hr])
  rw [← image_wkAct_image, γOddC, wkAct_flip_image_cone, wkAct_perm_image_cone, mul_one,
    zero_add, γ33C, h0]
  rfl

/-! ### Generic points of the walls lie in the listed cells -/

theorem mem_γ₁C (hℓ : ℓ < d) {x : Amb d k} (hx : OnWall hℓ 0 x) (h : 0 < x 0 (jℓ₁ hℓ)) :
    x ∈ γ₁C d ℓ := by
  rw [γ₁C, mem_cone_one]
  intro t
  by_cases ht : (t : ℕ) = 0
  · have ht' : t = 0 := Fin.ext (by simpa using ht)
    subst ht'
    simp only [ex312Idx₁, Fin.val_zero, ↓reduceIte, Pi.zero_apply, signFlip_zero, sub_zero]
    rw [show ℓ + 2 = (ℓ + 1) + 1 by ring, lexPos_succ_iff (by omega)]
    refine ⟨fun j hj => ?_, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hx.1 j hj
    · have := hx.2.1
      rw [gapL_zero] at this
      convert this
      exact Fin.ext hj
  · simp only [ex312Idx₁, ht, ↓reduceIte, Pi.zero_apply, signFlip_zero]
    rw [lexPos_one_iff, PiLp.sub_apply, sub_pos]
    exact hx.gap_pos hℓ (fin_ne_zero_iff.2 ht) (fin_ne_zero_iff.2 ht)

theorem mem_γOddC (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) {x : Amb d k} (hx : OnWall hℓ r x)
    (h : x (prevCol r) (j₁ hℓ) < x r (j₁ hℓ)) : x ∈ γOddC d ℓ r := by
  rw [γOddC, mem_cone_one]
  intro t
  by_cases ht : (t : ℕ) = 0
  · have ht' : t = 0 := Fin.ext (by simpa using ht)
    subst ht'
    simp only [ex312Idx, Fin.val_zero, ↓reduceIte, Pi.zero_apply, signFlip_zero, sub_zero]
    rw [lexPos_succ_iff (by omega)]
    exact ⟨hx.1, hx.zero_pos hℓ hr⟩
  · by_cases htr : t = r
    · subst htr
      simp only [ex312Idx, ht, ↓reduceIte, Pi.zero_apply, signFlip_zero]
      rw [lexPos_two_iff (by omega), PiLp.sub_apply, PiLp.sub_apply, hx.gap_eq hℓ hr, sub_self,
        sub_pos]
      exact ⟨rfl, h⟩
    · simp only [ex312Idx, ht, htr, ↓reduceIte, Pi.zero_apply, signFlip_zero]
      rw [lexPos_one_iff, PiLp.sub_apply, sub_pos]
      exact hx.gap_pos hℓ (fin_ne_zero_iff.2 ht) htr

theorem mem_γ₂C (hℓ : ℓ < d) {x : Amb d k} (hx : OnWall hℓ 0 x) (h : x 0 (jℓ₁ hℓ) < 0) :
    x ∈ γ₂C d ℓ := by
  rw [← image_γ₁C]
  refine mem_wkAct_image_of ?_
  rw [wkAct_inv_of_involutive (wkAct_flip_flip 0)]
  have hx00 := hx.zero_zero hℓ
  refine mem_γ₁C hℓ
    (onWall_of hℓ (fun j hj => ?_) ?_ (fun h0 => absurd rfl h0) fun t ht0 _ => ?_) ?_
  · rw [wkAct_flip_self, PiLp.neg_apply, hx.1 j hj, neg_zero]
  · rw [gapL_zero, wkAct_flip_self, PiLp.neg_apply]
    have := hx.2.1
    rw [gapL_zero] at this
    rw [this, neg_zero]
  · rw [wkAct_flip_ne ht0]
    by_cases hp : prevCol t = 0
    · rw [hp, wkAct_flip_self, PiLp.neg_apply, hx00, neg_zero]
      have := hx.gap_pos hℓ ht0 ht0
      rwa [hp, hx00] at this
    · rw [wkAct_flip_ne hp]
      exact hx.gap_pos hℓ ht0 ht0
  · rw [wkAct_flip_self, PiLp.neg_apply]
    linarith

theorem eq_zero_of_val_eq_zero {n : ℕ} {j : Fin (n + 1)} (h : (j : ℕ) = 0) : j = 0 :=
  Fin.ext (by rw [h]; rfl)

omit [NeZero k] in
theorem fin_eq_iff_val {a b : Fin k} : a = b ↔ (a : ℕ) = b := Fin.ext_iff

/-- Discharges `a ≠ b` for columns from their values. -/
local macro "finne" : tactic =>
  `(tactic| (rw [Ne, fin_eq_iff_val]; (try simp only [prevCol_val, Fin.val_zero]); omega))

theorem mem_γEvenC (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (hgen : ℓ = 0 ∨ 2 ≤ (r : ℕ))
    {x : Amb d k} (hx : OnWall hℓ r x) (h : x r (j₁ hℓ) < x (prevCol r) (j₁ hℓ)) :
    x ∈ γEvenC d ℓ r := by
  rw [← image_γOddC]
  refine mem_wkAct_image_of ?_
  rw [wkAct_inv_of_involutive (wkAct_swap_swap _ _)]
  have hr0 : (r : ℕ) ≠ 0 := fin_ne_zero_iff.1 hr
  have hpr : (prevCol r : ℕ) = r - 1 := rfl
  have hgap := hx.gap_eq hℓ hr
  refine mem_γOddC hℓ hr (onWall_of hℓ (fun j hj => ?_) ?_ (fun _ => ?_) fun t ht0 htr => ?_) ?_
  · rw [wkAct_swap_apply]
    rcases hgen with hl | hl
    · omega
    · rw [Equiv.swap_apply_of_ne_of_ne (by finne)
        (by finne)]
      exact hx.1 j hj
  · rw [gapL_ne hℓ hr, wkAct_swap_apply, wkAct_swap_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_left, hgap, sub_self]
  · rw [wkAct_swap_apply]
    by_cases h1 : (r : ℕ) = 1
    · have hl : ℓ = 0 := by omega
      have hp0 : prevCol r = 0 := Fin.ext (by simp [hpr, h1])
      rw [← hp0, Equiv.swap_apply_left, show jℓ hℓ = 0 from Fin.ext (by simp [jℓ, hl]), hgap, hp0]
      have := hx.zero_pos hℓ hr
      rwa [show jℓ hℓ = 0 from Fin.ext (by simp [jℓ, hl])] at this
    · rw [Equiv.swap_apply_of_ne_of_ne (by finne)
        (by finne)]
      exact hx.zero_pos hℓ hr
  · have ht0' : (t : ℕ) ≠ 0 := fin_ne_zero_iff.1 ht0
    have htr' : (t : ℕ) ≠ r := fun h' => htr (Fin.ext h')
    have hpt : (prevCol t : ℕ) = t - 1 := rfl
    rw [wkAct_swap_apply, wkAct_swap_apply]
    by_cases ht1 : (t : ℕ) = r - 1
    · -- `t = r − 1`
      have : t = prevCol r := Fin.ext (by simp [hpr, ht1])
      rw [this, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (by finne)
        (by finne), hgap]
      have := hx.gap_pos hℓ (show prevCol r ≠ 0 from fin_ne_zero_iff.2 (by simp [hpr]; omega))
        (show prevCol r ≠ r from fun h' => by
          have := congrArg Fin.val h'; simp [hpr] at this; omega)
      exact this
    · by_cases ht2 : (t : ℕ) = r + 1
      · -- `t = r + 1`
        have hpt' : prevCol t = r := Fin.ext (by simp [hpt, ht2])
        rw [hpt', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
          (by finne)
          (by finne), ← hgap]
        have := hx.gap_pos hℓ ht0 htr
        rwa [hpt'] at this
      · rw [Equiv.swap_apply_of_ne_of_ne (by finne)
          (by finne), Equiv.swap_apply_of_ne_of_ne
          (by finne)
          (by finne)]
        exact hx.gap_pos hℓ ht0 htr
  · rw [wkAct_swap_apply, wkAct_swap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h

theorem mem_γSignC (hℓ : ℓ < d) (hℓ1 : 1 ≤ ℓ) {r : Fin k} (hr : (r : ℕ) = 1) {x : Amb d k}
    (hx : OnWall hℓ r x) (h : x r (j₁ hℓ) < -x 0 (j₁ hℓ)) : x ∈ γSignC d ℓ r := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  obtain ⟨hx00, hxr0⟩ := hx.one_zero hℓ hℓ1 hr
  rw [← image_γOddC_flip]
  refine mem_wkAct_image_of ?_
  rw [wkAct_inv_of_involutive (wkAct_flip_flip _)]
  refine mem_γOddC hℓ hr0 (onWall_of hℓ (fun j hj => ?_) ?_ (fun _ => ?_) fun t ht0 htr => ?_) ?_
  · rw [wkAct_flip_ne (Ne.symm hr0)]; exact hx.1 j hj
  · rw [gapL_ne hℓ hr0, wkAct_flip_self, hp0, wkAct_flip_ne (Ne.symm hr0), PiLp.neg_apply,
      hxr0, hx00]; simp
  · rw [wkAct_flip_ne (Ne.symm hr0)]; exact hx.zero_pos hℓ hr0
  · rw [wkAct_flip_ne htr]
    by_cases hp : prevCol t = r
    · rw [hp, wkAct_flip_self, PiLp.neg_apply, hxr0, neg_zero]
      have := hx.gap_pos hℓ ht0 htr
      rwa [hp, hxr0] at this
    · rw [wkAct_flip_ne hp]; exact hx.gap_pos hℓ ht0 htr
  · rw [hp0, wkAct_flip_self, wkAct_flip_ne (Ne.symm hr0), PiLp.neg_apply]
    linarith

theorem mem_γEvenC_one (hℓ : ℓ < d) (hℓ1 : ℓ = 1) {r : Fin k} (hr : (r : ℕ) = 1) {x : Amb d k}
    (hx : OnWall hℓ r x) (h1 : 0 < x r (j₁ hℓ)) (h2 : x r (j₁ hℓ) < x 0 (j₁ hℓ)) :
    x ∈ γEvenC d ℓ r := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  obtain ⟨hx00, hxr0⟩ := hx.one_zero hℓ (by omega) hr
  have hjl : jℓ hℓ = j₁ hℓ := Fin.ext (by simp [jℓ, j₁, hℓ1])
  rw [← image_γOddC]
  refine mem_wkAct_image_of ?_
  rw [wkAct_inv_of_involutive (wkAct_swap_swap _ _)]
  refine mem_γOddC hℓ hr0 (onWall_of hℓ (fun j hj => ?_) ?_ (fun _ => ?_) fun t ht0 htr => ?_) ?_
  · rw [wkAct_swap_apply, hp0, Equiv.swap_apply_left]
    rw [eq_zero_of_val_eq_zero (by omega : (j : ℕ) = 0)]
    exact hxr0
  · rw [gapL_ne hℓ hr0, wkAct_swap_apply, wkAct_swap_apply, hp0, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hxr0, hx00, sub_self]
  · rw [wkAct_swap_apply, hp0, Equiv.swap_apply_left, hjl]; exact h1
  · rw [wkAct_swap_apply, wkAct_swap_apply, hp0, Equiv.swap_apply_of_ne_of_ne ht0 htr]
    by_cases hp : prevCol t = r
    · rw [hp, Equiv.swap_apply_right, hx00]
      have := hx.gap_pos hℓ ht0 htr
      rwa [hp, hxr0] at this
    · have hp' : prevCol t ≠ 0 := fun h' => by
        have := congrArg Fin.val h'
        simp only [prevCol_val, Fin.val_zero] at this
        exact ht0 (Fin.ext (by
          have : (t : ℕ) ≠ 0 := fin_ne_zero_iff.1 ht0
          have : (t : ℕ) ≠ 1 := fun h'' => htr (Fin.ext (by omega))
          simp; omega))
      rw [Equiv.swap_apply_of_ne_of_ne hp' hp]
      exact hx.gap_pos hℓ ht0 htr
  · rw [wkAct_swap_apply, wkAct_swap_apply, hp0, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h2

theorem mem_γ33C (hℓ : ℓ < d) (hℓ1 : ℓ = 1) {r : Fin k} (hr : (r : ℕ) = 1) {x : Amb d k}
    (hx : OnWall hℓ r x) (h1 : -x 0 (j₁ hℓ) < x r (j₁ hℓ)) (h2 : x r (j₁ hℓ) < 0) :
    x ∈ γ33C d ℓ r := by
  have hr0 : r ≠ 0 := fin_ne_zero_iff.2 (by omega)
  have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, hr])
  obtain ⟨hx00, hxr0⟩ := hx.one_zero hℓ (by omega) hr
  have hjl : jℓ hℓ = j₁ hℓ := Fin.ext (by simp [jℓ, j₁, hℓ1])
  rw [← image_γOddC_flip_perm hr]
  refine mem_wkAct_image_of ?_
  rw [mul_inv_rev, isGroupAct_wkAct.mul, wkAct_inv_of_involutive (wkAct_flip_flip _),
    wkAct_inv_of_involutive (wkAct_swap_swap _ _)]
  set y := wkAct (Wk.flip 0) (wkAct (Wk.perm (Equiv.swap 0 r)) x)
  have hy0 : y 0 = -x r := by
    simp only [y, wkAct_flip_self, wkAct_swap_apply, Equiv.swap_apply_left]
  have hyr : y r = x 0 := by
    show wkAct (Wk.flip 0) (wkAct (Wk.perm (Equiv.swap 0 r)) x) r = x 0
    rw [wkAct_flip_ne hr0, wkAct_swap_apply, Equiv.swap_apply_right]
  have hyt : ∀ t, t ≠ 0 → t ≠ r → y t = x t := fun t h0 hr' => by
    show wkAct (Wk.flip 0) (wkAct (Wk.perm (Equiv.swap 0 r)) x) t = x t
    rw [wkAct_flip_ne h0, wkAct_swap_apply, Equiv.swap_apply_of_ne_of_ne h0 hr']
  refine mem_γOddC hℓ hr0 (onWall_of hℓ (fun j hj => ?_) ?_ (fun _ => ?_) fun t ht0 htr => ?_) ?_
  · rw [hy0, eq_zero_of_val_eq_zero (by omega : (j : ℕ) = 0), PiLp.neg_apply, hxr0, neg_zero]
  · rw [gapL_ne hℓ hr0, hyr, hp0, hy0, PiLp.neg_apply, hxr0, hx00]; simp
  · rw [hy0, PiLp.neg_apply, hjl]; linarith
  · rw [hyt t ht0 htr]
    by_cases hp : prevCol t = r
    · rw [hp, hyr, hx00]
      have := hx.gap_pos hℓ ht0 htr
      rwa [hp, hxr0] at this
    · have hp' : prevCol t ≠ 0 := fun h' => by
        have := congrArg Fin.val h'
        simp only [prevCol_val, Fin.val_zero] at this
        have h3 : (t : ℕ) ≠ 0 := fin_ne_zero_iff.1 ht0
        have h4 : (t : ℕ) ≠ 1 := fun h'' => htr (Fin.ext (by omega))
        omega
      rw [hyt _ hp' hp]
      exact hx.gap_pos hℓ ht0 htr
  · rw [hp0, hy0, hyr, PiLp.neg_apply]
    linarith

/-! ### Dual vectors of the gap functionals and unit vectors -/

/-- Closes a case of a coordinate computation: an identity of numerals, or a contradiction among
the conditions on the indices. -/
local macro "close_case" : tactic =>
  `(tactic| first
    | rfl
    | (norm_num; done)
    | (exfalso; simp only [true_and, and_true, not_true_eq_false, and_false] at *; omega)
    | (exfalso; omega)
    | (exfalso; simp_all))

@[simp] theorem fin_val_zero : ((0 : Fin k) : ℕ) = 0 := by simp

/-- The vector `u_i ∈ S` with `g_t u_i = δ_{ti}`: `e_{0,ℓ}` for `i = 0 < ℓ`, otherwise the sum of
the unit vectors `e_{t,0}` over the columns `t ≥ i`. -/
def dualV (ℓ : ℕ) (i : Fin k) : Amb d k := fun s => WithLp.toLp 2 fun j =>
  if (i : ℕ) = 0 ∧ ℓ ≠ 0 then (if (s : ℕ) = 0 ∧ (j : ℕ) = ℓ then 1 else 0)
  else (if (i : ℕ) ≤ s ∧ (j : ℕ) = 0 then 1 else 0)

/-- The unit vector `e_{s₀,j₀}`. -/
def unitV (s₀ : Fin k) (j₀ : Fin (d + 1)) : Amb d k := fun s => WithLp.toLp 2 fun j =>
  if (s : ℕ) = s₀ ∧ (j : ℕ) = j₀ then 1 else 0

omit [NeZero k] in
theorem dualV_apply (i s : Fin k) (j : Fin (d + 1)) : dualV ℓ i s j =
    if (i : ℕ) = 0 ∧ ℓ ≠ 0 then (if (s : ℕ) = 0 ∧ (j : ℕ) = ℓ then 1 else 0)
    else (if (i : ℕ) ≤ s ∧ (j : ℕ) = 0 then 1 else 0) := rfl

omit [NeZero k] in
theorem unitV_apply (s₀ s : Fin k) (j₀ j : Fin (d + 1)) :
    unitV s₀ j₀ s j = if (s : ℕ) = s₀ ∧ (j : ℕ) = j₀ then 1 else 0 := rfl

theorem dualV_mem (i : Fin k) : dualV (d := d) ℓ i ∈ sliceS d k ℓ := by
  intro j hj
  rw [dualV_apply]
  simp only [fin_val_zero]
  split_ifs <;> close_case

theorem gapL_dualV (hℓ : ℓ < d) (t i : Fin k) :
    gapL hℓ t (dualV (d := d) ℓ i) = if (t : ℕ) = i then 1 else 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [gapL_zero, dualV_apply]
    simp only [fin_val_zero, jℓ]
    split_ifs <;> close_case
  · have ht' : (t : ℕ) ≠ 0 := fin_ne_zero_iff.1 ht
    have hpt : (prevCol t : ℕ) = t - 1 := rfl
    rw [gapL_ne hℓ ht, dualV_apply, dualV_apply]
    rw [hpt]
    have h0 : ((0 : Fin (d + 1)) : ℕ) = 0 := rfl
    simp only [h0]
    split_ifs <;> close_case

theorem unitV_mem {s₀ : Fin k} {j₀ : Fin (d + 1)} (h : (s₀ : ℕ) ≠ 0 ∨ ℓ ≤ j₀) :
    unitV s₀ j₀ ∈ sliceS d k ℓ := by
  intro j hj
  rw [unitV_apply]
  simp only [fin_val_zero]
  split_ifs <;> close_case

theorem gapL_unitV (hℓ : ℓ < d) (t s₀ : Fin k) {j₀ : Fin (d + 1)} (hj₀ : (j₀ : ℕ) ≠ 0)
    (hj₀' : (s₀ : ℕ) = 0 → (j₀ : ℕ) ≠ ℓ) : gapL hℓ t (unitV s₀ j₀) = 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [gapL_zero, unitV_apply]
    simp only [fin_val_zero, jℓ]
    split_ifs <;> close_case
  · rw [gapL_ne hℓ ht, unitV_apply, unitV_apply]
    have h0 : ((0 : Fin (d + 1)) : ℕ) = 0 := rfl
    simp only [h0]
    split_ifs <;> close_case

/-- The point `∑_{t ≠ r} u_t + c e`: on the wall `r`, `g_t = 1` for `t ≠ r`. -/
def wallPt (ℓ : ℕ) (r : Fin k) (e : Amb d k) (c : ℝ) : Amb d k :=
  ∑ t ∈ Finset.univ.erase r, dualV ℓ t + c • e

theorem gapL_wallPt (hℓ : ℓ < d) (r t : Fin k) {e : Amb d k} (he : ∀ t, gapL hℓ t e = 0)
    (c : ℝ) : gapL hℓ t (wallPt ℓ r e c) = if t = r then 0 else 1 := by
  rw [wallPt, map_add, map_sum, map_smul, he, smul_zero, add_zero]
  simp only [gapL_dualV]
  have : ∀ t' : Fin k, ((t : ℕ) = t') = (t = t') := fun t' => propext Fin.ext_iff.symm
  simp only [this, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases h : t = r <;> simp [h]

theorem wallPt_mem (r : Fin k) {e : Amb d k} (he : e ∈ sliceS d k ℓ) (c : ℝ) :
    wallPt ℓ r e c ∈ sliceS d k ℓ :=
  Submodule.add_mem _ (Submodule.sum_mem _ fun t _ => dualV_mem t)
    (Submodule.smul_mem _ _ he)

theorem onWall_wallPt (hℓ : ℓ < d) (r : Fin k) {e : Amb d k} (he : e ∈ sliceS d k ℓ)
    (he' : ∀ t, gapL hℓ t e = 0) (c : ℝ) : OnWall hℓ r (wallPt ℓ r e c) :=
  ⟨wallPt_mem r he c, by rw [gapL_wallPt hℓ r r he']; simp,
    fun t ht => by rw [gapL_wallPt hℓ r t he']; simp [ht]⟩

omit [NeZero k] in
theorem sum_dualV_apply (r s : Fin k) (j : Fin (d + 1)) :
    (∑ t ∈ Finset.univ.erase r, dualV (d := d) ℓ t) s j =
      ∑ t ∈ Finset.univ.erase r, dualV (d := d) ℓ t s j := by
  simp only [Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]

omit [NeZero k] in
theorem wallPt_apply (r s : Fin k) (e : Amb d k) (c : ℝ) (j : Fin (d + 1)) :
    wallPt ℓ r e c s j = ∑ t ∈ Finset.univ.erase r, dualV (d := d) ℓ t s j + c * e s j := by
  simp only [wallPt, Pi.add_apply, PiLp.add_apply, sum_dualV_apply, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul]

/-- The coordinates `j ≠ 0` of `∑_{t ≠ r} u_t`. -/
theorem sum_dualV_apply_ne (r s : Fin k) {j : Fin (d + 1)} (hj : (j : ℕ) ≠ 0) :
    ∑ t ∈ Finset.univ.erase r, dualV (d := d) ℓ t s j =
      if (r : ℕ) ≠ 0 ∧ ℓ ≠ 0 ∧ (s : ℕ) = 0 ∧ (j : ℕ) = ℓ then 1 else 0 := by
  by_cases hr : (r : ℕ) = 0
  · have hr' : r = 0 := Fin.ext (by simpa using hr)
    rw [Finset.sum_eq_zero fun t ht => ?_]
    · simp [hr]
    · rw [dualV_apply]
      have : t ≠ 0 := hr' ▸ (Finset.mem_erase.1 ht).1
      have : (t : ℕ) ≠ 0 := fin_ne_zero_iff.1 this
      split_ifs <;> close_case
  · rw [Finset.sum_eq_single (0 : Fin k)]
    · rw [dualV_apply]
      simp only [fin_val_zero]
      split_ifs <;> close_case
    · intro t _ ht
      rw [dualV_apply]
      have : (t : ℕ) ≠ 0 := fin_ne_zero_iff.1 ht
      split_ifs <;> close_case
    · intro h
      exact absurd (Finset.mem_erase.2 ⟨fun h' => hr (by rw [← h']; rfl), Finset.mem_univ _⟩) h

/-! ### Free cells -/

/-- The members of the cone partition of `X^{>1}_{d,k}`: the cones with some `i_s = d + 2`. -/
def nonFreeCones (d k : ℕ) : Set (Set (Amb d k)) :=
  {c | ∃ σ I S, IsSymbol d I ∧ (∃ t, I t = d + 2) ∧ c = cone σ I S}

/-- The cells of level `n` of the relative complex `(X_{d,k}, X^{>1}_{d,k})`. -/
abbrev FCell (d k n : ℕ) := FreeCell (coneFamily d k) (nonFreeCones d k) n

omit [NeZero k] in
theorem cone_notMem_nonFreeCones {σ : Equiv.Perm (Fin k)} {I : Fin k → ℕ} {S : Fin k → ZMod 2}
    (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) : cone σ I S ∉ nonFreeCones d k := by
  rintro ⟨σ', I', S', hI', ⟨t, ht⟩, h⟩
  obtain ⟨x, hx⟩ := cone_nonempty (d := d) σ I S
  have h1 := (mem_joinNonFree_iff_of_mem_cone hI' (h ▸ hx)).2 ⟨t, ht⟩
  obtain ⟨t', ht'⟩ := (mem_joinNonFree_iff_of_mem_cone hI hx).1 h1
  have := hfree t'
  omega

/-- The free cell of a symbol `(σ | I | S)` with all `i_t ≤ d + 1`, of level `n`. -/
def freeCellOf {n : ℕ} (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) (hn : (d + 2) * k - ∑ t, I t = n + 1) :
    FCell d k n :=
  ⟨⟨cone σ I S, cone_mem_coneFamily σ S hI, fun h => by
      obtain ⟨x, hx⟩ := cone_nonempty (d := d) σ I S
      exact ne_zero_of_mem_cone hI (t := 0) (by have := hfree 0; omega) hx
        (by rw [h] at hx; exact hx),
    by rw [← coneFamily_coneDim (cone_mem_coneFamily σ S hI), coneDim_cone σ S hI, hn]⟩,
    cone_notMem_nonFreeCones hI hfree⟩

theorem freeCellOf_val {n : ℕ} (σ : Equiv.Perm (Fin k)) (I : Fin k → ℕ) (S : Fin k → ZMod 2)
    (hI : IsSymbol d I) (hfree : ∀ t, I t ≤ d + 1) (hn : (d + 2) * k - ∑ t, I t = n + 1) :
    (freeCellOf σ I S hI hfree hn).1.1 = cone σ I S := rfl

omit [NeZero k] in
/-- A sum of natural numbers that are `1` off a finite set. -/
theorem sum_eq_of_eq_one {f : Fin k → ℕ} (s : Finset (Fin k)) (h : ∀ t ∉ s, f t = 1) :
    ∑ t, f t = ∑ t ∈ s, f t + (k - s.card) := by
  rw [← Finset.sum_add_sum_compl s, Finset.sum_congr rfl fun t ht => h t (Finset.mem_compl.1 ht)]
  simp [Finset.card_compl]

theorem sum_ex312ThetaIdx : ∑ t : Fin k, ex312ThetaIdx ℓ t = k + ℓ := by
  rw [sum_eq_of_eq_one {0} fun t ht => by
    simp only [Finset.mem_singleton] at ht
    simp [ex312ThetaIdx, fin_ne_zero_iff.1 ht]]
  have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  simp [ex312ThetaIdx]
  omega

theorem sum_ex312Idx₁ : ∑ t : Fin k, ex312Idx₁ ℓ t = k + ℓ + 1 := by
  rw [sum_eq_of_eq_one {0} fun t ht => by
    simp only [Finset.mem_singleton] at ht
    simp [ex312Idx₁, fin_ne_zero_iff.1 ht]]
  have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  simp [ex312Idx₁]
  omega

theorem sum_ex312Idx {r : Fin k} (hr : r ≠ 0) : ∑ t : Fin k, ex312Idx ℓ r t = k + ℓ + 1 := by
  rw [sum_eq_of_eq_one {0, r} fun t ht => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [ex312Idx, fin_ne_zero_iff.1 ht.1, ht.2]]
  have hk : 2 ≤ k := by
    have := r.2
    have := fin_ne_zero_iff.1 hr
    omega
  rw [Finset.sum_pair (Ne.symm hr), Finset.card_pair (Ne.symm hr)]
  simp [ex312Idx, fin_ne_zero_iff.1 hr]
  omega

omit [NeZero k] in
theorem isSymbol_ex312Idx₁ (hℓ : ℓ < d) : IsSymbol d (ex312Idx₁ (k := k) ℓ) :=
  fun t => by unfold ex312Idx₁; split_ifs <;> exact Set.mem_Icc.2 ⟨by omega, by omega⟩

omit [NeZero k] in
theorem isSymbol_ex312Idx (hℓ : ℓ < d) (r : Fin k) : IsSymbol d (ex312Idx ℓ r) :=
  fun t => by unfold ex312Idx; split_ifs <;> exact Set.mem_Icc.2 ⟨by omega, by omega⟩

omit [NeZero k] in
theorem free_ex312ThetaIdx (hℓ : ℓ < d) (t : Fin k) : ex312ThetaIdx ℓ t ≤ d + 1 := by
  unfold ex312ThetaIdx; split_ifs <;> omega

omit [NeZero k] in
theorem free_ex312Idx₁ (hℓ : ℓ < d) (t : Fin k) : ex312Idx₁ ℓ t ≤ d + 1 := by
  unfold ex312Idx₁; split_ifs <;> omega

omit [NeZero k] in
theorem free_ex312Idx (hℓ : ℓ < d) (r t : Fin k) : ex312Idx ℓ r t ≤ d + 1 := by
  unfold ex312Idx; split_ifs <;> omega

variable {n : ℕ}

/-- **The cell `θ`** of Example 3.12, of level `n + 1 = N₁ − ℓ`. -/
def θF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) : FCell d k (n + 1) :=
  freeCellOf 1 (ex312ThetaIdx ℓ) 0 (isSymbol_ex312ThetaIdx (by omega)) (free_ex312ThetaIdx hℓ)
    (by rw [sum_ex312ThetaIdx]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- The cell `γ_1`. -/
def γ₁F (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) : FCell d k n :=
  freeCellOf 1 (ex312Idx₁ ℓ) 0 (isSymbol_ex312Idx₁ hℓ) (free_ex312Idx₁ hℓ)
    (by rw [sum_ex312Idx₁]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- The cell `γ_2`. -/
def γ₂F (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) : FCell d k n :=
  freeCellOf 1 (ex312Idx₁ ℓ) (Pi.single 0 1) (isSymbol_ex312Idx₁ hℓ) (free_ex312Idx₁ hℓ)
    (by rw [sum_ex312Idx₁]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- The cell `γ_{2r+1}` (wall `r ≠ 0`). -/
def γOddF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) (hr : r ≠ 0) : FCell d k n :=
  freeCellOf 1 (ex312Idx ℓ r) 0 (isSymbol_ex312Idx hℓ r) (free_ex312Idx hℓ r)
    (by rw [sum_ex312Idx hr]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- The cell `γ_{2r+2}` (wall `r ≠ 0`). -/
def γEvenF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) (hr : r ≠ 0) : FCell d k n :=
  freeCellOf (Equiv.swap (prevCol r) r) (ex312Idx ℓ r) 0 (isSymbol_ex312Idx hℓ r)
    (free_ex312Idx hℓ r)
    (by rw [sum_ex312Idx hr]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- The cell `D^{+,−,+,…,+}_{ℓ+1,2,1,…,1}(id)` (wall `r ≠ 0`; `γ_4`, `γ_{31}`). -/
def γSignF (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) (hr : r ≠ 0) : FCell d k n :=
  freeCellOf 1 (ex312Idx ℓ r) (Pi.single r 1) (isSymbol_ex312Idx hℓ r) (free_ex312Idx hℓ r)
    (by rw [sum_ex312Idx hr]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- The cell `γ_{33}` (wall `r ≠ 0`). -/
def γ33F (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) (hr : r ≠ 0) : FCell d k n :=
  freeCellOf (Equiv.swap (prevCol r) r) (ex312Idx ℓ r) (Pi.single (prevCol r) 1)
    (isSymbol_ex312Idx hℓ r) (free_ex312Idx hℓ r)
    (by rw [sum_ex312Idx hr]; rw [show (d + 2) * k = (d + 1) * k + k by ring]; omega)

/-- **The facets of `θ` on the wall `r`** (Example 3.12): `γ_1, γ_2` on the wall `0`; on the
wall `1` for `ℓ = 1` the four cells `γ_3, γ_{31}, γ_{32}, γ_{33}`; on the wall `1` for `ℓ ≥ 2`
the cells `γ_3, γ_4`; otherwise `γ_{2r+1}, γ_{2r+2}`. -/
def wallCells (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (r : Fin k) : Set (FCell d k n) :=
  if hr : r = 0 then {γ₁F hℓ hn, γ₂F hℓ hn}
  else if (r : ℕ) = 1 ∧ ℓ = 1 then
    {γOddF hℓ hn r hr, γSignF hℓ hn r hr, γEvenF hℓ hn r hr, γ33F hℓ hn r hr}
  else if (r : ℕ) = 1 ∧ 2 ≤ ℓ then {γOddF hℓ hn r hr, γSignF hℓ hn r hr}
  else {γOddF hℓ hn r hr, γEvenF hℓ hn r hr}

/-! ### The closure and the span of `θ` -/

/-- The cone of `θ`. -/
abbrev θC (d k ℓ : ℕ) : Set (Amb d k) := cone 1 (ex312ThetaIdx ℓ) 0

theorem θF_val (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) : (θF hℓ hn).1.1 = θC d k ℓ := rfl

omit [NeZero k] in
theorem sum_ite_val_eq (r : Fin k) : ∑ i : Fin k, (if (r : ℕ) = i then (1 : ℝ) else 0) = 1 := by
  simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem closure_θC (hℓ : ℓ < d) {x : Amb d k} (hx : x ∈ closure (θC d k ℓ)) :
    x ∈ sliceS d k ℓ ∧ ∀ r, 0 ≤ gapL hℓ r x := by
  have hsub : closure (θC d k ℓ) ⊆ (sliceS d k ℓ : Set (Amb d k)) ∩
      ⋂ r, {y | 0 ≤ gapL hℓ r y} := by
    refine closure_minimal (fun y hy => ?_) ?_
    · obtain ⟨h1, h2⟩ := (mem_thetaCone_iff hℓ).1 hy
      exact ⟨h1, mem_iInter.2 fun r => (h2 r).le⟩
    · exact (Submodule.isClosed_of_finiteDimensional _).inter (isClosed_iInter fun r =>
        isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _))
  obtain ⟨h1, h2⟩ := hsub hx
  exact ⟨h1, fun r => mem_iInter.1 h2 r⟩

theorem mem_closure_of_onWall (hℓ : ℓ < d) {r : Fin k} {x : Amb d k} (hx : OnWall hℓ r x) :
    x ∈ closure (θC d k ℓ) := by
  have hT : Filter.Tendsto (fun t : ℝ => x + t • dualV ℓ r) (𝓝[>] 0) (𝓝 x) := by
    have : Filter.Tendsto (fun t : ℝ => x + t • dualV (d := d) ℓ r) (𝓝 0)
        (𝓝 (x + (0 : ℝ) • dualV ℓ r)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hT (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
  rw [mem_thetaCone_iff hℓ]
  refine ⟨Submodule.add_mem _ hx.1 (Submodule.smul_mem _ _ (dualV_mem r)), fun s => ?_⟩
  rw [map_add, map_smul, gapL_dualV, smul_eq_mul]
  by_cases hs : s = r
  · subst hs; simp [hx.2.1, ht]
  · have h1 := hx.2.2 s hs
    have h2 : (s : ℕ) ≠ r := fun h => hs (Fin.ext h)
    simp only [h2, ↓reduceIte, mul_zero, add_zero]
    exact h1

/-- The span of `θ` is the slice `S`. -/
theorem span_θC (hℓ : ℓ < d) : span ℝ (θC d k ℓ) = sliceS d k ℓ := by
  have hu : ∀ r, gapL hℓ r (∑ i, dualV (d := d) (k := k) ℓ i) = 1 := fun r => by
    rw [map_sum]
    simp only [gapL_dualV, sum_ite_val_eq]
  have huS : ∑ i, dualV (d := d) (k := k) ℓ i ∈ sliceS d k ℓ :=
    Submodule.sum_mem _ fun i _ => dualV_mem i
  apply le_antisymm
  · exact span_le.2 fun x hx => ((mem_thetaCone_iff hℓ).1 hx).1
  · intro x hx
    set u := ∑ i, dualV (d := d) (k := k) ℓ i
    set t : ℝ := 1 + ∑ r, |gapL hℓ r x|
    have hmem : x + t • u ∈ θC d k ℓ := by
      refine (mem_thetaCone_iff hℓ).2 ⟨Submodule.add_mem _ hx (Submodule.smul_mem _ _ huS),
        fun r => ?_⟩
      rw [map_add, map_smul, hu, smul_eq_mul, mul_one]
      have h1 : |gapL hℓ r x| ≤ ∑ r, |gapL hℓ r x| :=
        Finset.single_le_sum (f := fun r => |gapL hℓ r x|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ r)
      have h2 := neg_abs_le (gapL hℓ r x)
      linarith
    have hu' : u ∈ θC d k ℓ := (mem_thetaCone_iff hℓ).2 ⟨huS, fun r => by rw [hu]; norm_num⟩
    have : x = (x + t • u) - t • u := by abel
    rw [this]
    exact Submodule.sub_mem _ (subset_span hmem) (Submodule.smul_mem _ _ (subset_span hu'))

/-! ### Points of the walls -/

theorem wallPt_apply_ne (r s : Fin k) (e : Amb d k) (c : ℝ) {j : Fin (d + 1)}
    (hj : (j : ℕ) ≠ 0) : wallPt ℓ r e c s j =
      (if (r : ℕ) ≠ 0 ∧ ℓ ≠ 0 ∧ (s : ℕ) = 0 ∧ (j : ℕ) = ℓ then 1 else 0) + c * e s j := by
  rw [wallPt_apply, sum_dualV_apply_ne r s hj]

theorem gapL_unitV_wall0 (hℓ : ℓ < d) (t : Fin k) :
    gapL hℓ t (unitV (0 : Fin k) (jℓ₁ hℓ)) = 0 :=
  gapL_unitV hℓ t 0 (by simp [jℓ₁]) (by simp [jℓ₁])

theorem gapL_unitV_wall (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (t : Fin k) :
    gapL hℓ t (unitV r (j₁ hℓ)) = 0 :=
  gapL_unitV hℓ t r (by simp [j₁]) (fun h => absurd h (fin_ne_zero_iff.1 hr))

theorem unitV_wall0_mem (hℓ : ℓ < d) : unitV (0 : Fin k) (jℓ₁ hℓ) ∈ sliceS d k ℓ :=
  unitV_mem (Or.inr (by simp [jℓ₁]))

theorem unitV_wall_mem (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) : unitV r (j₁ hℓ) ∈ sliceS d k ℓ :=
  unitV_mem (Or.inl (fin_ne_zero_iff.1 hr))

theorem wallPt0_apply (hℓ : ℓ < d) (c : ℝ) :
    wallPt ℓ (0 : Fin k) (unitV 0 (jℓ₁ hℓ)) c 0 (jℓ₁ hℓ) = c := by
  rw [wallPt_apply_ne _ _ _ _ (by simp [jℓ₁]), unitV_apply]
  simp [jℓ₁]

theorem wallPt_apply_r (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (c : ℝ) :
    wallPt ℓ r (unitV r (j₁ hℓ)) c r (j₁ hℓ) = c := by
  rw [wallPt_apply_ne _ _ _ _ (by simp [j₁]), unitV_apply]
  have := fin_ne_zero_iff.1 hr
  simp [this]

theorem wallPt_apply_prev (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (c : ℝ) :
    wallPt ℓ r (unitV r (j₁ hℓ)) c (prevCol r) (j₁ hℓ) =
      if (r : ℕ) = 1 ∧ ℓ = 1 then 1 else 0 := by
  rw [wallPt_apply_ne _ _ _ _ (by simp [j₁]), unitV_apply]
  have := fin_ne_zero_iff.1 hr
  have hp : (prevCol r : ℕ) = r - 1 := rfl
  simp only [hp, j₁]
  split_ifs <;> close_case

theorem wallPt_apply_zero (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (c : ℝ) :
    wallPt ℓ r (unitV r (j₁ hℓ)) c 0 (j₁ hℓ) = if ℓ = 1 then 1 else 0 := by
  rw [wallPt_apply_ne _ _ _ _ (by simp [j₁]), unitV_apply]
  have := fin_ne_zero_iff.1 hr
  simp only [fin_val_zero, j₁]
  split_ifs <;> close_case

/-! ### The listed cells are facets of `θ` -/

omit [NeZero k] in
theorem subset_closure_of_mem (hℓ : ℓ < d) (c : FCell d k n) {x : Amb d k} (hx : x ∈ c.1.1)
    (hx' : x ∈ closure (θC d k ℓ)) : c.1.1 ⊆ closure (θC d k ℓ) :=
  isConePartition_coneFamily.closure_subset _
    (cone_mem_coneFamily 1 0 (isSymbol_ex312ThetaIdx (by omega))) _ c.1.2.1 ⟨x, hx, hx'⟩

theorem onWall0 (hℓ : ℓ < d) (c : ℝ) :
    OnWall hℓ (0 : Fin k) (wallPt ℓ 0 (unitV 0 (jℓ₁ hℓ)) c) :=
  onWall_wallPt hℓ 0 (unitV_wall0_mem hℓ) (gapL_unitV_wall0 hℓ) c

theorem onWallr (hℓ : ℓ < d) {r : Fin k} (hr : r ≠ 0) (c : ℝ) :
    OnWall hℓ r (wallPt ℓ r (unitV r (j₁ hℓ)) c) :=
  onWall_wallPt hℓ r (unitV_wall_mem hℓ hr) (gapL_unitV_wall hℓ hr) c

theorem γ₁F_subset (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    (γ₁F hℓ hn).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γ₁C hℓ (onWall0 hℓ 1) (by rw [wallPt0_apply]; norm_num))
    (mem_closure_of_onWall hℓ (onWall0 hℓ 1))

theorem γ₂F_subset (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    (γ₂F hℓ hn).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γ₂C hℓ (onWall0 hℓ (-1)) (by rw [wallPt0_apply]; norm_num))
    (mem_closure_of_onWall hℓ (onWall0 hℓ (-1)))

theorem γOddF_subset (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0) :
    (γOddF hℓ hn r hr).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γOddC hℓ hr (onWallr hℓ hr 2)
    (by rw [wallPt_apply_r hℓ hr, wallPt_apply_prev hℓ hr]; split_ifs <;> norm_num))
    (mem_closure_of_onWall hℓ (onWallr hℓ hr 2))

theorem γEvenF_subset (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (hgen : ℓ = 0 ∨ 2 ≤ (r : ℕ)) : (γEvenF hℓ hn r hr).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γEvenC hℓ hr hgen (onWallr hℓ hr (-1))
    (by rw [wallPt_apply_r hℓ hr, wallPt_apply_prev hℓ hr]; split_ifs <;> norm_num))
    (mem_closure_of_onWall hℓ (onWallr hℓ hr (-1)))

theorem γSignF_subset (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (hℓ1 : 1 ≤ ℓ) (hr1 : (r : ℕ) = 1) : (γSignF hℓ hn r hr).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γSignC hℓ hℓ1 hr1 (onWallr hℓ hr (-2))
    (by rw [wallPt_apply_r hℓ hr, wallPt_apply_zero hℓ hr]; split_ifs <;> norm_num))
    (mem_closure_of_onWall hℓ (onWallr hℓ hr (-2)))

theorem γEvenF_subset_one (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (hℓ1 : ℓ = 1) (hr1 : (r : ℕ) = 1) : (γEvenF hℓ hn r hr).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γEvenC_one hℓ hℓ1 hr1 (onWallr hℓ hr (1 / 2))
    (by rw [wallPt_apply_r hℓ hr]; norm_num)
    (by rw [wallPt_apply_r hℓ hr, wallPt_apply_zero hℓ hr]; simp [hℓ1]; norm_num))
    (mem_closure_of_onWall hℓ (onWallr hℓ hr (1 / 2)))

theorem γ33F_subset (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (hℓ1 : ℓ = 1) (hr1 : (r : ℕ) = 1) : (γ33F hℓ hn r hr).1.1 ⊆ closure (θC d k ℓ) :=
  subset_closure_of_mem hℓ _ (mem_γ33C hℓ hℓ1 hr1 (onWallr hℓ hr (-1 / 2))
    (by rw [wallPt_apply_r hℓ hr, wallPt_apply_zero hℓ hr]; simp [hℓ1]; norm_num)
    (by rw [wallPt_apply_r hℓ hr]; norm_num))
    (mem_closure_of_onWall hℓ (onWallr hℓ hr (-1 / 2)))

theorem wallCells_zero (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) :
    wallCells hℓ hn 0 = {γ₁F hℓ hn, γ₂F hℓ hn} := by
  rw [wallCells, dite_eq_left_of_eq_true (eq_true rfl)]

theorem wallCells_one_one (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (h1 : (r : ℕ) = 1 ∧ ℓ = 1) : wallCells hℓ hn r =
      {γOddF hℓ hn r hr, γSignF hℓ hn r hr, γEvenF hℓ hn r hr, γ33F hℓ hn r hr} := by
  rw [wallCells, dite_eq_right_of_eq_false (eq_false hr)]
  split_ifs
  · rfl

theorem wallCells_one_two (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (h1 : ¬((r : ℕ) = 1 ∧ ℓ = 1)) (h2 : (r : ℕ) = 1 ∧ 2 ≤ ℓ) :
    wallCells hℓ hn r = {γOddF hℓ hn r hr, γSignF hℓ hn r hr} := by
  rw [wallCells, dite_eq_right_of_eq_false (eq_false hr)]
  split_ifs
  rfl

theorem wallCells_gen (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) {r : Fin k} (hr : r ≠ 0)
    (h1 : ¬((r : ℕ) = 1 ∧ ℓ = 1)) (h2 : ¬((r : ℕ) = 1 ∧ 2 ≤ ℓ)) :
    wallCells hℓ hn r = {γOddF hℓ hn r hr, γEvenF hℓ hn r hr} := by
  rw [wallCells, dite_eq_right_of_eq_false (eq_false hr)]
  split_ifs
  rfl

/-! ### Every facet of `θ` is a listed cell -/

/-- The further functionals of the wall `r`: `x_{0,ℓ+1}` for `r = 0`; `x_{r,1} − x_{r−1,1}`,
`x_{r,1}`, `x_{r,1} + x_{r−1,1}` for `r ≠ 0`. -/
def extraL (hℓ : ℓ < d) (r : Fin k) (a : Fin 3) : Amb d k →ₗ[ℝ] ℝ :=
  if r = 0 then coordL 0 (jℓ₁ hℓ)
  else ![coordL r (j₁ hℓ) - coordL (prevCol r) (j₁ hℓ), coordL r (j₁ hℓ),
    coordL r (j₁ hℓ) + coordL (prevCol r) (j₁ hℓ)] a

/-- The subspaces avoided by a generic point of a facet: the intersections of two walls, and of a
wall with the kernel of a further functional. -/
def badSub (hℓ : ℓ < d) : (Fin k × Fin k) ⊕ (Fin k × Fin 3) → Submodule ℝ (Amb d k)
  | .inl (i, j) => if i = j then ⊥ else
      sliceS d k ℓ ⊓ LinearMap.ker (gapL hℓ i) ⊓ LinearMap.ker (gapL hℓ j)
  | .inr (r, a) => sliceS d k ℓ ⊓ LinearMap.ker (gapL hℓ r) ⊓ LinearMap.ker (extraL hℓ r a)

theorem extraL_dualV (hℓ : ℓ < d) (r : Fin k) (a : Fin 3) :
    extraL hℓ r a (dualV (d := d) ℓ r) = 0 := by
  by_cases hr : r = 0
  · subst hr
    simp only [extraL, ↓reduceIte, coordL_apply, dualV_apply, fin_val_zero, jℓ₁]
    split_ifs <;> close_case
  · have hr' := fin_ne_zero_iff.1 hr
    have hp : (prevCol r : ℕ) = r - 1 := rfl
    simp only [extraL, hr, ↓reduceIte]
    fin_cases a <;> simp [dualV_apply, j₁, hr', hp]

theorem extraL_unitV (hℓ : ℓ < d) (r : Fin k) (a : Fin 3) :
    extraL hℓ r a (if r = 0 then unitV 0 (jℓ₁ hℓ) else unitV r (j₁ hℓ)) = 1 := by
  by_cases hr : r = 0
  · subst hr
    simp [extraL, unitV_apply]
  · have hr' := fin_ne_zero_iff.1 hr
    have hp : (prevCol r : ℕ) = r - 1 := rfl
    have hpr : (prevCol r : ℕ) ≠ r := by omega
    simp only [extraL, hr, ↓reduceIte]
    fin_cases a <;> simp [unitV_apply, hpr]

theorem not_span_le_badSub (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (c' : FCell d k n)
    (i : (Fin k × Fin k) ⊕ (Fin k × Fin 3)) : ¬span ℝ c'.1.1 ≤ badSub hℓ i := by
  have hW : finrank ℝ (span ℝ c'.1.1) + 1 = finrank ℝ (sliceS d k ℓ) := by
    rw [← span_θC hℓ, ← θF_val hℓ hn, (θF hℓ hn).1.2.2.2, c'.1.2.2.2]
  rcases i with ⟨i, j⟩ | ⟨r, a⟩
  · by_cases hij : i = j
    · simp only [badSub, hij, ↓reduceIte, le_bot_iff]
      intro h
      have := c'.1.2.2.2
      rw [h, finrank_bot] at this
      omega
    · simp only [badSub, hij, ↓reduceIte]
      have hji : (j : ℕ) ≠ i := fun h => hij (Fin.ext h.symm)
      exact not_le_inf_ker_inf_ker _ _ hW (dualV_mem i) (dualV_mem j)
        (by rw [gapL_dualV]; simp) (by rw [gapL_dualV]; simp [hji]) (by rw [gapL_dualV]; simp)
  · have hv : (if r = 0 then unitV 0 (jℓ₁ hℓ) else unitV r (j₁ hℓ)) ∈ sliceS d k ℓ := by
      split_ifs with hr
      · exact unitV_wall0_mem hℓ
      · exact unitV_wall_mem hℓ hr
    exact not_le_inf_ker_inf_ker _ _ hW (dualV_mem r) hv (by rw [gapL_dualV]; simp)
      (extraL_dualV hℓ r a) (extraL_unitV hℓ r a)

omit [NeZero k] in
theorem eq_of_mem_mem {c c' : FCell d k n} {x : Amb d k} (hx : x ∈ c.1.1) (hx' : x ∈ c'.1.1) :
    c = c' :=
  Subtype.ext (Subtype.ext (isConePartition_coneFamily.eq_of_mem c.1.2.1 c'.1.2.1 hx hx'))

/-- **The facets of `θ`** (Example 3.12): a cell of level `n` lies in the closure of `θ` exactly
when it is one of the cells listed for one of the walls. -/
theorem isFacet_θF_iff (hℓ : ℓ < d) (hn : n + 2 + ℓ = (d + 1) * k) (c' : FCell d k n) :
    IsFacet (θF hℓ hn).1 c'.1 ↔ ∃ r, c' ∈ wallCells hℓ hn r := by
  constructor
  · intro hf
    obtain ⟨x, hx, hxB⟩ := exists_mem_forall_notMem isConePartition_coneFamily c'.1.2.1
      (badSub hℓ) (not_span_le_badSub hℓ hn c')
    obtain ⟨hxS, hxg⟩ := closure_θC hℓ (hf hx)
    have hxθ : x ∉ θC d k ℓ := fun h => by
      have := isConePartition_coneFamily.eq_of_mem (θF hℓ hn).1.2.1 c'.1.2.1 h hx
      exact ne_of_isFacet this
    obtain ⟨r, hr⟩ : ∃ r, gapL hℓ r x = 0 := by
      by_contra h
      push Not at h
      exact hxθ ((mem_thetaCone_iff hℓ).2 ⟨hxS, fun r => (hxg r).lt_of_ne (h r).symm⟩)
    have hw : OnWall hℓ r x := ⟨hxS, hr, fun t ht => (hxg t).lt_of_ne fun h => hxB (.inl (r, t))
      (by simp only [badSub, Ne.symm ht, ↓reduceIte]; exact ⟨⟨hxS, hr⟩, h.symm⟩)⟩
    have hex : ∀ a, extraL hℓ r a x ≠ 0 := fun a h => hxB (.inr (r, a)) ⟨⟨hxS, hr⟩, h⟩
    refine ⟨r, ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      have he := hex 0
      simp only [extraL, ↓reduceIte, coordL_apply] at he
      rw [wallCells_zero]
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases he.lt_or_gt with h | h
      · exact Or.inr (eq_of_mem_mem hx (mem_γ₂C hℓ hw h))
      · exact Or.inl (eq_of_mem_mem hx (mem_γ₁C hℓ hw h))
    · have he0 := hex 0
      have he1 := hex 1
      have he2 := hex 2
      simp only [extraL, hr0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, LinearMap.sub_apply,
        LinearMap.add_apply, coordL_apply] at he0 he1 he2
      have hr0' := fin_ne_zero_iff.1 hr0
      by_cases h1 : (r : ℕ) = 1 ∧ ℓ = 1
      · rw [wallCells_one_one hℓ hn hr0 h1]
        simp only [mem_insert_iff, mem_singleton_iff]
        have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, h1.1])
        rw [hp0] at he0 he2
        have hpos : 0 < x 0 (j₁ hℓ) := by
          have := hw.zero_pos hℓ hr0
          rwa [show jℓ hℓ = j₁ hℓ from Fin.ext (by simp [jℓ, j₁, h1.2])] at this
        rcases he1.lt_or_gt with hneg | hpos'
        · rcases (show x r (j₁ hℓ) + x 0 (j₁ hℓ) ≠ 0 from he2).lt_or_gt with h | h
          · exact Or.inr (Or.inl (eq_of_mem_mem hx (mem_γSignC hℓ (by omega) h1.1 hw
              (by linarith))))
          · exact Or.inr (Or.inr (Or.inr (eq_of_mem_mem hx (mem_γ33C hℓ h1.2 h1.1 hw
              (by linarith) hneg))))
        · rcases (show x r (j₁ hℓ) - x 0 (j₁ hℓ) ≠ 0 from he0).lt_or_gt with h | h
          · exact Or.inr (Or.inr (Or.inl (eq_of_mem_mem hx (mem_γEvenC_one hℓ h1.2 h1.1 hw
              hpos' (by linarith)))))
          · exact Or.inl (eq_of_mem_mem hx (mem_γOddC hℓ hr0 hw
              (by rw [hp0]; linarith)))
      · by_cases h2 : (r : ℕ) = 1 ∧ 2 ≤ ℓ
        · rw [wallCells_one_two hℓ hn hr0 h1 h2]
          simp only [mem_insert_iff, mem_singleton_iff]
          have hp0 : prevCol r = 0 := Fin.ext (by simp [prevCol_val, h2.1])
          have hx01 : x 0 (j₁ hℓ) = 0 := hw.1 _ (by simp [j₁]; omega)
          rcases he1.lt_or_gt with h | h
          · exact Or.inr (eq_of_mem_mem hx (mem_γSignC hℓ (by omega) h2.1 hw
              (by rw [hx01]; linarith)))
          · exact Or.inl (eq_of_mem_mem hx (mem_γOddC hℓ hr0 hw
              (by rw [hp0, hx01]; exact h)))
        · rw [wallCells_gen hℓ hn hr0 h1 h2]
          simp only [mem_insert_iff, mem_singleton_iff]
          have hgen : ℓ = 0 ∨ 2 ≤ (r : ℕ) := by omega
          rcases he0.lt_or_gt with h | h
          · exact Or.inr (eq_of_mem_mem hx (mem_γEvenC hℓ hr0 hgen hw (by linarith)))
          · exact Or.inl (eq_of_mem_mem hx (mem_γOddC hℓ hr0 hw (by linarith)))
  · rintro ⟨r, hc⟩
    show c'.1.1 ⊆ closure (θC d k ℓ)
    by_cases hr0 : r = 0
    · subst hr0
      rw [wallCells_zero] at hc
      simp only [mem_insert_iff, mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · exact γ₁F_subset hℓ hn
      · exact γ₂F_subset hℓ hn
    · have hr0' := fin_ne_zero_iff.1 hr0
      by_cases h1 : (r : ℕ) = 1 ∧ ℓ = 1
      · rw [wallCells_one_one hℓ hn hr0 h1] at hc
        simp only [mem_insert_iff, mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact γOddF_subset hℓ hn hr0
        · exact γSignF_subset hℓ hn hr0 (by omega) h1.1
        · exact γEvenF_subset_one hℓ hn hr0 h1.2 h1.1
        · exact γ33F_subset hℓ hn hr0 h1.2 h1.1
      · by_cases h2 : (r : ℕ) = 1 ∧ 2 ≤ ℓ
        · rw [wallCells_one_two hℓ hn hr0 h1 h2] at hc
          simp only [mem_insert_iff, mem_singleton_iff] at hc
          rcases hc with rfl | rfl
          · exact γOddF_subset hℓ hn hr0
          · exact γSignF_subset hℓ hn hr0 (by omega) h2.1
        · rw [wallCells_gen hℓ hn hr0 h1 h2] at hc
          simp only [mem_insert_iff, mem_singleton_iff] at hc
          rcases hc with rfl | rfl
          · exact γOddF_subset hℓ hn hr0
          · exact γEvenF_subset hℓ hn hr0 (by omega)

end HyperplaneEOT.Strata
