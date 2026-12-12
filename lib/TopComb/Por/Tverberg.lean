module

public import TopComb.Por.Defs
public import TopComb.Prescribable.Inputs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Colourful colourings of strongly ordered sequences are Tverberg partitions

Let `r ≥ 2`, `D = d + 1`, `n = (r - 1) D + 1`, and let `u : Fin n → ℕ → ℝ` be `OrdQ q D` with
`q > (rD)!`: the first `D` coordinates are positive and for `i < j`, `t + 1 < D`,
`q · u i (t+1) / u i t < u j (t+1) / u j t`. If `c : Fin n → Fin r` is colourful (`Colorful`),
then there are positive weights `y` with `∑_{c i = m} y i u i t` independent of the colour `m`
for every coordinate `t ≤ d` (`tverberg_of_ordQ`).

## Proof

Rows are pairs `(m, t) : Fin r × Fin D`, columns are the `n` point columns `inl i` and `d` unit
columns `inr s`. The matrix `tvMat` has entry `u i t` at `((c i, t), inl i)` and `1` at
`((m, s + 1), inr s)`; the right-hand side `bvec` is the indicator of `t = 0`. Both index types
have `rD` elements; after reindexing the columns by an equivalence `e`, Cramer's rule gives a
solution `y` of `A y = det A • b`, so the colour sums of the point coordinates of `y` do not
depend on the colour (`row_sum`).

By Cramer's rule and Leibniz, the `ℓ`-th point coordinate is `∑_σ sign σ ∏_x ent ℓ (σ (e x)) x`,
where `ent ℓ` is the matrix with column `inl ℓ` replaced by `b`. A nonzero term comes from a
bijection `F` from columns to rows that is *admissible*; its value is `∏_{i ≠ ℓ} u i λ(i)` with
`λ(i)` the level of the row of `inl i`. The *sorted* bijection `sortF c ℓ` sends `inl i` to level
`rank_ℓ(i) / (r - 1)` and the remaining (unit-like) columns to the colour missing from their
level; colourfulness makes it a bijection (`sortF_bij`). By an exchange argument (`exchange`,
`prod_lvl_le`) every other admissible term is smaller by a factor `q` (`dom`), so the term of the
sorted bijection dominates the `(rD)!` terms and fixes the sign of the coordinate (`key`; the
general step from a dominant term to the sign is `key_of_dominant`). The sorted bijections for
`ℓ` and `ℓ + 1` differ by a 3-cycle (`sortF_succ`), so all coordinates have the same sign
(`sign_const`).
-/

noncomputable section

open Finset Function Equiv Equiv.Perm

namespace TopComb

namespace OrdQTverberg

/-! ### Arithmetic of ranks and omitted positions -/

/-- Rank of position `i` among the positions `≠ l`. -/
def rk (l i : ℕ) : ℕ := if i < l then i else i - 1

/-- Offset, inside the window `w` of step `k`, of the position left out by `l`. -/
def off (k l w : ℕ) : ℕ := min (l - k * w) k

theorem rk_div_lt {k D i l : ℕ} (hk : 1 ≤ k) (hil : i ≠ l) (hi : i < k * D + 1)
    (hl : l < k * D + 1) : rk l i / k < D := by
  rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm D k]
  unfold rk; split_ifs <;> omega

theorem window_of_rk {k i l : ℕ} (hk : 1 ≤ k) (hil : i ≠ l) :
    k * (rk l i / k) ≤ i ∧ i ≤ k * (rk l i / k) + k ∧
      i ≠ k * (rk l i / k) + off k l (rk l i / k) := by
  have h1 := Nat.div_add_mod (rk l i) k
  have h2 := Nat.mod_lt (rk l i) (by omega : k > 0)
  have h3 : rk l i = if i < l then i else i - 1 := rfl
  unfold off
  generalize rk l i / k = w at *
  generalize rk l i % k = m at *
  split_ifs at h3 <;> omega

theorem rk_mono {i j l : ℕ} (hij : i ≤ j) : rk l i ≤ rk l j := by
  unfold rk; split_ifs <;> omega

theorem rk_succ_of_ne {i l : ℕ} (hi : i ≠ l) (hi' : i ≠ l + 1) : rk (l + 1) i = rk l i := by
  unfold rk; split_ifs <;> omega

theorem off_succ_of_ne {k l w : ℕ} (hk : 1 ≤ k) (hw : w ≠ l / k) : off k (l + 1) w = off k l w := by
  have h1 := Nat.div_add_mod l k
  have h2 := Nat.mod_lt l (by omega : k > 0)
  unfold off
  rcases Nat.lt_or_gt_of_ne hw with h | h
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    generalize l / k = t at *
    generalize l % k = m at *
    omega
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    generalize l / k = t at *
    generalize l % k = m at *
    omega

theorem off_self {k l : ℕ} (hk : 1 ≤ k) :
    k * (l / k) + off k l (l / k) = l ∧ k * (l / k) + off k (l + 1) (l / k) = l + 1 := by
  have h1 := Nat.div_add_mod l k
  have h2 := Nat.mod_lt l (by omega : k > 0)
  unfold off
  generalize l / k = t at *
  generalize l % k = m at *
  omega

/-! ### Index types and the sorted bijection -/

/-- Positions `0, …, (r-1)(d+1)`. -/
abbrev Pt (r d : ℕ) := Fin ((r - 1) * (d + 1) + 1)

/-- Columns: point columns `inl i` and unit columns `inr s`. -/
abbrev Cl (r d : ℕ) := Pt r d ⊕ Fin d

/-- Rows: pairs (colour, coordinate). -/
abbrev Rw (r d : ℕ) := Fin r × Fin (d + 1)

variable {r d : ℕ}

theorem row_ext {ρ ρ' : Rw r d} (h1 : ρ.1 = ρ'.1) (h2 : (ρ.2 : ℕ) = ρ'.2) : ρ = ρ' :=
  Prod.ext h1 (Fin.ext h2)

theorem card_eq (hr : 1 ≤ r) : Fintype.card (Cl r d) = Fintype.card (Rw r d) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

theorem omit_lt (l : ℕ) (w : Fin (d + 1)) :
    (r - 1) * w + off (r - 1) l w < (r - 1) * (d + 1) + 1 := by
  have := Nat.mul_le_mul_left (r - 1) (Nat.succ_le_of_lt w.2)
  unfold off
  rw [Nat.mul_succ] at this
  omega

/-- The position of window `w` that is not used by the sorted assignment for `l`. -/
def omitPt (l : Pt r d) (w : Fin (d + 1)) : Pt r d :=
  ⟨(r - 1) * w + off (r - 1) l w, omit_lt l w⟩

/-- The level of position `i` in the sorted assignment that leaves out `l`. -/
def lvl (l i : Pt r d) : ℕ := min (rk l i / (r - 1)) d

/-- The sorted bijection from columns to rows (for the matrix with column `inl l` replaced). -/
def sortF (c : Pt r d → Fin r) (l : Pt r d) : Cl r d → Rw r d
  | .inl i => if i = l then (c (omitPt l 0), 0) else (c i, ⟨lvl l i, by unfold lvl; omega⟩)
  | .inr s => (c (omitPt l s.succ), s.succ)

variable {c : Pt r d → Fin r} {l : Pt r d}

theorem sortF_self_fst : (sortF c l (.inl l)).1 = c (omitPt l 0) := by simp [sortF]

theorem sortF_self_snd : ((sortF c l (.inl l)).2 : ℕ) = 0 := by simp [sortF]

theorem sortF_inl_fst {i : Pt r d} (hi : i ≠ l) : (sortF c l (.inl i)).1 = c i := by
  simp [sortF, hi]

theorem sortF_inl_snd {i : Pt r d} (hi : i ≠ l) : ((sortF c l (.inl i)).2 : ℕ) = lvl l i := by
  simp [sortF, hi]

theorem sortF_inr_fst {s : Fin d} : (sortF c l (.inr s)).1 = c (omitPt l s.succ) := rfl

theorem sortF_inr_snd {s : Fin d} : ((sortF c l (.inr s)).2 : ℕ) = s + 1 := by simp [sortF]

theorem lvl_eq (hr : 2 ≤ r) {i : Pt r d} (hi : i ≠ l) : lvl l i = rk l i / (r - 1) := by
  have := rk_div_lt (D := d + 1) (by omega : 1 ≤ r - 1) (Fin.val_ne_of_ne hi) i.2 l.2
  unfold lvl
  omega

theorem lvl_mono (hr : 2 ≤ r) {i j : Pt r d} (hi : i ≠ l) (hj : j ≠ l) (hij : i < j) :
    lvl l i ≤ lvl l j := by
  rw [lvl_eq hr hi, lvl_eq hr hj]
  exact Nat.div_le_div_right (rk_mono hij.le)

theorem point_win (hr : 2 ≤ r) {i : Pt r d} (hi : i ≠ l) :
    (r - 1) * lvl l i ≤ i ∧ (i : ℕ) ≤ (r - 1) * lvl l i + (r - 1) ∧
      (i : ℕ) ≠ (r - 1) * lvl l i + off (r - 1) l (lvl l i) := by
  rw [lvl_eq hr hi]
  exact window_of_rk (by omega) (Fin.val_ne_of_ne hi)

/-- Two positions of one window with the same colour are equal. -/
theorem colorful_eq (hc : Colorful r d c) {w : ℕ} (hw : w < d + 1) {p p' : Pt r d} {a b : ℕ}
    (ha : a < r) (hb : b < r) (hp : (p : ℕ) = (r - 1) * w + a)
    (hp' : (p' : ℕ) = (r - 1) * w + b) (h : c p = c p') : p = p' := by
  have key : c ⟨(r - 1) * w + a, window_lt hw ha⟩ = c ⟨(r - 1) * w + b, window_lt hw hb⟩ := by
    rw [show (⟨(r - 1) * w + a, window_lt hw ha⟩ : Pt r d) = p from Fin.ext hp.symm,
      show (⟨(r - 1) * w + b, window_lt hw hb⟩ : Pt r d) = p' from Fin.ext hp'.symm, h]
  have := @(hc ⟨w, hw⟩).1 ⟨a, ha⟩ ⟨b, hb⟩ key
  have hab : a = b := congrArg Fin.val this
  exact Fin.ext (by omega)

theorem point_inj (hr : 2 ≤ r) (hc : Colorful r d c) {i j : Pt r d} (hi : i ≠ l) (hj : j ≠ l)
    (hlv : lvl l i = lvl l j) (hcc : c i = c j) : i = j := by
  have h1 := point_win hr hi
  have h2 := point_win hr hj
  rw [← hlv] at h2
  exact colorful_eq hc (w := lvl l i) (by unfold lvl; omega) (a := i - (r - 1) * lvl l i)
    (b := j - (r - 1) * lvl l i) (by omega) (by omega) (by omega) (by omega) hcc

theorem point_ne_omit (hr : 2 ≤ r) (hc : Colorful r d c) {i : Pt r d} (hi : i ≠ l)
    (w : Fin (d + 1)) (hw : (w : ℕ) = lvl l i) : c i ≠ c (omitPt l w) := by
  intro h
  have h1 := point_win hr hi
  rw [← hw] at h1
  have hoff : off (r - 1) l w ≤ r - 1 := min_le_right _ _
  have := colorful_eq hc w.2 (p := i) (p' := omitPt l w) (a := i - (r - 1) * w)
    (b := off (r - 1) l w) (by omega) (by omega) (by omega) rfl h
  exact h1.2.2 (congrArg Fin.val this)

theorem sortF_inj (hr : 2 ≤ r) (hc : Colorful r d c) : Injective (sortF c l) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 : ((sortF c l x).2 : ℕ) = (sortF c l y).2 := by rw [h]
  rcases x with i | s <;> rcases y with j | s'
  · by_cases hi : i = l <;> by_cases hj : j = l
    · rw [hi, hj]
    · rw [hi] at h1 h2
      rw [sortF_self_fst, sortF_inl_fst hj] at h1
      rw [sortF_self_snd, sortF_inl_snd hj] at h2
      exact absurd h1.symm (point_ne_omit hr hc hj 0 (by simpa using h2))
    · rw [hj] at h1 h2
      rw [sortF_self_fst, sortF_inl_fst hi] at h1
      rw [sortF_self_snd, sortF_inl_snd hi] at h2
      exact absurd h1 (point_ne_omit hr hc hi 0 (by simpa using h2.symm))
    · rw [sortF_inl_fst hi, sortF_inl_fst hj] at h1
      rw [sortF_inl_snd hi, sortF_inl_snd hj] at h2
      rw [point_inj hr hc hi hj h2 h1]
  · by_cases hi : i = l
    · rw [hi, sortF_self_snd, sortF_inr_snd] at h2
      omega
    · rw [sortF_inl_fst hi, sortF_inr_fst] at h1
      rw [sortF_inl_snd hi, sortF_inr_snd] at h2
      exact absurd h1 (point_ne_omit hr hc hi s'.succ (by rw [Fin.val_succ]; exact h2.symm))
  · by_cases hj : j = l
    · rw [hj, sortF_self_snd, sortF_inr_snd] at h2
      omega
    · rw [sortF_inl_fst hj, sortF_inr_fst] at h1
      rw [sortF_inl_snd hj, sortF_inr_snd] at h2
      exact absurd h1.symm (point_ne_omit hr hc hj s.succ (by rw [Fin.val_succ]; exact h2))
  · rw [sortF_inr_snd, sortF_inr_snd] at h2
    rw [Fin.ext (by omega : (s : ℕ) = s')]

theorem sortF_bij (hr : 2 ≤ r) (hc : Colorful r d c) (l : Pt r d) : Bijective (sortF c l) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨sortF_inj hr hc, card_eq (by omega)⟩

/-! ### Consecutive sorted bijections differ by an even permutation -/

/-- The sorted bijections for `l` and `l + 1` differ by an even permutation of the columns
(the identity or a 3-cycle). -/
theorem sortF_succ (hr : 2 ≤ r) (l : Pt r d) (hl : (l : ℕ) + 1 < (r - 1) * (d + 1) + 1) :
    ∃ π : Perm (Cl r d), sign π = 1 ∧ ∀ x, sortF c ⟨l + 1, hl⟩ x = sortF c l (π x) := by
  set l' : Pt r d := ⟨l + 1, hl⟩ with hl'
  have hk : 1 ≤ r - 1 := by omega
  have hne : l' ≠ l := fun h => by simp [Fin.ext_iff, l'] at h
  have hne' : l ≠ l' := hne.symm
  have htd : (l : ℕ) / (r - 1) < d + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm (d + 1)]
    omega
  have hlvl1 : lvl l' l = l / (r - 1) := by
    have : rk (l' : ℕ) l = l := by simp [rk, l']
    unfold lvl
    rw [this]
    omega
  have hlvl2 : lvl l l' = l / (r - 1) := by
    have : rk (l : ℕ) l' = l := by simp [rk, l']
    unfold lvl
    rw [this]
    omega
  have hlvl3 : ∀ i : Pt r d, i ≠ l → i ≠ l' → lvl l' i = lvl l i := by
    intro i hi hi'
    have h1 : (i : ℕ) ≠ l := Fin.val_ne_of_ne hi
    have h2 : (i : ℕ) ≠ l + 1 := Fin.val_ne_of_ne hi'
    unfold lvl
    rw [show ((l' : ℕ)) = l + 1 from rfl, rk_succ_of_ne h1 h2]
  have homit_ne : ∀ w : Fin (d + 1), (w : ℕ) ≠ l / (r - 1) → omitPt l' w = omitPt l w := by
    intro w hw
    exact Fin.ext (by simp only [omitPt, l']; rw [off_succ_of_ne hk hw])
  have homit1 : ∀ w : Fin (d + 1), (w : ℕ) = l / (r - 1) → omitPt l w = l := by
    intro w hw
    exact Fin.ext (by simp only [omitPt]; rw [hw]; exact (off_self hk).1)
  have homit2 : ∀ w : Fin (d + 1), (w : ℕ) = l / (r - 1) → omitPt l' w = l' := by
    intro w hw
    exact Fin.ext (by simp only [omitPt, l']; rw [hw]; exact (off_self hk).2)
  by_cases h0 : (l : ℕ) / (r - 1) = 0
  · refine ⟨1, sign_one, fun x => ?_⟩
    rw [Perm.one_apply]
    rcases x with i | s
    · by_cases hi : i = l
      · rw [hi]
        apply row_ext
        · rw [sortF_inl_fst hne', sortF_self_fst, homit1 0 (by simp [h0])]
        · rw [sortF_inl_snd hne', sortF_self_snd, hlvl1, h0]
      · by_cases hi' : i = l'
        · rw [hi']
          apply row_ext
          · rw [sortF_self_fst, sortF_inl_fst hne, homit2 0 (by simp [h0])]
          · rw [sortF_self_snd, sortF_inl_snd hne, hlvl2, h0]
        · apply row_ext
          · rw [sortF_inl_fst hi', sortF_inl_fst hi]
          · rw [sortF_inl_snd hi', sortF_inl_snd hi, hlvl3 i hi hi']
    · apply row_ext
      · rw [sortF_inr_fst, sortF_inr_fst, homit_ne _ (by simp [h0])]
      · rw [sortF_inr_snd, sortF_inr_snd]
  · have hU : (l : ℕ) / (r - 1) - 1 < d := by omega
    have hUs : ((⟨(l : ℕ) / (r - 1) - 1, hU⟩ : Fin d).succ : ℕ) = l / (r - 1) := by
      simp only [Fin.val_succ]
      omega
    have hAB : (.inl l : Cl r d) ≠ .inl l' := by simp [hne']
    have hAU : (.inl l : Cl r d) ≠ .inr ⟨l / (r - 1) - 1, hU⟩ := by simp
    have hBU : (.inl l' : Cl r d) ≠ .inr ⟨l / (r - 1) - 1, hU⟩ := by simp
    refine ⟨Equiv.swap (.inl l) (.inl l') * Equiv.swap (.inl l) (.inr ⟨l / (r - 1) - 1, hU⟩), ?_,
      fun x => ?_⟩
    · rw [Perm.sign_mul, sign_swap hAB, sign_swap hAU]
      rfl
    rw [Perm.mul_apply]
    rcases x with i | s
    · by_cases hi : i = l
      · rw [hi, swap_apply_left, swap_apply_of_ne_of_ne hAU.symm hBU.symm]
        apply row_ext
        · rw [sortF_inl_fst hne', sortF_inr_fst, homit1 _ hUs]
        · rw [sortF_inl_snd hne', sortF_inr_snd, hlvl1]
          simp only
          omega
      · by_cases hi' : i = l'
        · rw [hi', swap_apply_of_ne_of_ne hAB.symm hBU, swap_apply_right]
          apply row_ext
          · rw [sortF_self_fst, sortF_self_fst, homit_ne 0 (by simp; omega)]
          · rw [sortF_self_snd, sortF_self_snd]
        · have h1 : (.inl i : Cl r d) ≠ .inl l := by simp [hi]
          have h2 : (.inl i : Cl r d) ≠ .inl l' := by simp [hi']
          have h3 : (.inl i : Cl r d) ≠ .inr ⟨l / (r - 1) - 1, hU⟩ := by simp
          rw [swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h1 h2]
          apply row_ext
          · rw [sortF_inl_fst hi', sortF_inl_fst hi]
          · rw [sortF_inl_snd hi', sortF_inl_snd hi, hlvl3 i hi hi']
    · by_cases hs : s = ⟨l / (r - 1) - 1, hU⟩
      · rw [hs, swap_apply_right, swap_apply_left]
        apply row_ext
        · rw [sortF_inr_fst, sortF_inl_fst hne, homit2 _ hUs]
        · rw [sortF_inr_snd, sortF_inl_snd hne, hlvl2]
          simp only
          omega
      · have h1 : (.inr s : Cl r d) ≠ .inl l := by simp
        have h2 : (.inr s : Cl r d) ≠ .inl l' := by simp
        have h3 : (.inr s : Cl r d) ≠ .inr ⟨l / (r - 1) - 1, hU⟩ := by simp [hs]
        have hs' : ((s.succ : Fin (d + 1)) : ℕ) ≠ l / (r - 1) := by
          rw [Fin.val_succ]
          intro h
          exact hs (Fin.ext (by simp only; omega))
        rw [swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h1 h2]
        apply row_ext
        · rw [sortF_inr_fst, sortF_inr_fst, homit_ne _ hs']
        · rw [sortF_inr_snd, sortF_inr_snd]

/-- The permutation of rows given by a bijection `F` from columns to rows, after reindexing the
columns by `e`. -/
def sigS (e : Cl r d ≃ Rw r d) {F : Cl r d → Rw r d} (hF : Bijective F) : Perm (Rw r d) :=
  e.symm.trans (Equiv.ofBijective F hF)

theorem sigS_apply (e : Cl r d ≃ Rw r d) {F : Cl r d → Rw r d} (hF : Bijective F) (x : Cl r d) :
    sigS e hF (e x) = F x := by
  simp [sigS]

theorem sign_sigS_comp (e : Cl r d ≃ Rw r d) {F G : Cl r d → Rw r d} (hF : Bijective F)
    (hG : Bijective G) (π : Perm (Cl r d)) (hπ : sign π = 1) (h : ∀ x, G x = F (π x)) :
    sign (sigS e hG) = sign (sigS e hF) := by
  have : sigS e hG = ((e.symm.trans π).trans e).trans (sigS e hF) := by
    refine Equiv.ext fun κ => ?_
    simp [sigS, h]
  rw [this, sign_trans, sign_symm_trans_trans, hπ, mul_one]

theorem sign_const (hr : 2 ≤ r) (hc : Colorful r d c) (e : Cl r d ≃ Rw r d) (l : Pt r d) :
    sign (sigS e (sortF_bij hr hc l)) = sign (sigS e (sortF_bij hr hc 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, (l : ℕ) = m := ⟨_, rfl⟩
  induction m generalizing l with
  | zero =>
    have : l = 0 := Fin.ext hm
    subst this
    rfl
  | succ m ih =>
    have hm' : m < (r - 1) * (d + 1) + 1 := by omega
    have hl : ((⟨m, hm'⟩ : Pt r d) : ℕ) + 1 < (r - 1) * (d + 1) + 1 := by simp only; omega
    have hll : l = ⟨(⟨m, hm'⟩ : Pt r d) + 1, hl⟩ := Fin.ext hm
    obtain ⟨π, hπ, h⟩ := sortF_succ (c := c) hr ⟨m, hm'⟩ hl
    subst hll
    rw [sign_sigS_comp e (sortF_bij hr hc _) (sortF_bij hr hc _) π hπ h]
    exact ih _ rfl

/-! ### The linear system and admissible bijections -/

/-- The right-hand side: the indicator of the coordinate `0`. -/
def bvec (ρ : Rw r d) : ℝ := if (ρ.2 : ℕ) = 0 then 1 else 0

/-- The matrix of the linear system, with rows `Rw r d` and columns `Cl r d`. -/
def tvMat (c : Pt r d → Fin r) (u : Pt r d → ℕ → ℝ) (ρ : Rw r d) : Cl r d → ℝ
  | .inl i => if c i = ρ.1 then u i ρ.2 else 0
  | .inr s => if (ρ.2 : ℕ) = s + 1 then 1 else 0

/-- The matrix with column `inl l` replaced by `bvec`. -/
def ent (c : Pt r d → Fin r) (u : Pt r d → ℕ → ℝ) (l : Pt r d) (ρ : Rw r d) (x : Cl r d) : ℝ :=
  if x = .inl l then bvec ρ else tvMat c u ρ x

variable {u : Pt r d → ℕ → ℝ} {F : Cl r d → Rw r d}

theorem adm_self (hA : ∀ x, ent c u l (F x) x ≠ 0) : ((F (.inl l)).2 : ℕ) = 0 := by
  have := hA (.inl l)
  unfold ent bvec at this
  rw [ite_eq_left rfl] at this
  by_contra h
  exact this (ite_eq_right h)

theorem adm_pt (hA : ∀ x, ent c u l (F x) x ≠ 0) {i : Pt r d} (hi : i ≠ l) :
    (F (.inl i)).1 = c i := by
  have := hA (.inl i)
  unfold ent at this
  rw [ite_eq_right (by simpa using hi)] at this
  simp only [tvMat] at this
  by_contra h
  exact this (ite_eq_right (Ne.symm h))

theorem adm_unit (hA : ∀ x, ent c u l (F x) x ≠ 0) (s : Fin d) :
    ((F (.inr s)).2 : ℕ) = s + 1 := by
  have := hA (.inr s)
  unfold ent at this
  rw [ite_eq_right (by simp)] at this
  simp only [tvMat] at this
  by_contra h
  exact this (ite_eq_right h)

theorem adm_prod (hA : ∀ x, ent c u l (F x) x ≠ 0) :
    ∏ x, ent c u l (F x) x = ∏ i ∈ univ.erase l, u i (F (.inl i)).2 := by
  rw [Fintype.prod_sum_type, ← mul_prod_erase univ _ (mem_univ l)]
  have h1 : ent c u l (F (.inl l)) (.inl l) = 1 := by
    unfold ent bvec
    rw [ite_eq_left rfl, ite_eq_left (adm_self hA)]
  have h2 : ∀ s, ent c u l (F (.inr s)) (.inr s) = 1 := fun s => by
    unfold ent
    rw [ite_eq_right (by simp)]
    simp only [tvMat]
    rw [ite_eq_left (adm_unit hA s)]
  have h3 : ∀ i ∈ univ.erase l, ent c u l (F (.inl i)) (.inl i) = u i (F (.inl i)).2 :=
    fun i hi => by
      have hi' : i ≠ l := ne_of_mem_erase hi
      unfold ent
      rw [ite_eq_right (by simpa using hi')]
      simp only [tvMat]
      rw [ite_eq_left (adm_pt hA hi').symm]
  rw [h1, one_mul, prod_congr rfl h3]
  simp [h2]

/-- Counting the rows above level `t` through an admissible bijection. -/
theorem card_split (hF : Bijective F) (hA : ∀ x, ent c u l (F x) x ≠ 0) (t : ℕ) :
    #{i ∈ univ.erase l | t < ((F (.inl i)).2 : ℕ)} + #{s : Fin d | t < (s : ℕ) + 1} =
      #{ρ : Rw r d | t < (ρ.2 : ℕ)} := by
  have h1 : #{ρ : Rw r d | t < (ρ.2 : ℕ)} = #{x : Cl r d | t < ((F x).2 : ℕ)} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.ofBijective F hF).subtypeEquiv fun _ => Iff.rfl).symm
  have h2 : #{x : Cl r d | t < ((F x).2 : ℕ)} =
      #{i : Pt r d | t < ((F (.inl i)).2 : ℕ)} + #{s : Fin d | t < ((F (.inr s)).2 : ℕ)} := by
    simp only [card_filter, Fintype.sum_sum_type]
  have h3 : #{i : Pt r d | t < ((F (.inl i)).2 : ℕ)} =
      #{i ∈ univ.erase l | t < ((F (.inl i)).2 : ℕ)} := by
    rw [filter_erase, erase_eq_of_notMem]
    simp [adm_self hA]
  have h4 : #{s : Fin d | t < ((F (.inr s)).2 : ℕ)} = #{s : Fin d | t < (s : ℕ) + 1} := by
    congr 1
    exact filter_congr fun s _ => by rw [adm_unit hA]
  omega

theorem sortF_ent_pos (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) (x : Cl r d) :
    0 < ent c u l (sortF c l x) x := by
  rcases x with i | s
  · by_cases hi : i = l
    · rw [hi]
      simp [ent, sortF, bvec]
    · simp only [ent, sortF, hi, tvMat, ite_false, Sum.inl.injEq, ite_true]
      exact hpos i _ (by unfold lvl; omega)
  · simp [ent, sortF, tvMat]

/-- An admissible bijection whose point columns have the same levels as those of an admissible
injection `G` is `G`. -/
theorem eq_of_lvl {G : Cl r d → Rw r d} (hF : Bijective F) (hG : Injective G)
    (hAF : ∀ x, ent c u l (F x) x ≠ 0) (hAG : ∀ x, ent c u l (G x) x ≠ 0)
    (h : ∀ i, i ≠ l → ((F (.inl i)).2 : ℕ) = (G (.inl i)).2) : F = G := by
  have hpt : ∀ i, i ≠ l → F (.inl i) = G (.inl i) := fun i hi =>
    row_ext (by rw [adm_pt hAF hi, adm_pt hAG hi]) (h i hi)
  have hunit : ∀ z x : Cl r d, (¬ ∃ j, j ≠ l ∧ z = .inl j) → (¬ ∃ i, i ≠ l ∧ x = .inl i) →
      ((F z).2 : ℕ) = (G x).2 → z = x := by
    intro z x hz hx hzx
    rcases z with j | s <;> rcases x with i | s'
    · have hj : j = l := by by_contra hj; exact hz ⟨j, hj, rfl⟩
      have hi : i = l := by by_contra hi; exact hx ⟨i, hi, rfl⟩
      rw [hj, hi]
    · have hj : j = l := by by_contra hj; exact hz ⟨j, hj, rfl⟩
      rw [hj, adm_self hAF, adm_unit hAG] at hzx
      omega
    · have hi : i = l := by by_contra hi; exact hx ⟨i, hi, rfl⟩
      rw [hi, adm_self hAG, adm_unit hAF] at hzx
      omega
    · rw [adm_unit hAF, adm_unit hAG] at hzx
      rw [Fin.ext (by omega : (s : ℕ) = s')]
  funext x
  by_cases hx : ∃ i, i ≠ l ∧ x = .inl i
  · obtain ⟨i, hi, rfl⟩ := hx
    exact hpt i hi
  · by_contra hne
    obtain ⟨z, hz⟩ := hF.2 (G x)
    by_cases hz' : ∃ j, j ≠ l ∧ z = .inl j
    · obtain ⟨j, hj, rfl⟩ := hz'
      rw [hpt j hj] at hz
      exact hx ⟨j, hj, (hG hz).symm⟩
    · have hzx : z = x := hunit z x hz' hx (by rw [hz])
      exact hne (hzx ▸ hz)

/-! ### The exchange argument -/

theorem telescope {d : ℕ} {v : ℕ → ℝ} (hpos : ∀ t ≤ d, 0 < v t) :
    ∀ t ≤ d, v t = v 0 * ∏ s ∈ range t, v (s + 1) / v s := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih (by omega)]
    have := (hpos t (by omega)).ne'
    field_simp

/-- Exchange lemma: replacing elements of `S` by larger ones of an upper set `T` gains a factor
`q` each time. -/
theorem exchange {ι : Type*} [LinearOrder ι] {q : ℝ} (hq : 1 ≤ q) {g : ι → ℝ}
    {A T : Finset ι} (hg : ∀ a ∈ A, 0 < g a) (hord : ∀ a ∈ A, ∀ b ∈ A, a < b → q * g a < g b)
    (hTA : T ⊆ A) (hT : ∀ a ∈ A, ∀ b ∈ T, a ∉ T → a < b) {S : Finset ι} (hSA : S ⊆ A)
    (hcard : #S = #T) (hST : S ≠ T) : q * ∏ i ∈ S, g i ≤ ∏ i ∈ T, g i := by
  obtain ⟨m, hm⟩ : ∃ m, #(S \ T) = m := ⟨_, rfl⟩
  induction m generalizing S with
  | zero =>
    exfalso
    apply hST
    have : S ⊆ T := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at hm
    exact eq_of_subset_of_card_le this hcard.ge
  | succ m ih =>
    obtain ⟨a, ha⟩ : (S \ T).Nonempty := by rw [← card_pos]; omega
    rw [mem_sdiff] at ha
    have hTS : ¬ T ⊆ S := fun h => hST (eq_of_subset_of_card_le h hcard.le).symm
    obtain ⟨b, hbT, hbS⟩ := not_subset.1 hTS
    have hab : a < b := hT a (hSA ha.1) b hbT ha.2
    have hbS' : b ∉ S.erase a := fun h => hbS (mem_of_mem_erase h)
    have hS'A : insert b (S.erase a) ⊆ A :=
      insert_subset (hTA hbT) ((erase_subset _ _).trans hSA)
    have hS1 : 1 ≤ #S := card_pos.2 ⟨a, ha.1⟩
    have hS'card : #(insert b (S.erase a)) = #T := by
      rw [card_insert_of_notMem hbS', card_erase_of_mem ha.1]
      omega
    have hS'm : #(insert b (S.erase a) \ T) = m := by
      have : insert b (S.erase a) \ T = (S \ T).erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ hbT) h2
          · exact ⟨h1.1, h1.2, h2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [this, card_erase_of_mem (mem_sdiff.2 ha)]
      omega
    have hle : ∏ i ∈ insert b (S.erase a), g i ≤ ∏ i ∈ T, g i := by
      by_cases h : insert b (S.erase a) = T
      · rw [h]
      · have := ih hS'A hS'card h hS'm
        have hpos : 0 < ∏ i ∈ insert b (S.erase a), g i := prod_pos fun i hi => hg i (hS'A hi)
        nlinarith
    have hE : 0 ≤ ∏ i ∈ S.erase a, g i :=
      prod_nonneg fun i hi => (hg i (hSA (mem_of_mem_erase hi))).le
    have hlt := hord a (hSA ha.1) b (hTA hbT) hab
    calc q * ∏ i ∈ S, g i = (q * g a) * ∏ i ∈ S.erase a, g i := by
          rw [← mul_prod_erase S g ha.1]; ring
      _ ≤ g b * ∏ i ∈ S.erase a, g i := mul_le_mul_of_nonneg_right hlt.le hE
      _ = ∏ i ∈ insert b (S.erase a), g i := (prod_insert hbS').symm
      _ ≤ ∏ i ∈ T, g i := hle

theorem mul_prod_le {ι : Type*} [DecidableEq ι] {I : Finset ι} {X Y : ι → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hX : ∀ t ∈ I, 0 ≤ X t) (hXY : ∀ t ∈ I, X t ≤ Y t) {t0 : ι} (ht0 : t0 ∈ I)
    (h0 : q * X t0 ≤ Y t0) : q * ∏ t ∈ I, X t ≤ ∏ t ∈ I, Y t := by
  rw [← mul_prod_erase I X ht0, ← mul_prod_erase I Y ht0, ← mul_assoc]
  exact mul_le_mul h0
    (prod_le_prod₀ (fun t ht => hX t (mem_of_mem_erase ht))
      (fun t ht => hXY t (mem_of_mem_erase ht)))
    (prod_nonneg fun t ht => hX t (mem_of_mem_erase ht))
    (le_trans (mul_nonneg hq (hX t0 ht0)) h0)

/-- Among level assignments with the same level counts, the monotone one has the largest
product, by a factor `q`. -/
theorem prod_lvl_le {ι : Type*} [LinearOrder ι] {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {u : ι → ℕ → ℝ} (hpos : ∀ i, ∀ t ≤ d, 0 < u i t)
    (hord : ∀ i j, i < j → ∀ t < d, q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    {A : Finset ι} {lam mu : ι → ℕ} (hlam : ∀ i ∈ A, lam i ≤ d) (hmu : ∀ i ∈ A, mu i ≤ d)
    (hcard : ∀ t < d, #{i ∈ A | t < lam i} = #{i ∈ A | t < mu i})
    (hmono : ∀ i ∈ A, ∀ j ∈ A, i < j → mu i ≤ mu j) (hne : ∃ i ∈ A, lam i ≠ mu i) :
    q * ∏ i ∈ A, u i (lam i) ≤ ∏ i ∈ A, u i (mu i) := by
  set g : ι → ℕ → ℝ := fun i t => u i (t + 1) / u i t with hg
  have hgpos : ∀ i, ∀ t < d, 0 < g i t := fun i t ht =>
    div_pos (hpos i _ (by omega)) (hpos i _ (by omega))
  have hgord : ∀ i j, i < j → ∀ t < d, q * g i t < g j t := by
    intro i j hij t ht
    have h1 := hpos i t (by omega)
    have h2 := hpos j t (by omega)
    have := hord i j hij t ht
    simp only [hg]
    rw [← mul_div_assoc, div_lt_div_iff₀ h1 h2]
    linarith
  have hexp : ∀ lam' : ι → ℕ, (∀ i ∈ A, lam' i ≤ d) → ∏ i ∈ A, u i (lam' i) =
      (∏ i ∈ A, u i 0) * ∏ t ∈ range d, ∏ i ∈ A with t < lam' i, g i t := by
    intro lam' hl
    have h1 : ∀ i ∈ A, u i (lam' i) =
        u i 0 * ∏ t ∈ range d, (if t < lam' i then g i t else 1) := by
      intro i hi
      rw [telescope (hpos i) _ (hl i hi), ← prod_filter]
      congr 2
      ext t
      simp only [mem_range, mem_filter]
      have := hl i hi
      omega
    rw [prod_congr rfl h1, prod_mul_distrib, prod_comm]
    simp only [prod_filter]
  rw [hexp lam hlam, hexp mu hmu, ← mul_assoc, mul_comm q, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => (hpos i 0 (by omega)).le)
  obtain ⟨i0, hi0, hne0⟩ := hne
  have hXpos : ∀ t ∈ range d, 0 ≤ ∏ i ∈ A with t < lam i, g i t := fun t ht =>
    prod_nonneg fun i _ => (hgpos i t (mem_range.1 ht)).le
  have hstep : ∀ t ∈ range d, {i ∈ A | t < lam i} ≠ {i ∈ A | t < mu i} →
      q * ∏ i ∈ A with t < lam i, g i t ≤ ∏ i ∈ A with t < mu i, g i t := by
    intro t ht hST
    have ht' := mem_range.1 ht
    refine exchange hq (A := A) (fun i _ => hgpos i t ht')
      (fun a _ b _ hab => hgord a b hab t ht') (filter_subset _ _) ?_ (filter_subset _ _)
      (hcard t ht') hST
    intro a ha b hb haT
    rw [mem_filter] at hb haT
    by_contra hba
    rcases (not_lt.1 hba).lt_or_eq with hba | hba
    · exact haT ⟨ha, lt_of_lt_of_le hb.2 (hmono b hb.1 a ha hba)⟩
    · exact haT ⟨ha, hba ▸ hb.2⟩
  refine mul_prod_le (by linarith) hXpos (fun t ht => ?_)
    (t0 := min (lam i0) (mu i0)) ?_ ?_
  · by_cases hST : {i ∈ A | t < lam i} = {i ∈ A | t < mu i}
    · rw [hST]
    · have := hstep t ht hST
      have := hXpos t ht
      nlinarith
  · have := hlam i0 hi0
    have := hmu i0 hi0
    rw [mem_range]
    omega
  · apply hstep _ (by have := hlam i0 hi0; have := hmu i0 hi0; rw [mem_range]; omega)
    intro hST
    have := congrArg (i0 ∈ ·) hST
    simp only [mem_filter, hi0, true_and, eq_iff_iff] at this
    omega

/-! ### Domination of the sorted term -/

/-- Every admissible bijection other than the sorted one gives a term smaller by a factor `q`. -/
theorem dom (hr : 2 ≤ r) (hc : Colorful r d c) {q : ℝ} (hq : 1 ≤ q)
    (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    (hF : Bijective F) (hne : F ≠ sortF c l) :
    q * |∏ x, ent c u l (F x) x| ≤ ∏ x, ent c u l (sortF c l x) x := by
  have hS : ∀ x, ent c u l (sortF c l x) x ≠ 0 := fun x => (sortF_ent_pos hpos x).ne'
  by_cases hA : ∀ x, ent c u l (F x) x ≠ 0
  · rw [adm_prod hA, adm_prod hS,
      abs_of_nonneg (prod_nonneg fun i _ => (hpos i _ (F (.inl i)).2.2).le)]
    refine prod_lvl_le (d := d) hq (fun i t ht => hpos i t (by omega))
      (fun i j hij t ht => hord i j hij t (by omega)) (A := univ.erase l)
      (lam := fun i => ((F (.inl i)).2 : ℕ)) (mu := fun i => ((sortF c l (.inl i)).2 : ℕ))
      (fun i _ => Nat.lt_succ_iff.1 (F (.inl i)).2.2)
      (fun i _ => Nat.lt_succ_iff.1 (sortF c l (.inl i)).2.2) (fun t _ => ?_) ?_ ?_
    · have h1 := card_split hF hA t
      have h2 := card_split (sortF_bij hr hc l) hS t
      omega
    · intro i hi j hj hij
      rw [sortF_inl_snd (ne_of_mem_erase hi), sortF_inl_snd (ne_of_mem_erase hj)]
      exact lvl_mono hr (ne_of_mem_erase hi) (ne_of_mem_erase hj) hij
    · by_contra h
      push Not at h
      exact hne (eq_of_lvl hF (sortF_inj hr hc) hA hS fun i hi =>
        h i (mem_erase.2 ⟨hi, mem_univ _⟩))
  · push Not at hA
    obtain ⟨x, hx⟩ := hA
    rw [prod_eq_zero (f := fun x => ent c u l (F x) x) (mem_univ x) hx, abs_zero, mul_zero]
    exact (prod_pos fun x _ => sortF_ent_pos hpos x).le

/-! ### Cramer's rule -/

/-- The matrix of the system, with columns reindexed by `e`. -/
def tvA (c : Pt r d → Fin r) (u : Pt r d → ℕ → ℝ) (e : Cl r d ≃ Rw r d) :
    Matrix (Rw r d) (Rw r d) ℝ :=
  Matrix.of fun ρ κ => tvMat c u ρ (e.symm κ)

theorem tvA_apply (e : Cl r d ≃ Rw r d) (ρ κ : Rw r d) :
    tvA c u e ρ κ = tvMat c u ρ (e.symm κ) := rfl

/-- The Leibniz term of the permutation `σ` in the determinant giving coordinate `l`. -/
def term (c : Pt r d → Fin r) (u : Pt r d → ℕ → ℝ) (l : Pt r d) (e : Cl r d ≃ Rw r d)
    (σ : Perm (Rw r d)) : ℝ :=
  ∏ x, ent c u l (σ (e x)) x

theorem cramer_eq (e : Cl r d ≃ Rw r d) (l : Pt r d) :
    (tvA c u e).cramer bvec (e (.inl l)) =
      ∑ σ : Perm (Rw r d), ((sign σ : ℤ) : ℝ) * term c u l e σ := by
  rw [Matrix.cramer_apply, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  exact (Fintype.prod_equiv e _ _ fun x => by simp [Matrix.updateCol_apply, ent, tvA]).symm

theorem abs_sign_cast (σ : Perm (Rw r d)) : |((sign σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]

theorem sign_cast_mul_self (σ : Perm (Rw r d)) :
    ((sign σ : ℤ) : ℝ) * ((sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h]

/-- If the Leibniz term of `σ0` is larger than the sum of the absolute values of all other terms,
the `l`-th point coordinate of the Cramer solution has the sign of `σ0`. -/
theorem key_of_dominant (e : Cl r d ≃ Rw r d) (l : Pt r d) (σ0 : Perm (Rw r d))
    (hR : ∑ σ ∈ univ.erase σ0, |term c u l e σ| < term c u l e σ0) :
    0 < ((sign σ0 : ℤ) : ℝ) * (tvA c u e).cramer bvec (e (.inl l)) := by
  have hR' : |∑ σ ∈ univ.erase σ0, ((sign σ : ℤ) : ℝ) * term c u l e σ| < term c u l e σ0 := by
    calc |∑ σ ∈ univ.erase σ0, ((sign σ : ℤ) : ℝ) * term c u l e σ|
        ≤ ∑ σ ∈ univ.erase σ0, |((sign σ : ℤ) : ℝ) * term c u l e σ| := abs_sum_le_sum_abs _ _
      _ = ∑ σ ∈ univ.erase σ0, |term c u l e σ| := by
          simp only [abs_mul, abs_sign_cast, one_mul]
      _ < term c u l e σ0 := hR
  rw [cramer_eq, ← add_sum_erase univ (fun σ => ((sign σ : ℤ) : ℝ) * term c u l e σ)
    (mem_univ σ0), mul_add, ← mul_assoc, sign_cast_mul_self, one_mul]
  have := neg_abs_le (((sign σ0 : ℤ) : ℝ) *
    ∑ σ ∈ univ.erase σ0, ((sign σ : ℤ) : ℝ) * term c u l e σ)
  rw [abs_mul, abs_sign_cast, one_mul] at this
  linarith

/-- The `l`-th point coordinate of the Cramer solution is nonzero, with the sign of the sorted
bijection. -/
theorem key (hr : 2 ≤ r) (hc : Colorful r d c) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q) (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    (e : Cl r d ≃ Rw r d) (l : Pt r d) :
    0 < ((sign (sigS e (sortF_bij hr hc l)) : ℤ) : ℝ) * (tvA c u e).cramer bvec (e (.inl l)) := by
  have hf : (1 : ℝ) ≤ ((r * (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  set σ0 := sigS e (sortF_bij hr hc l) with hσ0def
  have hσ0 : term c u l e σ0 = ∏ x, ent c u l (sortF c l x) x := by
    simp only [term, hσ0def, sigS_apply]
  have hP : 0 < term c u l e σ0 := by
    rw [hσ0]
    exact prod_pos fun x _ => sortF_ent_pos hpos x
  have hdom : ∀ σ ∈ univ.erase σ0, |term c u l e σ| ≤ term c u l e σ0 / q := by
    intro σ hσ
    rw [le_div_iff₀ hq0, mul_comm, hσ0]
    refine dom hr hc hq1 hpos hord (F := fun x => σ (e x)) (σ.bijective.comp e.bijective) ?_
    intro h
    apply ne_of_mem_erase hσ
    refine Equiv.ext fun κ => ?_
    have := congrFun h (e.symm κ)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, ← sigS_apply e (sortF_bij hr hc l) (e.symm κ), Equiv.apply_symm_apply]
  have hcard : ((univ.erase σ0).card : ℝ) < q := by
    calc ((univ.erase σ0).card : ℝ) ≤ (Fintype.card (Perm (Rw r d)) : ℝ) := by
          exact_mod_cast card_erase_le
      _ = ((r * (d + 1)).factorial : ℝ) := by
          rw [Fintype.card_perm]
          simp [Fintype.card_prod]
      _ < q := hq
  refine key_of_dominant e l σ0 ?_
  calc ∑ σ ∈ univ.erase σ0, |term c u l e σ|
      ≤ ∑ σ ∈ univ.erase σ0, term c u l e σ0 / q := sum_le_sum hdom
    _ = (univ.erase σ0).card * (term c u l e σ0 / q) := by rw [sum_const, nsmul_eq_mul]
    _ < q * (term c u l e σ0 / q) := mul_lt_mul_of_pos_right hcard (div_pos hP hq0)
    _ = term c u l e σ0 := mul_div_cancel₀ _ hq0.ne'

/-- Row `(m, t)` of `A y = det A • b`: the colour-`m` sum of the point coordinates does not depend
on `m`. -/
theorem row_sum (e : Cl r d ≃ Rw r d) (m : Fin r) {t : ℕ} (ht : t < d + 1) :
    ∑ i with c i = m, (tvA c u e).cramer bvec (e (.inl i)) * u i t =
      (tvA c u e).det * (if t = 0 then 1 else 0) -
        ∑ s : Fin d, (if t = (s : ℕ) + 1 then (1 : ℝ) else 0) *
          (tvA c u e).cramer bvec (e (.inr s)) := by
  have h := congrFun (Matrix.mulVec_cramer (tvA c u e) bvec) (m, ⟨t, ht⟩)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [← e.sum_comp] at h
  simp only [tvA_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type, tvMat, bvec] at h
  rw [sum_filter]
  have : ∑ i, (if c i = m then (tvA c u e).cramer bvec (e (.inl i)) * u i t else 0) =
      ∑ i, (if c i = m then u i t else 0) * (tvA c u e).cramer bvec (e (.inl i)) :=
    sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [this]
  linarith

end OrdQTverberg

open OrdQTverberg in
/-- **Colourful colourings of strongly ordered sequences are Tverberg partitions.** If `r ≥ 2`,
`u` is `OrdQ q (d + 1)` with `q > (r(d+1))!` and `c` is colourful, there are positive weights `y`
such that the weighted colour sums `∑_{c i = m} y i u i t` agree for all colours `m` and all
coordinates `t ≤ d`. -/
theorem tverberg_of_ordQ {r d : ℕ} (hr : 2 ≤ r) {q : ℝ}
    (hq : ((r * (d + 1)).factorial : ℝ) < q)
    {u : Fin ((r - 1) * (d + 1) + 1) → ℕ → ℝ} (hu : OrdQ q (d + 1) u)
    {c : Fin ((r - 1) * (d + 1) + 1) → Fin r} (hc : Colorful r d c) :
    ∃ y : Fin ((r - 1) * (d + 1) + 1) → ℝ, (∀ i, 0 < y i) ∧
      ∀ m m' : Fin r, ∀ t ≤ d,
        ∑ i with c i = m, y i * u i t = ∑ i with c i = m', y i * u i t := by
  obtain ⟨e⟩ : Nonempty (Cl r d ≃ Rw r d) := ⟨Fintype.equivOfCardEq (card_eq (by omega))⟩
  refine ⟨fun i => ((sign (sigS e (sortF_bij hr hc 0)) : ℤ) : ℝ) *
    (tvA c u e).cramer bvec (e (.inl i)), fun i => ?_, fun m m' t ht => ?_⟩
  · have := key hr hc hq hu.1 hu.2 e i
    rwa [sign_const hr hc e i] at this
  · simp only [mul_assoc, ← mul_sum]
    rw [row_sum e m (by omega), row_sum e m' (by omega)]

end TopComb
