module

public import TopComb.Index.Hyperoctahedral.Homotopy

@[expose] public section

/-!
# The cell `θ_{k,ℓ}` in the join, its chart, walls and pairings

Let `k + 1` hyperplanes, `ℓ < d` (`ℓ : Fin d`), and `Amb d (k + 1) = (ℝ^{d+1})^{k+1}` with columns
`z₀, …, z_k` (arXiv:1509.02959, Example 3.12 and Lemma 3.13, with indices from `0`). The cell
`θ_{k,ℓ} = {0 <_{ℓ+1} x₀ <_1 x₁ <_1 ⋯ <_1 x_k}` lies in the slice where the first `ℓ` coordinates
of `x₀` vanish. Its **gap coordinates** are `gapK ℓ z = (z₀,ℓ, z₁,₀ − z₀,₀, …, z_k,₀ − z_{k−1},₀)`.

The chart `chartL ℓ : (ℝ^{k+1}) × K → Amb d (k + 1)`, `(g, w) ↦ cellSec ℓ g + w`, is linear and
injective onto the slice: `cellSec ℓ g` is the point with first coordinates
`frK ℓ g r = ∑_{q ≤ r} ε_q g_q` (`ε₀ = 1` if `ℓ = 0`, else `0`; `ε_q = 1` for `q > 0`) and, if
`ℓ > 0`, `g₀` in place `ℓ` of `z₀`; `K = KSub ℓ` is the complement of these coordinates. The gap
coordinates of `chartL ℓ (g, w)` are `g` (`gapK_chartL`), every point of the slice is in the image
(`chartL_gap`), and `jnK` splits orthogonally (`jnK_chartL`).

The `k + 1` walls `gᵢ = 0` are paired by elements `pairEl ℓ i` of `W_{k+1}`: the antipode of
`z₀` for the wall `0`, the antipode of `z₁` for the wall `1` if `ℓ > 0`, and the transposition of
`z_{r}`, `z_{r+1}` for the other walls `r + 1`. Each fixes `cellSec ℓ g` on its wall
(`pairEl_cellSec`), preserves `K` and `jnK`, is an involution, and negates the separating functional
`sepAmb ℓ i` (the coordinate `ℓ + 1` of `z₀`, resp. `z₁`, resp. of `z_r − z_{r+1}`), which is `1`
on a vector `sepVec ℓ i` of `K`.
-/

noncomputable section

open Set Module TopComb.MassPartition

namespace TopComb.Hyperoctahedral

variable {d k : ℕ}

/-! ### Coordinates -/

/-- The coordinate `z c i` as a linear functional. -/
def coordK (c : Fin (k + 1)) (i : Fin (d + 1)) : Amb d (k + 1) →ₗ[ℝ] ℝ where
  toFun z := z c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordK_apply (c : Fin (k + 1)) (i : Fin (d + 1)) (z : Amb d (k + 1)) :
    coordK c i z = z c i := rfl

/-- The unit vector at the coordinate `(c, i)`. -/
def ambUnit (c : Fin (k + 1)) (i : Fin (d + 1)) : Amb d (k + 1) :=
  fun q => WithLp.toLp 2 fun i' => if q = c ∧ i' = i then 1 else 0

theorem ambUnit_apply (c q : Fin (k + 1)) (i i' : Fin (d + 1)) :
    ambUnit c i q i' = if q = c ∧ i' = i then 1 else 0 := rfl

/-! ### The section and the chart -/

/-- `ε₀`: `1` if `ℓ = 0`, else `0`. -/
def eZero (ℓ : Fin d) : ℝ := if (ℓ : ℕ) = 0 then 1 else 0

/-- `ε_q`. -/
def epsK (ℓ : Fin d) (q : Fin (k + 1)) : ℝ := if q = 0 then eZero ℓ else 1

/-- The first coordinate `∑_{q ≤ r} ε_q g_q` of the column `r` of `cellSec ℓ g`. -/
def frK (ℓ : Fin d) (g : Fin (k + 1) → ℝ) (r : Fin (k + 1)) : ℝ :=
  ∑ q, if q ≤ r then epsK ℓ q * g q else 0

/-- The coordinates of `cellSec ℓ g`. -/
def secV (ℓ : Fin d) (g : Fin (k + 1) → ℝ) (r : Fin (k + 1)) (i : Fin (d + 1)) : ℝ :=
  (if i = 0 then frK ℓ g r else 0) +
    (if r = 0 ∧ i = ℓ.castSucc then (1 - eZero ℓ) * g 0 else 0)

theorem frK_add (ℓ : Fin d) (g g' : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    frK ℓ (g + g') r = frK ℓ g r + frK ℓ g' r := by
  simp only [frK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp [mul_add]

theorem frK_smul (ℓ : Fin d) (a : ℝ) (g : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    frK ℓ (a • g) r = a * frK ℓ g r := by
  simp only [frK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp; ring

theorem secV_add (ℓ : Fin d) (g g' : Fin (k + 1) → ℝ) (r : Fin (k + 1)) (i : Fin (d + 1)) :
    secV ℓ (g + g') r i = secV ℓ g r i + secV ℓ g' r i := by
  simp only [secV, frK_add, Pi.add_apply]
  split_ifs <;> ring

theorem secV_smul (ℓ : Fin d) (a : ℝ) (g : Fin (k + 1) → ℝ) (r : Fin (k + 1))
    (i : Fin (d + 1)) : secV ℓ (a • g) r i = a * secV ℓ g r i := by
  simp only [secV, frK_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The section `g ↦ cellSec ℓ g` of the gap coordinates. -/
def cellSec (ℓ : Fin d) : (Fin (k + 1) → ℝ) →ₗ[ℝ] Amb d (k + 1) where
  toFun g r := WithLp.toLp 2 (secV ℓ g r)
  map_add' g g' := funext fun r => PiLp.ext fun i => secV_add ℓ g g' r i
  map_smul' a g := funext fun r => PiLp.ext fun i => secV_smul ℓ a g r i

theorem cellSec_apply (ℓ : Fin d) (g : Fin (k + 1) → ℝ) (r : Fin (k + 1)) (i : Fin (d + 1)) :
    cellSec ℓ g r i = secV ℓ g r i := by
  simp [cellSec]

/-- The complement `K` of the coordinates of the section: the coordinates `0, …, ℓ` of `z₀` and
the coordinate `0` of `z₁, …, z_k` vanish. -/
def KSub (ℓ : Fin d) : Submodule ℝ (Amb d (k + 1)) where
  carrier := {z | (∀ i, i ≤ ℓ.castSucc → z 0 i = 0) ∧ ∀ r : Fin k, z r.succ 0 = 0}
  add_mem' {a b} ha hb := ⟨fun i hi => by
      show a 0 i + b 0 i = 0
      rw [ha.1 i hi, hb.1 i hi, add_zero], fun r => by
      show a r.succ 0 + b r.succ 0 = 0
      rw [ha.2 r, hb.2 r, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' c a ha := ⟨fun i hi => by
      show c * a 0 i = 0
      rw [ha.1 i hi, mul_zero], fun r => by
      show c * a r.succ 0 = 0
      rw [ha.2 r, mul_zero]⟩

theorem mem_KSub {ℓ : Fin d} {z : Amb d (k + 1)} :
    z ∈ KSub ℓ ↔ (∀ i, i ≤ ℓ.castSucc → z 0 i = 0) ∧ ∀ r : Fin k, z r.succ 0 = 0 := Iff.rfl

theorem KSub_zero_coord {ℓ : Fin d} {w : Amb d (k + 1)} (hw : w ∈ KSub ℓ) (q : Fin (k + 1)) :
    w q 0 = 0 := by
  induction q using Fin.cases with
  | zero => exact hw.1 0 (Fin.zero_le _)
  | succ r => exact hw.2 r

theorem KSub_l {ℓ : Fin d} {w : Amb d (k + 1)} (hw : w ∈ KSub ℓ) : w 0 ℓ.castSucc = 0 :=
  hw.1 _ le_rfl

/-- The chart domain `ℝ^{k+1} × K`. -/
abbrev EK (d k : ℕ) (ℓ : Fin d) := (Fin (k + 1) → ℝ) × ↥(KSub (k := k) ℓ)

/-- The chart `(g, w) ↦ cellSec ℓ g + w`. -/
def chartL (ℓ : Fin d) : EK d k ℓ →ₗ[ℝ] Amb d (k + 1) := (cellSec ℓ).coprod (KSub ℓ).subtype

theorem chartL_apply (ℓ : Fin d) (u : EK d k ℓ) : chartL ℓ u = cellSec ℓ u.1 + u.2 := rfl

/-- The gap coordinates. -/
def gapK (ℓ : Fin d) (z : Amb d (k + 1)) (q : Fin (k + 1)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) (z 0 ℓ.castSucc) (fun r => z r.succ 0 - z r.castSucc 0) q

theorem gapK_zero (ℓ : Fin d) (z : Amb d (k + 1)) : gapK ℓ z 0 = z 0 ℓ.castSucc := rfl

theorem gapK_succ (ℓ : Fin d) (z : Amb d (k + 1)) (r : Fin k) :
    gapK ℓ z r.succ = z r.succ 0 - z r.castSucc 0 := rfl

theorem castSucc_eq_zero_iff (ℓ : Fin d) : ℓ.castSucc = 0 ↔ (ℓ : ℕ) = 0 := by
  rw [Fin.ext_iff]; simp

theorem eZero_of_eq {ℓ : Fin d} (h : (ℓ : ℕ) = 0) : eZero ℓ = 1 := ite_eq_left h

theorem eZero_of_ne {ℓ : Fin d} (h : (ℓ : ℕ) ≠ 0) : eZero ℓ = 0 := ite_eq_right h

theorem frK_zero (ℓ : Fin d) (g : Fin (k + 1) → ℝ) : frK ℓ g 0 = eZero ℓ * g 0 := by
  simp only [frK, nonpos_iff_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, epsK]

theorem frK_succ (ℓ : Fin d) (g : Fin (k + 1) → ℝ) (r : Fin k) :
    frK ℓ g r.succ = frK ℓ g r.castSucc + g r.succ := by
  have h : ∀ q : Fin (k + 1), (if q ≤ r.succ then epsK ℓ q * g q else 0) =
      (if q ≤ r.castSucc then epsK ℓ q * g q else 0) +
        (if q = r.succ then epsK ℓ q * g q else 0) := fun q => by
    have e1 : q ≤ r.succ ↔ (q : ℕ) ≤ r + 1 := by rw [Fin.le_iff_val_le_val, Fin.val_succ]
    have e2 : q ≤ r.castSucc ↔ (q : ℕ) ≤ r := by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]
    have e3 : q = r.succ ↔ (q : ℕ) = r + 1 := by rw [Fin.ext_iff, Fin.val_succ]
    by_cases h1 : (q : ℕ) ≤ r
    · rw [ite_eq_left (e1.2 (by omega)), ite_eq_left (e2.2 h1),
        ite_eq_right (fun h => by have := e3.1 h; omega),
        add_zero]
    · by_cases h2 : (q : ℕ) = r + 1
      · rw [ite_eq_left (e1.2 (by omega)), ite_eq_right (fun h => h1 (e2.1 h)),
          ite_eq_left (e3.2 h2), zero_add]
      · rw [ite_eq_right (fun h => by have := e1.1 h; omega), ite_eq_right (fun h => h1 (e2.1 h)),
          ite_eq_right (fun h => h2 (e3.1 h)), add_zero]
  rw [frK, frK, Finset.sum_congr rfl fun q _ => h q, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [epsK, Fin.succ_ne_zero]

theorem secV_zero_coord (ℓ : Fin d) (g : Fin (k + 1) → ℝ) (r : Fin (k + 1)) :
    secV ℓ g r 0 = frK ℓ g r := by
  simp only [secV, ite_true]
  by_cases h : r = 0 ∧ (0 : Fin (d + 1)) = ℓ.castSucc
  · rw [ite_eq_left h, eZero_of_eq ((castSucc_eq_zero_iff ℓ).1 h.2.symm)]; ring
  · rw [ite_eq_right h, add_zero]

theorem secV_l (ℓ : Fin d) (g : Fin (k + 1) → ℝ) : secV ℓ g 0 ℓ.castSucc = g 0 := by
  simp only [secV, true_and, ite_true]
  by_cases h : (ℓ : ℕ) = 0
  · rw [ite_eq_left ((castSucc_eq_zero_iff ℓ).2 h), frK_zero, eZero_of_eq h]; ring
  · rw [ite_eq_right (fun e => h ((castSucc_eq_zero_iff ℓ).1 e)), eZero_of_ne h]; ring

theorem secV_succ (ℓ : Fin d) (g : Fin (k + 1) → ℝ) (r : Fin k) (i : Fin (d + 1)) :
    secV ℓ g r.succ i = if i = 0 then frK ℓ g r.succ else 0 := by
  simp [secV, Fin.succ_ne_zero]

/-- The gap coordinates of the chart are the first chart coordinate. -/
theorem gapK_chartL (ℓ : Fin d) (u : EK d k ℓ) : gapK ℓ (chartL ℓ u) = u.1 := by
  obtain ⟨g, w, hw⟩ := u
  funext q
  induction q using Fin.cases with
  | zero =>
    show cellSec ℓ g 0 ℓ.castSucc + w 0 ℓ.castSucc = g 0
    rw [cellSec_apply, secV_l, KSub_l hw, add_zero]
  | succ r =>
    show (cellSec ℓ g r.succ 0 + w r.succ 0) - (cellSec ℓ g r.castSucc 0 + w r.castSucc 0) =
      g r.succ
    rw [cellSec_apply, cellSec_apply, secV_zero_coord, secV_zero_coord, KSub_zero_coord hw,
      KSub_zero_coord hw, frK_succ]
    ring

theorem chartL_injective (ℓ : Fin d) : Function.Injective (chartL (k := k) ℓ) := by
  intro u u' h
  have h1 : u.1 = u'.1 := by rw [← gapK_chartL ℓ u, ← gapK_chartL ℓ u', h]
  have h2 : (u.2 : Amb d (k + 1)) = u'.2 := by
    have := h
    rw [chartL_apply, chartL_apply, h1] at this
    exact add_left_cancel this
  exact Prod.ext h1 (Subtype.ext h2)

/-- The slice `{z₀,ᵢ = 0 for i < ℓ}`. -/
def ambSlice (ℓ : Fin d) : Set (Amb d (k + 1)) := {z | ∀ i, i < ℓ.castSucc → z 0 i = 0}

theorem frK_gapK {ℓ : Fin d} {z : Amb d (k + 1)} (hz : z ∈ ambSlice ℓ) (r : Fin (k + 1)) :
    frK ℓ (gapK ℓ z) r = z r 0 := by
  induction r using Fin.induction with
  | zero =>
    rw [frK_zero, gapK_zero]
    by_cases h : (ℓ : ℕ) = 0
    · rw [eZero_of_eq h, one_mul, (castSucc_eq_zero_iff ℓ).2 h]
    · rw [eZero_of_ne h, zero_mul, hz 0 (by
        rw [Fin.lt_def]; simp; omega)]
  | succ r ih => rw [frK_succ, ih, gapK_succ]; ring

theorem sub_cellSec_mem {ℓ : Fin d} {z : Amb d (k + 1)} (hz : z ∈ ambSlice ℓ) :
    z - cellSec ℓ (gapK ℓ z) ∈ KSub ℓ := by
  refine ⟨fun i hi => ?_, fun r => ?_⟩
  · show z 0 i - secV ℓ (gapK ℓ z) 0 i = 0
    rcases hi.lt_or_eq with hi | rfl
    · by_cases h0 : i = 0
      · subst h0; rw [secV_zero_coord, frK_gapK hz, sub_self]
      · simp only [secV, ite_eq_right h0, true_and, ite_eq_right hi.ne, add_zero, hz i hi, sub_self]
    · rw [secV_l, gapK_zero, sub_self]
  · show z r.succ 0 - secV ℓ (gapK ℓ z) r.succ 0 = 0
    rw [secV_zero_coord, frK_gapK hz, sub_self]

/-- Every point of the slice is in the image of the chart. -/
theorem chartL_gap {ℓ : Fin d} {z : Amb d (k + 1)} (hz : z ∈ ambSlice ℓ) :
    chartL ℓ (gapK ℓ z, ⟨z - cellSec ℓ (gapK ℓ z), sub_cellSec_mem hz⟩) = z := by
  rw [chartL_apply]; simp

theorem chartL_mem_ambSlice (ℓ : Fin d) (u : EK d k ℓ) : chartL ℓ u ∈ ambSlice ℓ := by
  intro i hi
  show secV ℓ u.1 0 i + (u.2 : Amb d (k + 1)) 0 i = 0
  rw [u.2.2.1 i hi.le, add_zero]
  by_cases h0 : i = 0
  · subst h0
    have hl : (ℓ : ℕ) ≠ 0 := fun h => by rw [Fin.lt_def] at hi; simp at hi; omega
    simp [secV, frK_zero, eZero_of_ne hl, hi.ne]
  · simp [secV, h0, hi.ne]

/-! ### Norms -/

theorem secV_mul_K {ℓ : Fin d} (g : Fin (k + 1) → ℝ) {w : Amb d (k + 1)} (hw : w ∈ KSub ℓ)
    (r : Fin (k + 1)) (i : Fin (d + 1)) : secV ℓ g r i * w r i = 0 := by
  by_cases h0 : i = 0
  · subst h0; rw [KSub_zero_coord hw, mul_zero]
  · by_cases h1 : r = 0 ∧ i = ℓ.castSucc
    · rw [h1.1, h1.2, KSub_l hw, mul_zero]
    · simp [secV, h0, h1]

theorem jnK_chartL (ℓ : Fin d) (u : EK d k ℓ) :
    jnK (chartL ℓ u) = jnK (cellSec ℓ u.1) + jnK (u.2 : Amb d (k + 1)) := by
  simp only [jnK, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [EuclideanSpace.real_norm_sq_eq, chartL_apply, PiLp.add_apply, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := secV_mul_K u.1 u.2.2 r i
  rw [cellSec_apply]
  linear_combination 2 * this

theorem frK_ge {ℓ : Fin d} {g : Fin (k + 1) → ℝ} (hg : ∀ q, 0 ≤ g q) (r : Fin k) :
    g r.succ ≤ frK ℓ g r.succ := by
  rw [frK_succ]
  have : 0 ≤ frK ℓ g r.castSucc := Finset.sum_nonneg fun q _ => by
    split_ifs
    · refine mul_nonneg ?_ (hg q)
      simp only [epsK, eZero]; split_ifs <;> norm_num
    · exact le_rfl
  linarith

theorem sq_le_jnK_cellSec {ℓ : Fin d} {g : Fin (k + 1) → ℝ} (hg : ∀ q, 0 ≤ g q) (q : Fin (k + 1)) :
    g q ^ 2 ≤ jnK (cellSec ℓ g) := by
  have hcoord : ∀ (r : Fin (k + 1)) (i : Fin (d + 1)), cellSec ℓ g r i ^ 2 ≤ jnK (cellSec ℓ g) :=
    fun r i => by
      refine le_trans ?_ (sq_norm_le_jnK _ r)
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => cellSec ℓ g r i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
  induction q using Fin.cases with
  | zero => have := hcoord 0 ℓ.castSucc; rwa [cellSec_apply, secV_l] at this
  | succ r =>
    have h := hcoord r.succ 0
    rw [cellSec_apply, secV_zero_coord] at h
    exact (pow_le_pow_left₀ (hg _) (frK_ge hg r) 2).trans h

/-! ### Walls, pairings and separators -/

/-- The pairing element of the wall `gᵢ = 0`. -/
def pairEl (ℓ : Fin d) (i : Fin (k + 1)) : Wk (k + 1) :=
  Fin.cases (motive := fun _ => Wk (k + 1)) (Wk.flip 0)
    (fun r => if (r : ℕ) = 0 ∧ (ℓ : ℕ) ≠ 0 then Wk.flip r.succ
      else Wk.perm (Equiv.swap r.castSucc r.succ)) i

/-- The separating functional of the wall `gᵢ = 0`. -/
def sepAmb (ℓ : Fin d) (i : Fin (k + 1)) : Amb d (k + 1) →ₗ[ℝ] ℝ :=
  Fin.cases (motive := fun _ => Amb d (k + 1) →ₗ[ℝ] ℝ) (coordK 0 ℓ.succ)
    (fun r => if (r : ℕ) = 0 ∧ (ℓ : ℕ) ≠ 0 then coordK r.succ ℓ.succ
      else coordK r.castSucc ℓ.succ - coordK r.succ ℓ.succ) i

/-- A vector of `K` on which the separating functional is `1`. -/
def sepVec (ℓ : Fin d) (i : Fin (k + 1)) : Amb d (k + 1) :=
  Fin.cases (motive := fun _ => Amb d (k + 1)) (ambUnit 0 ℓ.succ)
    (fun r => if (r : ℕ) = 0 ∧ (ℓ : ℕ) ≠ 0 then ambUnit r.succ ℓ.succ
      else ambUnit r.castSucc ℓ.succ) i

theorem ambUnit_mem_KSub (ℓ : Fin d) (c : Fin (k + 1)) : ambUnit c ℓ.succ ∈ KSub ℓ := by
  have h1 : ∀ i : Fin (d + 1), i ≤ ℓ.castSucc → i ≠ ℓ.succ := fun i hi e => by
    subst e; exact absurd hi (not_le.2 (Fin.castSucc_lt_succ : ℓ.castSucc < ℓ.succ))
  refine ⟨fun i hi => ?_, fun r => ?_⟩
  · rw [ambUnit_apply, ite_eq_right (fun h => h1 i hi h.2)]
  · rw [ambUnit_apply, ite_eq_right (fun h => (Fin.succ_ne_zero ℓ) h.2.symm)]

theorem sepVec_mem (ℓ : Fin d) (i : Fin (k + 1)) : sepVec ℓ i ∈ KSub ℓ := by
  induction i using Fin.cases with
  | zero => exact ambUnit_mem_KSub ℓ 0
  | succ r =>
    simp only [sepVec, Fin.cases_succ]
    split_ifs
    · exact ambUnit_mem_KSub ℓ _
    · exact ambUnit_mem_KSub ℓ _

theorem sepAmb_sepVec (ℓ : Fin d) (i : Fin (k + 1)) : sepAmb ℓ i (sepVec ℓ i) = 1 := by
  induction i using Fin.cases with
  | zero => simp [sepAmb, sepVec, coordK_apply, ambUnit_apply]
  | succ r =>
    simp only [sepAmb, sepVec, Fin.cases_succ]
    split_ifs
    · simp [coordK_apply, ambUnit_apply]
    · simp [coordK_apply, ambUnit_apply, (Fin.castSucc_lt_succ : r.castSucc < r.succ).ne']

theorem update_neg_apply (z : Amb d (k + 1)) (c q : Fin (k + 1)) (i : Fin (d + 1)) :
    Function.update z c (-z c) q i = if q = c then -z q i else z q i := by
  by_cases h : q = c
  · subst h; simp
  · simp [h]

theorem mem_KSub_of {ℓ : Fin d} {w w' : Amb d (k + 1)} (hw : w ∈ KSub ℓ)
    (h : ∀ q i, w q i = 0 → w' q i = 0) : w' ∈ KSub ℓ :=
  ⟨fun i hi => h 0 i (hw.1 i hi), fun r => h r.succ 0 (hw.2 r)⟩

theorem pairEl_mem_KSub (ℓ : Fin d) (i : Fin (k + 1)) {w : Amb d (k + 1)} (hw : w ∈ KSub ℓ) :
    wkAct (pairEl ℓ i) w ∈ KSub ℓ := by
  have hflip : ∀ c, wkAct (Wk.flip c) w ∈ KSub ℓ := fun c =>
    mem_KSub_of hw fun q i h => by rw [wkAct_flip, update_neg_apply]; split_ifs <;> simp [h]
  induction i using Fin.cases with
  | zero => exact hflip 0
  | succ r =>
    simp only [pairEl, Fin.cases_succ]
    split_ifs with h
    · exact hflip _
    · rw [wkAct_perm]
      refine ⟨fun i hi => ?_, fun r' => KSub_zero_coord hw _⟩
      show w ((Equiv.swap r.castSucc r.succ).symm 0) i = 0
      rw [Equiv.symm_swap]
      by_cases h0 : (r : ℕ) = 0
      · have hl : (ℓ : ℕ) = 0 := by tauto
        have hi0 : i = 0 := by
          rw [(castSucc_eq_zero_iff ℓ).2 hl] at hi; exact nonpos_iff_eq_zero.1 hi
        subst hi0
        exact KSub_zero_coord hw _
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h0 (by
          have := congrArg Fin.val e; simpa using this.symm)) (Fin.succ_ne_zero r).symm]
        exact hw.1 i hi

theorem pairEl_involutive (ℓ : Fin d) (i : Fin (k + 1)) (z : Amb d (k + 1)) :
    wkAct (pairEl ℓ i) (wkAct (pairEl ℓ i) z) = z := by
  have hflip : ∀ c (z : Amb d (k + 1)), wkAct (Wk.flip c) (wkAct (Wk.flip c) z) = z :=
    fun c z => by simp [wkAct_flip]
  induction i using Fin.cases with
  | zero => exact hflip 0 z
  | succ r =>
    simp only [pairEl, Fin.cases_succ]
    split_ifs
    · exact hflip _ z
    · rw [wkAct_perm, wkAct_perm]
      funext q; simp

theorem sepAmb_pairEl (ℓ : Fin d) (i : Fin (k + 1)) (z : Amb d (k + 1)) :
    sepAmb ℓ i (wkAct (pairEl ℓ i) z) = -sepAmb ℓ i z := by
  induction i using Fin.cases with
  | zero => simp [sepAmb, pairEl, coordK_apply, wkAct_flip]
  | succ r =>
    simp only [sepAmb, pairEl, Fin.cases_succ]
    split_ifs
    · simp [coordK_apply, wkAct_flip]
    · simp only [LinearMap.sub_apply, coordK_apply, wkAct_perm, Function.comp_apply,
        Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring

theorem cellSec_col_eq_zero {ℓ : Fin d} {g : Fin (k + 1) → ℝ} {c : Fin (k + 1)}
    (h : ∀ i, secV ℓ g c i = 0) : cellSec ℓ g c = 0 :=
  PiLp.ext fun i => h i

/-- The pairing element of a wall fixes the section on the wall. -/
theorem pairEl_cellSec (ℓ : Fin d) {i : Fin (k + 1)} {g : Fin (k + 1) → ℝ} (hg : g i = 0) :
    wkAct (pairEl ℓ i) (cellSec ℓ g) = cellSec ℓ g := by
  have hflip : ∀ c, cellSec ℓ g c = 0 → wkAct (Wk.flip c) (cellSec ℓ g) = cellSec ℓ g :=
    fun c h => by
      rw [wkAct_flip, h, neg_zero, ← h, Function.update_eq_self]
  induction i using Fin.cases with
  | zero =>
    refine hflip 0 (cellSec_col_eq_zero fun i => ?_)
    simp only [secV, frK_zero, hg, mul_zero]; split_ifs <;> simp
  | succ r =>
    simp only [pairEl, Fin.cases_succ]
    split_ifs with h
    · refine hflip _ (cellSec_col_eq_zero fun i => ?_)
      have hr : r.castSucc = 0 := Fin.ext (by simpa using h.1)
      rw [secV_succ, frK_succ, hr, frK_zero, eZero_of_ne h.2, hg]
      simp
    · rw [wkAct_perm]
      have hcol : cellSec ℓ g r.castSucc = cellSec ℓ g r.succ := PiLp.ext fun i => by
        rw [cellSec_apply, cellSec_apply, secV_succ, frK_succ, hg, add_zero, secV]
        have : ¬(r.castSucc = 0 ∧ i = ℓ.castSucc) ∨ (1 - eZero ℓ) * g 0 = 0 := by
          by_cases h0 : r.castSucc = 0
          · right
            have hl : (ℓ : ℕ) = 0 := by
              have : (r : ℕ) = 0 := by simpa [Fin.ext_iff] using h0
              tauto
            rw [eZero_of_eq hl]; ring
          · left; exact fun e => h0 e.1
        rcases this with h1 | h1
        · rw [ite_eq_right h1, add_zero]
        · split_ifs <;> simp [h1]
      funext q
      simp only [Function.comp_apply, Equiv.symm_swap]
      rcases eq_or_ne q r.castSucc with rfl | h1
      · rw [Equiv.swap_apply_left, hcol]
      · rcases eq_or_ne q r.succ with rfl | h2
        · rw [Equiv.swap_apply_right, hcol]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end TopComb.Hyperoctahedral
