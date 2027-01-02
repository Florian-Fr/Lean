import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Pentagon threshold: the three-dimensional stress form

Algebraic core of the step "the stress matrix is positive semidefinite" in the proof of
Proposition `prop:pentstress` of the manuscript (`SphericalRips.tex`, Section
`sec:pentagon`).  There the stress matrix is written `M = L K Lᵀ` with a symmetric `3 × 3`
matrix `K`, and the manuscript shows `det K > 0` from the cyclic order of the polar polygon and
then excludes signature `(1,2)`.

Here the polar-polygon orientation argument is replaced by an equivalent purely algebraic sign
computation with cross products.  The input is exactly the zero pattern of the stress matrix on
the non-tight odd cycle: vectors `ℓ_t ∈ ℝ³` (`t ∈ ℤ/m`, `m` odd, `m ≥ 5`) with
`⟪ℓ_s, K ℓ_t⟫ = 0` for cycle neighbours `s = t ± 1` and `> 0` otherwise.  We prove:

* `det_pos_of_oddCycle`: `det K > 0` (the manuscript's `det K > 0`);
* `nonneg_of_det_pos`: a symmetric `3 × 3` form with positive determinant and two
  `K`-orthogonal vectors of positive `K`-norm is positive semidefinite (the exclusion of
  signature `(1,2)`);
* `nonneg_of_oddCycle`: hence `K` is positive semidefinite.
-/

noncomputable section

open Matrix

namespace SphericalRips

/-- Vectors of `ℝ³` in coordinates. -/
abbrev V3 := Fin 3 → ℝ

section Three

/-- Triple product `[a, b, c] = a · (b × c)`. -/
def trip (a b c : V3) : ℝ := a ⬝ᵥ (b ⨯₃ c)

theorem trip_smul (x y z : ℝ) (u v w : V3) :
    trip (x • u) (y • v) (z • w) = x * y * z * trip u v w := by
  simp only [trip, cross_apply, dotProduct, Fin.sum_univ_three]; simp; ring

/-- `[a×b, b×c, c×d] = [a,b,c] · [b,c,d]`. -/
theorem trip_cross_chain (a b c d : V3) :
    trip (a ⨯₃ b) (b ⨯₃ c) (c ⨯₃ d) = trip a b c * trip b c d := by
  simp only [trip, cross_apply, dotProduct, Fin.sum_univ_three]; simp; ring

theorem trip_mulVec (K : Matrix (Fin 3) (Fin 3) ℝ) (a b c : V3) :
    trip (K *ᵥ a) (K *ᵥ b) (K *ᵥ c) = K.det * trip a b c := by
  rw [det_fin_three]
  simp only [trip, cross_apply, dotProduct, mulVec, Fin.sum_univ_three]; simp; ring

theorem trip_cycle (a b c : V3) : trip a b c = trip b c a := triple_product_permutation a b c

theorem cross_zero' (a : V3) : a ⨯₃ (0 : V3) = 0 := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- The identity `(n·n) r = (r·n) n + (r·b)(n×a) - (r·a)(n×b)` for `n = a × b`. -/
theorem smul_eq_of_cross (r a b : V3) :
    ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) • r = (r ⬝ᵥ (a ⨯₃ b)) • (a ⨯₃ b)
      + (r ⬝ᵥ b) • ((a ⨯₃ b) ⨯₃ a) - (r ⬝ᵥ a) • ((a ⨯₃ b) ⨯₃ b) := by
  ext i; fin_cases i <;> (simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring)

/-- A vector orthogonal to `a` and `b` is a multiple of `a × b` when `a × b ≠ 0`. -/
theorem eq_smul_cross {r a b : V3} (ha : r ⬝ᵥ a = 0) (hb : r ⬝ᵥ b = 0) (hn : a ⨯₃ b ≠ 0) :
    r = ((r ⬝ᵥ (a ⨯₃ b)) / ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))) • (a ⨯₃ b) := by
  have hnn : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0 := fun h => hn (dotProduct_self_eq_zero.mp h)
  have key := smul_eq_of_cross r a b
  rw [ha, hb, zero_smul, zero_smul, add_zero, sub_zero] at key
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← key, smul_smul, inv_mul_cancel₀ hnn, one_smul]

/-- `w × (a × b) = (w·b) a - (a·w) b`. -/
theorem cross_cross_right (w a b : V3) : w ⨯₃ (a ⨯₃ b) = (w ⬝ᵥ b) • a - (a ⬝ᵥ w) • b :=
  cross_cross_eq_smul_sub_smul' w a b

variable {K : Matrix (Fin 3) (Fin 3) ℝ}

theorem dot_mulVec_symm (hK : Kᵀ = K) (u v : V3) : u ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hK, dotProduct_comm]

/-- **Signature `(1,2)` exclusion.**  A symmetric `3 × 3` matrix with positive determinant and
two `K`-orthogonal vectors of positive `K`-norm is positive semidefinite. -/
theorem nonneg_of_det_pos (hK : Kᵀ = K) (hdet : 0 < K.det) {u v : V3}
    (hu : 0 < u ⬝ᵥ (K *ᵥ u)) (hv : 0 < v ⬝ᵥ (K *ᵥ v)) (huv : u ⬝ᵥ (K *ᵥ v) = 0) :
    ∀ z : V3, 0 ≤ z ⬝ᵥ (K *ᵥ z) := by
  set a := K *ᵥ u with ha
  set b := K *ᵥ v with hb
  set w := a ⨯₃ b with hw
  have hvu : v ⬝ᵥ a = 0 := by rw [ha, ← dot_mulVec_symm hK]; exact huv
  have hinj : ∀ y : V3, K *ᵥ y = 0 → y = 0 := fun y hy => eq_zero_of_mulVec_eq_zero hdet.ne' hy
  -- `w ≠ 0`
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 := cross_cross_right a a b
    rw [← hw, h0, cross_zero'] at h1
    -- `(a·b) a = (a·a) b`
    have h2 : K *ᵥ ((a ⬝ᵥ a) • v - (a ⬝ᵥ b) • u) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, ← ha, ← hb]
      rw [eq_comm, sub_eq_zero] at h1; rw [h1, sub_self]
    have h3 := hinj _ h2
    rw [sub_eq_zero] at h3
    have h4 : (a ⬝ᵥ a) * (v ⬝ᵥ a) = (a ⬝ᵥ b) * (u ⬝ᵥ a) := by
      rw [← smul_eq_mul, ← smul_dotProduct, h3, smul_dotProduct, smul_eq_mul]
    rw [hvu, mul_zero] at h4
    have hab : a ⬝ᵥ b = 0 := by
      rcases mul_eq_zero.mp h4.symm with h | h
      · exact h
      · exact absurd h hu.ne'
    rw [hab, zero_smul] at h3
    have haa : a ⬝ᵥ a ≠ 0 := by
      intro h; have : a = 0 := dotProduct_self_eq_zero.mp h
      rw [this, dotProduct_zero] at hu; exact lt_irrefl _ hu
    have : v = 0 := by
      rcases smul_eq_zero.mp h3 with h | h
      · exact absurd h haa
      · exact h
    rw [this, zero_dotProduct] at hv; exact lt_irrefl _ hv
  have huw : u ⬝ᵥ (K *ᵥ w) = 0 := by
    rw [dot_mulVec_symm hK, dotProduct_comm, ← ha, hw]; exact dot_self_cross a b
  have hvw : v ⬝ᵥ (K *ᵥ w) = 0 := by
    rw [dot_mulVec_symm hK, dotProduct_comm, ← hb, hw]; exact dot_cross_self a b
  set B : Matrix (Fin 3) (Fin 3) ℝ := ![u, v, w] with hB
  have hvec : ∀ c : V3, c ᵥ* B = c 0 • u + c 1 • v + c 2 • w := by
    intro c; ext j; simp [hB, vecMul, dotProduct, Fin.sum_univ_three]
  have hBdet : B.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := exists_vecMul_eq_zero_iff.mpr h0
    rw [hvec] at hc
    have e1 := congrArg (fun y => y ⬝ᵥ a) hc
    have e2 := congrArg (fun y => y ⬝ᵥ b) hc
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at e1 e2
    have hwa : w ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact dot_self_cross a b
    have hwb : w ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self a b
    have hub : u ⬝ᵥ b = 0 := huv
    rw [hvu, hwa] at e1; rw [hub, hwb] at e2
    have c0 : c 0 = 0 := by
      have : c 0 * (u ⬝ᵥ a) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hu.ne'
    have c1 : c 1 = 0 := by
      have : c 1 * (v ⬝ᵥ b) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hv.ne'
    rw [c0, c1, zero_smul, zero_smul, zero_add, zero_add] at hc
    have c2 : c 2 = 0 := by
      rcases smul_eq_zero.mp hc with h | h
      · exact h
      · exact absurd h hw0
    apply hc0; ext i; fin_cases i <;> simp [c0, c1, c2]
  have huv' : u ⬝ᵥ (K *ᵥ v) = 0 := huv
  set D := B * K * Bᵀ with hD
  have hDij : ∀ i j, D i j = B i ⬝ᵥ (K *ᵥ B j) := by
    intro i j; rw [hD, mul_mul_apply, transpose_transpose]
  have hDdiag : D = !![u ⬝ᵥ (K *ᵥ u), 0, 0; 0, v ⬝ᵥ (K *ᵥ v), 0; 0, 0, w ⬝ᵥ (K *ᵥ w)] := by
    ext i j
    rw [hDij]
    fin_cases i <;> fin_cases j <;> simp [hB, huv', huw, hvw, dot_mulVec_symm hK v u,
      dot_mulVec_symm hK w u, dot_mulVec_symm hK w v]
  set p1 := u ⬝ᵥ (K *ᵥ u)
  set p2 := v ⬝ᵥ (K *ᵥ v)
  set p3 := w ⬝ᵥ (K *ᵥ w)
  have hdetD : p1 * p2 * p3 = B.det * K.det * B.det := by
    have e1 : D.det = p1 * p2 * p3 := by rw [hDdiag, det_fin_three]; simp
    rw [← e1, hD, det_mul, det_mul, det_transpose]
  have hw3 : 0 < p3 := by
    have hpos : 0 < B.det * K.det * B.det := by
      have := mul_pos (mul_self_pos.mpr hBdet) hdet; nlinarith
    rw [← hdetD] at hpos
    exact pos_of_mul_pos_right hpos (mul_pos hu hv).le
  intro z
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  set c := z ᵥ* B⁻¹ with hc
  have hz : z = Bᵀ *ᵥ c := by
    rw [mulVec_transpose, hc, vecMul_vecMul, nonsing_inv_mul B hunit, vecMul_one]
  have hq : z ⬝ᵥ (K *ᵥ z) = c ⬝ᵥ (D *ᵥ c) := by
    rw [hz, hD, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c B, mulVec_transpose]
  have hform : c ⬝ᵥ (D *ᵥ c) = p1 * c 0 ^ 2 + p2 * c 1 ^ 2 + p3 * c 2 ^ 2 := by
    rw [hDdiag]; simp [mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [hq, hform]
  have := mul_nonneg hu.le (sq_nonneg (c 0)); have := mul_nonneg hv.le (sq_nonneg (c 1))
  have := mul_nonneg hw3.le (sq_nonneg (c 2))
  linarith

end Three

section OddCycle

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem zmod_natCast_ne_zero (hm5 : 5 ≤ m) {k : ℕ} (hk0 : 0 < k) (hk : k < 5) :
    (k : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd hk0 h; omega

omit [NeZero m] in
theorem zmod_two_mul_half (hm : Odd m) : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
  obtain ⟨k, hk⟩ := hm
  have : (m + 1) / 2 = k + 1 := by omega
  rw [this]
  have hm0 : ((2 * k + 1 : ℕ) : ZMod m) = 0 := by rw [← hk]; exact ZMod.natCast_self m
  push_cast at hm0 ⊢
  linear_combination hm0

variable {K : Matrix (Fin 3) (Fin 3) ℝ}

/-- **`det K > 0`** (Proposition `prop:pentstress`, step "the stress matrix is positive
semidefinite").  Let `m ≥ 5` be odd and let `ℓ : ℤ/m → ℝ³` satisfy `⟪ℓ_{t+1}, K ℓ_t⟫ = 0` and
`⟪ℓ_s, K ℓ_t⟫ > 0` whenever `s, t` are not cycle neighbours. -/
theorem det_pos_of_oddCycle (hm : Odd m) (hm5 : 5 ≤ m) (hK : Kᵀ = K) (ℓ : ZMod m → V3)
    (hadj : ∀ t, ℓ (t + 1) ⬝ᵥ (K *ᵥ ℓ t) = 0)
    (hpos : ∀ s t, s ≠ t + 1 → t ≠ s + 1 → 0 < ℓ s ⬝ᵥ (K *ᵥ ℓ t)) : 0 < K.det := by
  have h1 : (1 : ZMod m) ≠ 0 := by
    have := zmod_natCast_ne_zero (m := m) hm5 (k := 1) (by omega) (by omega); exact_mod_cast this
  have h2 : (2 : ZMod m) ≠ 0 := by
    have := zmod_natCast_ne_zero (m := m) hm5 (k := 2) (by omega) (by omega); exact_mod_cast this
  have h4 : (4 : ZMod m) ≠ 0 := by
    have := zmod_natCast_ne_zero (m := m) hm5 (k := 4) (by omega) (by omega); exact_mod_cast this
  have ne1 : ∀ a b : ZMod m, a - b = 1 → a ≠ b := fun a b h hab => h1 (by rw [← h, hab, sub_self])
  have ne2 : ∀ a b : ZMod m, a - b = 2 → a ≠ b := fun a b h hab => h2 (by rw [← h, hab, sub_self])
  have ne4 : ∀ a b : ZMod m, a - b = 4 → a ≠ b := fun a b h hab => h4 (by rw [← h, hab, sub_self])
  set r : ZMod m → V3 := fun t => K *ᵥ ℓ t with hr
  set n : ZMod m → V3 := fun t => ℓ (t - 1) ⨯₃ ℓ (t + 1) with hn
  have hadjL : ∀ t, ℓ (t - 1) ⬝ᵥ r t = 0 := by
    intro t; have := hadj (t - 1); rw [sub_add_cancel, dot_mulVec_symm hK] at this; exact this
  have hadjR : ∀ t, ℓ (t + 1) ⬝ᵥ r t = 0 := hadj
  have hdiag : ∀ t, 0 < ℓ t ⬝ᵥ r t := fun t =>
    hpos t t (ne1 _ _ (by ring)).symm (ne1 _ _ (by ring)).symm
  have hℓ0 : ∀ t, ℓ t ≠ 0 := by
    intro t h; have := hdiag t; rw [h, zero_dotProduct] at this; exact lt_irrefl _ this
  -- `n t ≠ 0`
  have hn0 : ∀ t, n t ≠ 0 := by
    intro t h0
    have e := cross_cross_right (r (t + 2)) (ℓ (t - 1)) (ℓ (t + 1))
    have hz : r (t + 2) ⬝ᵥ ℓ (t + 1) = 0 := by
      rw [dotProduct_comm]; have := hadjL (t + 2); rwa [show t + 2 - 1 = t + 1 by ring] at this
    rw [show ℓ (t - 1) ⨯₃ ℓ (t + 1) = n t from rfl, h0, cross_zero', hz, zero_smul, zero_sub,
      eq_comm, neg_eq_zero] at e
    have hp := hpos (t - 1) (t + 2) (ne4 _ _ (by ring)).symm (ne2 _ _ (by ring))
    rcases smul_eq_zero.mp e with h | h
    · exact absurd h hp.ne'
    · exact hℓ0 _ h
  set lam : ZMod m → ℝ := fun t => (r t ⬝ᵥ n t) / (n t ⬝ᵥ n t) with hlam
  have hrl : ∀ t, r t = lam t • n t := by
    intro t
    have hA : r t ⬝ᵥ ℓ (t - 1) = 0 := by rw [dotProduct_comm]; exact hadjL t
    have hB : r t ⬝ᵥ ℓ (t + 1) = 0 := by rw [dotProduct_comm]; exact hadjR t
    exact eq_smul_cross hA hB (hn0 t)
  have hsign : ∀ s t, s ≠ t + 1 → t ≠ s + 1 → 0 < lam t * (ℓ s ⬝ᵥ n t) := by
    intro s t hst hts
    have := hpos s t hst hts
    rwa [show K *ᵥ ℓ t = r t from rfl, hrl t, dotProduct_smul, smul_eq_mul] at this
  have hlam0 : ∀ t, lam t ≠ 0 := by
    intro t h; have := hsign t t (ne1 _ _ (by ring)).symm (ne1 _ _ (by ring)).symm
    rw [h, zero_mul] at this; exact lt_irrefl _ this
  -- sign propagation `λ_t λ_{t+2} > 0`
  have hstep : ∀ t, 0 < lam t * lam (t + 2) := by
    intro t
    have hA := hsign (t + 3) t (ne2 _ _ (by ring)) (ne4 _ _ (by ring)).symm
    have hB := hsign (t - 1) (t + 2) (ne4 _ _ (by ring)).symm (ne2 _ _ (by ring))
    have hΔ : ℓ (t - 1) ⬝ᵥ n (t + 2) = ℓ (t + 3) ⬝ᵥ n t := by
      simp only [hn, show t + 2 - 1 = t + 1 by ring, show t + 2 + 1 = t + 3 by ring]
      exact (triple_product_permutation _ _ _).trans (triple_product_permutation _ _ _)
    rw [hΔ] at hB
    nlinarith [sq_nonneg (ℓ (t + 3) ⬝ᵥ n t), mul_pos hA hB]
  have hall2 : ∀ k : ℕ, 0 < lam 0 * lam (2 * (k : ZMod m)) := by
    intro k; induction k with
    | zero => simp only [Nat.cast_zero, mul_zero]; exact mul_self_pos.mpr (hlam0 0)
    | succ k ih =>
      have := hstep (2 * (k : ZMod m))
      rw [show 2 * ((k + 1 : ℕ) : ZMod m) = 2 * (k : ZMod m) + 2 by push_cast; ring]
      have hsq := mul_self_pos.mpr (hlam0 (2 * (k : ZMod m)))
      nlinarith [mul_pos ih this]
  have hall : ∀ t, 0 < lam 0 * lam t := by
    intro t
    have ht : t = 2 * (((t * (((m + 1) / 2 : ℕ) : ZMod m)).val : ℕ) : ZMod m) := by
      rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm 2 t, mul_assoc, zmod_two_mul_half hm,
        mul_one]
    rw [ht]; exact hall2 _
  have h34 : 0 < lam 3 * lam 4 := by
    have a3 := hall 3; have a4 := hall 4
    have hsq := mul_self_pos.mpr (hlam0 0)
    nlinarith [mul_pos a3 a4]
  -- the determinant identity
  have hdet1 : trip (r 0) (r 2) (r 4) = K.det * trip (ℓ 0) (ℓ 2) (ℓ 4) := trip_mulVec K _ _ _
  rw [hrl 0, hrl 2, hrl 4, trip_smul] at hdet1
  have hchain : trip (n 0) (n 2) (n 4) = (ℓ 3 ⬝ᵥ n 0) * (ℓ 5 ⬝ᵥ n 2) := by
    simp only [hn, show (0 : ZMod m) + 1 = 1 by ring, show (2 : ZMod m) - 1 = 1 by ring,
      show (2 : ZMod m) + 1 = 3 by ring, show (4 : ZMod m) - 1 = 3 by ring,
      show (4 : ZMod m) + 1 = 5 by ring]
    rw [trip_cross_chain, trip_cycle (ℓ (0 - 1)), trip_cycle (ℓ 1), trip_cycle (ℓ 1) (ℓ 3),
      trip_cycle (ℓ 3) (ℓ 5)]
    rfl
  have hX : trip (ℓ 0) (ℓ 2) (ℓ 4) = ℓ 0 ⬝ᵥ n 3 := by
    simp only [hn, show (3 : ZMod m) - 1 = 2 by ring, show (3 : ZMod m) + 1 = 4 by ring]; rfl
  rw [hchain, hX] at hdet1
  have sX := hsign 0 3 (ne4 _ _ (by ring)).symm (ne2 _ _ (by ring))
  have sY := hsign 3 0 (ne2 _ _ (by ring)) (ne4 _ _ (by ring)).symm
  have sZ := hsign 5 2 (ne2 _ _ (by ring)) (ne4 _ _ (by ring)).symm
  have key : K.det * (lam 3 * (ℓ 0 ⬝ᵥ n 3))
      = (lam 3 * lam 4) * ((lam 0 * (ℓ 3 ⬝ᵥ n 0)) * (lam 2 * (ℓ 5 ⬝ᵥ n 2))) := by
    linear_combination (lam 3) * hdet1.symm
  have hR : 0 < (lam 3 * lam 4) * ((lam 0 * (ℓ 3 ⬝ᵥ n 0)) * (lam 2 * (ℓ 5 ⬝ᵥ n 2))) :=
    mul_pos h34 (mul_pos sY sZ)
  rw [← key] at hR
  exact pos_of_mul_pos_left hR sX.le

/-- **The stress form on the odd cycle is positive semidefinite.** -/
theorem nonneg_of_oddCycle (hm : Odd m) (hm5 : 5 ≤ m) (hK : Kᵀ = K) (ℓ : ZMod m → V3)
    (hadj : ∀ t, ℓ (t + 1) ⬝ᵥ (K *ᵥ ℓ t) = 0)
    (hpos : ∀ s t, s ≠ t + 1 → t ≠ s + 1 → 0 < ℓ s ⬝ᵥ (K *ᵥ ℓ t)) :
    ∀ z : V3, 0 ≤ z ⬝ᵥ (K *ᵥ z) := by
  have h1 : (1 : ZMod m) ≠ 0 := by
    have := zmod_natCast_ne_zero (m := m) hm5 (k := 1) (by omega) (by omega); exact_mod_cast this
  have hne : ∀ t : ZMod m, t ≠ t + 1 := fun t h => h1 (by linear_combination -h)
  have hdet := det_pos_of_oddCycle hm hm5 hK ℓ hadj hpos
  refine nonneg_of_det_pos hK hdet (hpos 0 0 (hne 0) (hne 0)) (hpos 1 1 (hne 1) (hne 1)) ?_
  have := hadj 0; rw [zero_add, dot_mulVec_symm hK] at this; exact this

end OddCycle

end SphericalRips
