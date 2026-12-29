module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.ConvexPosition.DenseSets
import Mathlib.Data.Nat.Log
import TopComb.ConvexPosition.ConvexPolygons
import TopComb.ConvexPosition.LatticePolygons
import TopComb.ConvexPosition.SignedAreas

/-!
# Dense sets with small convex independent subsets

For every `n` there are `n` points in the plane, no three on a line, that form an `8`-dense set,
such that every convex independent subset has at most `C n^(1/3)` points. This shows that the lower
bound in `TopComb.ConvexPosition.IsDenseSet.exists_convexIndependent` is optimal up to the constant.

The points are taken from an `m × m` square of the perturbed integer lattice of
`TopComb.ConvexPosition.latticePoint`. Consider the lattice points `Z` that belong to a convex
independent subset, in their cyclic order, and for every point the step to its successor. The steps
that are positive multiples of the same vector `v` with coprime coordinates start on one line, and
the corresponding perturbed points form a cup or a cap. So if this part of the boundary has the
length `L v` in terms of `v`, then there are at most `8 √(L v)` such steps. The parts of the
boundary have the total length at most `4 m`, that is, `∑ L v (|v₁| + |v₂|) ≤ 4 m`. As there are
only `O(P²)` vectors `v` with `|v₁| + |v₂| ≤ P`, it follows that there are `O(m / P + P²)` steps,
and one takes `P` of the order `m^(1/3)`.

## Main results

* `TopComb.ConvexPosition.exists_isDenseSet_forall_card_le`: **Valtr's construction**.

## References

* P. Valtr, *Convex independent sets and 7-holes in restricted planar point sets*, Discrete Comput.
  Geom. 7 (1992), 135–152.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The steps in one direction -/

private theorem two_mul_log_add_four_le {L : ℕ} (hL : 1 ≤ L) :
    ((2 * (Nat.log 2 L + 1) + 2 : ℕ) : ℝ) ≤ 8 * √L := by
  have h1 (j : ℕ) : (j + 2) ^ 2 ≤ 16 * 2 ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ 2]
      rcases Nat.lt_or_ge j 1 with hj | hj
      · interval_cases j
        norm_num
      · nlinarith
  have h2 := (h1 (Nat.log 2 L)).trans (Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 (by omega)))
  have h3 : ((Nat.log 2 L : ℝ) + 2) ^ 2 ≤ 16 * L := by exact_mod_cast h2
  have h4 : (Nat.log 2 L : ℝ) + 2 ≤ 4 * √L := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  push_cast
  linarith

/-- The number of the lattice points of a convex independent set. The hypothesis says that every
point has a successor. -/
private theorem card_le_of_successor {m P : ℕ} (hm : 1 ≤ m) (hP : 1 ≤ P) (hPm : m ≤ 8 * P ^ 3)
    {ε : ℝ} (hε : 0 < ε) (hεm : ε * (1000 * m) ≤ 1) {Z : Finset (ℤ × ℤ)}
    (hZ : Z ⊆ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
    (hsucc : ∀ z ∈ Z, ∃ z' ∈ Z, z' ≠ z ∧ ∀ x ∈ Z, x ≠ z → x ≠ z' →
      0 < signedArea (latticePoint ε m z) (latticePoint ε m z') (latticePoint ε m x)) :
    (#Z : ℝ) ≤ 328 * P ^ 2 := by
  classical
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε' : ε ≤ 1 / 32 := by nlinarith
  -- the successor and the direction of the step
  have hstep : ∀ z ∈ Z, ∃ (z' v : ℤ × ℤ) (k : ℕ), z' ∈ Z ∧ IsCoprime v.1 v.2 ∧ 0 < k ∧
      z' = z + (k * v.1, k * v.2) ∧ (∀ x ∈ Z, 0 ≤ latticeDet v (x - z)) ∧
      ∀ x ∈ Z, x ≠ z → x ≠ z' →
        0 < signedArea (latticePoint ε m z) (latticePoint ε m z') (latticePoint ε m x) := by
    intro z hz
    obtain ⟨z', hz', hne, h⟩ := hsucc z hz
    obtain ⟨v, k, hv, hk, h1, h2⟩ := exists_isCoprime_mul (sub_ne_zero.2 hne)
    refine ⟨z', v, k, hz', hv, hk, ?_, fun x hx => ?_, h⟩
    · rw [Prod.fst_sub] at h1
      rw [Prod.snd_sub] at h2
      exact Prod.ext (by rw [Prod.fst_add]; linarith) (by rw [Prod.snd_add]; linarith)
    · have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      refine nonneg_of_mul_nonneg_right (a := (k : ℤ)) ?_ hk'
      have h3 : (k : ℤ) * latticeDet v (x - z) = latticeDet (z' - z) (x - z) := by
        simp only [latticeDet]
        rw [h1, h2]
        ring
      rw [h3]
      by_cases h4 : x = z
      · simp [h4, latticeDet]
      by_cases h5 : x = z'
      · rw [h5]
        simp only [latticeDet]
        linarith
      have h6 := h x hx h4 h5
      have h7 := (abs_lt.1 (abs_signedArea_latticePoint_sub_lt hm hε.le hεm m (hZ hz) (hZ hz')
        (hZ hx))).2
      have h8 : (-1 : ℝ) < latticeDet (z' - z) (x - z) := by linarith
      have h9 : -1 < latticeDet (z' - z) (x - z) := by exact_mod_cast h8
      omega
  choose! σ dir k hσ hdir hk hσk hdet harea using hstep
  -- the steps in one direction
  have hclass : ∀ v ∈ Z.image dir, ∃ (A : ℤ × ℤ) (L : ℕ), A ∈ Z ∧ 1 ≤ L ∧
      A + (L * v.1, L * v.2) ∈ Z ∧ (∀ x ∈ Z, 0 ≤ latticeDet v (x - A)) ∧
      (#{z ∈ Z | dir z = v} : ℝ) ≤ 8 * √L := by
    intro v hv
    obtain ⟨z₀, hz₀, hz₀v⟩ := mem_image.1 hv
    have hcop : IsCoprime v.1 v.2 := hz₀v ▸ hdir z₀ hz₀
    set S := {z ∈ Z | dir z = v} with hS
    have hSZ {z} (hz : z ∈ S) : z ∈ Z := (mem_filter.1 hz).1
    have hSv {z} (hz : z ∈ S) : dir z = v := (mem_filter.1 hz).2
    have hz₀S : z₀ ∈ S := mem_filter.2 ⟨hz₀, hz₀v⟩
    let p : ℤ → ℤ × ℤ := fun t => (z₀.1 + t * v.1, z₀.2 + t * v.2)
    have hline : ∀ z ∈ S, ∃ t : ℤ, z = p t := by
      intro z hz
      have h1 := hdet z₀ hz₀ z (hSZ hz)
      have h2 := hdet z (hSZ hz) z₀ hz₀
      rw [hz₀v] at h1
      rw [hSv hz] at h2
      obtain ⟨t, h3, h4⟩ := exists_eq_mul_of_latticeDet_eq_zero (u := z - z₀) hcop (by
        simp only [latticeDet, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
        linarith)
      rw [Prod.fst_sub] at h3
      rw [Prod.snd_sub] at h4
      exact ⟨t, Prod.ext (by simp only [p]; linarith) (by simp only [p]; linarith)⟩
    choose! τ hτ using hline
    have hinj : Set.InjOn τ S := fun x hx y hy hxy => by rw [hτ x hx, hτ y hy, hxy]
    have hσp {z} (hz : z ∈ S) : σ z = p (τ z + k z) := by
      rw [hσk z (hSZ hz), hSv hz]
      have h1 := Prod.ext_iff.1 (hτ z hz)
      simp only [p] at h1 ⊢
      exact Prod.ext (by rw [Prod.fst_add]; linarith [h1.1])
        (by rw [Prod.snd_add]; linarith [h1.2])
    obtain ⟨a, ha, hamin⟩ := S.exists_min_image τ ⟨z₀, hz₀S⟩
    obtain ⟨b, hb, hbmax⟩ := S.exists_max_image τ ⟨z₀, hz₀S⟩
    have hab := hamin b hb
    have hkb : 0 < k b := hk b (hSZ hb)
    obtain ⟨L, hL⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ τ b + k b - τ a)
    have hL1 : 1 ≤ L := by omega
    refine ⟨a, L, hSZ ha, hL1, ?_, fun x hx => ?_, ?_⟩
    · have h1 : a + ((L : ℤ) * v.1, (L : ℤ) * v.2) = σ b := by
        rw [hσp hb]
        have h1 := Prod.ext_iff.1 (hτ a ha)
        have h2 : (L : ℤ) = τ b + k b - τ a := hL.symm
        rw [h2]
        simp only [p] at h1 ⊢
        exact Prod.ext (by rw [Prod.fst_add]; linarith [h1.1])
          (by rw [Prod.snd_add]; linarith [h1.2])
      rw [h1]
      exact hσ b (hSZ hb)
    · have h1 := hdet a (hSZ ha) x hx
      rwa [hSv ha] at h1
    · rw [← card_image_of_injOn hinj]
      refine le_trans (Nat.cast_le.2 ?_) (two_mul_log_add_four_le hL1)
      -- the orientation in terms of a dyadic perturbation
      obtain ⟨F, c, hc, hF, hFarea⟩ : ∃ (F : ℤ → ℝ) (c : ℝ), 0 < c ∧
          IsDyadicPerturbation ε m F ∧ ∀ r s t : ℤ, signedArea (latticePoint ε m (p r))
            (latticePoint ε m (p s)) (latticePoint ε m (p t)) =
              c * ((F t - F s) * (s - r) - (F s - F r) * (t - s)) := by
        have h1 := isDyadicPerturbation_latticeHeight hε.le hε' m z₀ v hcop
        rcases lt_or_gt_of_ne (mul_sqrt_two_sub_ne_zero hcop) with h2 | h2
        · refine ⟨_, -(v.1 * √2 - v.2), neg_pos.2 h2, h1.neg, fun r s t => ?_⟩
          simp only [p]
          rw [signedArea_latticePoint_line]
          ring
        · refine ⟨_, v.1 * √2 - v.2, h2, h1, fun r s t => ?_⟩
          simp only [p]
          rw [signedArea_latticePoint_line]
      have hpQ {z} (hz : z ∈ S) : p (τ z) ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m := by
        rw [← hτ z hz]
        exact hZ (hSZ hz)
      refine hF.card_le hε hε' ?_ ?_ ?_
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ x hx rfl _ y hy rfl
        have h1 := hamin x hx
        have h2 := hbmax y hy
        have h3 : (L : ℤ) < 2 ^ (Nat.log 2 L + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two L
        omega
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ x hx rfl _ y hy rfl
        have h1 : τ y - τ x < m := sub_lt_of_mem_square hcop (hpQ hx) (hpQ hy)
        have h2 : (τ y : ℝ) - τ x ≤ m := by exact_mod_cast h1.le
        nlinarith
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ x hx rfl _ y hy rfl _ z hz rfl hxy hyz
        have hky : 0 < k y := hk y (hSZ hy)
        have hky' : (0 : ℝ) < k y := by exact_mod_cast hky
        have hxy' : (0 : ℝ) < τ y - τ x := sub_pos.2 (by exact_mod_cast hxy)
        have hyz' : (0 : ℝ) < τ z - τ y := sub_pos.2 (by exact_mod_cast hyz)
        -- all other points lie to the left of the step from `y`
        have h1 {t : ℤ × ℤ} (ht : t ∈ S) (h2 : τ t ≠ τ y) (h3 : τ t ≠ τ y + k y) :
            0 < k y * (F (τ t) - F (τ y)) -
              (F (τ y + k y) - F (τ y)) * ((τ t : ℝ) - τ y) := by
          have h4 := harea y (hSZ hy) t (hSZ ht) (fun h => h2 (by rw [h])) fun h => by
            rw [hσp hy, hτ t ht] at h
            simp only [p, Prod.mk.injEq, add_right_inj] at h
            have h5 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
              by_contra! h
              rw [h.1, h.2] at hcop
              exact not_isCoprime_zero_zero hcop
            rcases h5 with h5 | h5
            · exact h3 (mul_right_cancel₀ h5 h.1)
            · exact h3 (mul_right_cancel₀ h5 h.2)
          have h6 := hFarea (τ y) (τ y + k y) (τ t)
          rw [← hτ y hy, ← hτ t ht, ← hσp hy] at h6
          rw [h6] at h4
          have h5 := pos_of_mul_pos_right h4 hc.le
          push_cast at h5
          linarith
        have h2 := h1 hx hxy.ne (by omega)
        have h3 : 0 ≤ k y * (F (τ z) - F (τ y)) -
            (F (τ y + k y) - F (τ y)) * ((τ z : ℝ) - τ y) := by
          by_cases h4 : τ z = τ y + k y
          · rw [h4]
            push_cast
            linarith
          · exact (h1 hz hyz.ne' h4).le
        have h4 := add_pos_of_pos_of_nonneg (mul_pos h2 hyz') (mul_nonneg h3 hxy'.le)
        have h5 : 0 < k y * ((F (τ z) - F (τ y)) * ((τ y : ℝ) - τ x) -
            (F (τ y) - F (τ x)) * ((τ z : ℝ) - τ y)) := by linarith
        exact sub_pos.1 (pos_of_mul_pos_right h5 hky'.le)
  choose! A L hA hL hAL hAdet hcard using hclass
  have hsides : LatticeSides m (Z.image dir) A L :=
    ⟨fun v hv => by
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
        exact hdir z hz, hL, fun v hv => hZ (hA v hv), fun v hv => hZ (hAL v hv),
      fun v hv v' hv' => hAdet v hv _ (hA v' hv'), fun v hv v' hv' => hAdet v hv _ (hAL v' hv')⟩
  calc (#Z : ℝ) = ∑ v ∈ Z.image dir, (#{z ∈ Z | dir z = v} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image dir Z
    _ ≤ ∑ v ∈ Z.image dir, 8 * √(L v) := sum_le_sum hcard
    _ = 8 * ∑ v ∈ Z.image dir, √(L v) := by rw [mul_sum]
    _ ≤ 8 * (41 * P ^ 2) := by
        gcongr
        exact hsides.sum_sqrt_le hP hPm
    _ = 328 * P ^ 2 := by ring

/-! ### The construction -/

/-- The distances of the perturbed lattice points in a square. -/
private theorem dist_latticePoint {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hεm : ε * (1000 * m) ≤ 1) {x y : ℤ × ℤ} (hx : x ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m)
    (hy : y ∈ Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) :
    dist (latticePoint ε m x) (latticePoint ε m y) ≤ 2 * m ∧
      (x ≠ y → 1 / 2 ≤ dist (latticePoint ε m x) (latticePoint ε m y)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hε' : ε ≤ 1 / 1000 := by nlinarith
  have h1 := latticeHeight_mem hε (by linarith) m x
  have h2 := latticeHeight_mem hε (by linarith) m y
  set d := latticeHeight ε m x - latticeHeight ε m y with hd
  have hd1 : |d| ≤ 1 / 250 := abs_le.2 ⟨by linarith, by linarith⟩
  have hs : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hd2 : |√2 * d| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    nlinarith [abs_nonneg d]
  have hdist : dist (latticePoint ε m x) (latticePoint ε m y) ^ 2 =
      (((x.1 - y.1 : ℤ) : ℝ) + d) ^ 2 + (((x.2 - y.2 : ℤ) : ℝ) + √2 * d) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    simp only [latticePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hd]
    push_cast
    ring
  rw [mem_product, mem_Ico, mem_Ico] at hx hy
  have hd1' := abs_le.1 hd1
  have hd2' := abs_le.1 hd2
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h3 (a b c d : ℤ) (e : ℝ) (h4 : 0 ≤ a ∧ a < c) (h5 : 0 ≤ b ∧ b < c) (hcd : c = d)
        (he : -(1 / 100) ≤ e ∧ e ≤ 1 / 100) : (((a - b : ℤ) : ℝ) + e) ^ 2 ≤ (d : ℝ) ^ 2 := by
      have h6 : ((a - b : ℤ) : ℝ) ≤ d - 1 := by exact_mod_cast (by omega : a - b ≤ d - 1)
      have h7 : -((d : ℝ) - 1) ≤ ((a - b : ℤ) : ℝ) := by
        exact_mod_cast (by omega : -(d - 1) ≤ a - b)
      exact sq_le_sq' (by linarith [he.1]) (by linarith [he.2])
    have h4 := h3 x.1 y.1 m m d hx.1 hy.1 rfl ⟨by linarith, by linarith⟩
    have h5 := h3 x.2 y.2 m m (√2 * d) hx.2 hy.2 rfl hd2'
    rw [Int.cast_natCast] at h4 h5
    rw [hdist]
    nlinarith
  · intro hxy
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [hdist]
    have h3 (a : ℤ) (e : ℝ) (ha : a ≠ 0) (he : -(1 / 100) ≤ e ∧ e ≤ 1 / 100) :
        (1 / 2) ^ 2 ≤ ((a : ℝ) + e) ^ 2 := by
      rcases lt_or_gt_of_ne ha with h4 | h4
      · have h5 : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
        nlinarith [he.1, he.2]
      · have h5 : (1 : ℝ) ≤ a := by exact_mod_cast h4
        nlinarith [he.1, he.2]
    by_cases h4 : x.1 = y.1
    · have h5 : x.2 - y.2 ≠ 0 := fun h => hxy (Prod.ext h4 (sub_eq_zero.1 h))
      have h6 := h3 _ (√2 * d) h5 hd2'
      nlinarith [sq_nonneg (((x.1 - y.1 : ℤ) : ℝ) + d)]
    · have h6 := h3 _ d (sub_ne_zero.2 h4) ⟨by linarith, by linarith⟩
      nlinarith [sq_nonneg (((x.2 - y.2 : ℤ) : ℝ) + √2 * d)]

/-- Every natural number `m ≥ 1` lies between `P ^ 3` and `8 P ^ 3` for some `P`. -/
private theorem exists_cube {m : ℕ} (hm : 1 ≤ m) : ∃ P : ℕ, 1 ≤ P ∧ P ^ 3 ≤ m ∧ m ≤ 8 * P ^ 3 := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, by norm_num⟩
  | succ m hm ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    by_cases h4 : m + 1 ≤ 8 * P ^ 3
    · exact ⟨P, h1, by omega, h4⟩
    · refine ⟨2 * P, by omega, ?_, ?_⟩ <;> rw [mul_pow] <;> omega

private theorem signedArea_eq_zero_of_collinear {x y z : ℝ²} (h : Collinear ℝ {x, y, z}) :
    signedArea x y z = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := x) (by simp)).1 h
  obtain ⟨r, hr⟩ := hv y (by simp)
  obtain ⟨s, hs⟩ := hv z (by simp)
  rw [hr, hs]
  simp only [signedArea, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Dense sets with small convex independent subsets** (P. Valtr, *Convex independent sets and
7-holes in restricted planar point sets*, 1992). There is a constant `C` such that for every `n`
there are `n` points in the plane, no three on a line, that form an `8`-dense set and of which at
most `C n^(1/3)` are convex independent. J. Matoušek, *Lectures on Discrete Geometry*,
Section 3.1. -/
theorem exists_isDenseSet_forall_card_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ X : Finset ℝ², #X = n ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
    IsDenseSet 8 X ∧ ∀ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → ℝ²) →
      (#Y : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  classical
  refine ⟨656, by norm_num, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, rfl, by simp, fun x hx => (notMem_empty x hx).elim, fun Y hY _ => ?_⟩
    rw [subset_empty.1 hY]
    simp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m := Nat.sqrt n + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hnm : n ≤ m * m := (Nat.lt_succ_sqrt n).le
  have hmn : (m : ℝ) ≤ 2 * √n := by
    have h1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
    have h2 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn'
    rw [hmdef]
    push_cast
    linarith
  obtain ⟨P, hP, hP3, hP8⟩ := exists_cube hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set ε : ℝ := 1 / (1000 * m) with hεdef
  have hε : 0 < ε := by positivity
  have hεm : ε * (1000 * m) ≤ 1 := by
    rw [hεdef]
    field_simp
    rfl
  obtain ⟨T, hTQ, hT⟩ := exists_subset_card_eq (s := Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m) (n := n) (by
    rw [card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
    exact hnm)
  have hdist {x y} (hx : x ∈ T) (hy : y ∈ T) := dist_latticePoint hm hε.le hεm (hTQ hx) (hTQ hy)
  have hinj : Set.InjOn (latticePoint ε m) T := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := (hdist hx hy).2 hne
    rw [hxy, dist_self] at h1
    norm_num at h1
  have hgen : ∀ x ∈ T.image (latticePoint ε m), ∀ y ∈ T.image (latticePoint ε m),
      ∀ z ∈ T.image (latticePoint ε m), x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z} := by
    simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x hx rfl _ y hy rfl _ z hz rfl hxy hxz hyz h
    exact signedArea_latticePoint_ne_zero hm hε hεm (hTQ hx) (hTQ hy) (hTQ hz)
      (fun h => hxy (by rw [h])) (fun h => hxz (by rw [h])) (fun h => hyz (by rw [h]))
      (signedArea_eq_zero_of_collinear h)
  have hXcard : #(T.image (latticePoint ε m)) = n := by rw [card_image_of_injOn hinj, hT]
  refine ⟨T.image (latticePoint ε m), hXcard, hgen, ?_, fun Y hY hYc => ?_⟩
  · unfold IsDenseSet
    rw [hXcard]
    simp only [mem_image, forall_exists_index, and_imp]
    rintro _ x hx rfl _ y hy rfl _ z hz rfl _ w hw rfl hzw
    have h1 := (hdist hx hy).1
    have h2 := (hdist hz hw).2 fun h => hzw (by rw [h])
    have h3 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hroot : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  rcases Nat.lt_or_ge #Y 3 with hY3 | hY3
  · have h1 : (#Y : ℝ) ≤ 2 := by exact_mod_cast (by omega : #Y ≤ 2)
    linarith
  -- the lattice points of `Y` and their cyclic order
  obtain ⟨Z, hZT, rfl⟩ := subset_image_iff.1 hY
  have hZT' : Z ⊆ T := hZT
  obtain ⟨p, hp, hpY⟩ := exists_isConvexPolygon_range_eq (Y := Z.image (latticePoint ε m)) rfl
    (fun x hx y hy z hz => hgen x (hY hx) y (hY hy) z (hY hz)) hYc
  have hpZ (i) : ∃ z ∈ Z, latticePoint ε m z = p i := by
    have h1 : p i ∈ ((Z.image (latticePoint ε m) : Finset ℝ²) : Set ℝ²) :=
      hpY ▸ Set.mem_range_self i
    exact mem_image.1 (mem_coe.1 h1)
  have hZp {z} (hz : z ∈ Z) : ∃ i, p i = latticePoint ε m z := by
    have h1 : latticePoint ε m z ∈ Set.range p := by
      rw [hpY]
      exact mem_coe.2 (mem_image_of_mem _ hz)
    exact h1
  have hcard := card_le_of_successor (Z := Z) hm hP hP8 hε hεm (hZT'.trans hTQ) fun z hz => by
    obtain ⟨i, hi⟩ := hZp hz
    obtain ⟨j, hj⟩ : ∃ j : Fin #(Z.image (latticePoint ε m)),
        (j : ℕ) = if (i : ℕ) + 1 < #(Z.image (latticePoint ε m)) then (i : ℕ) + 1 else 0 :=
      ⟨⟨if (i : ℕ) + 1 < #(Z.image (latticePoint ε m)) then (i : ℕ) + 1 else 0, by
        split_ifs <;> omega⟩, rfl⟩
    have hij : j ≠ i := fun h => by
      rw [h] at hj
      split_ifs at hj <;> omega
    obtain ⟨z', hz', hz'j⟩ := hpZ j
    refine ⟨z', hz', fun h => hij (hp.injective hY3 ?_), fun x hx hxz hxz' => ?_⟩
    · rw [← hz'j, hi, h]
    · obtain ⟨l, hl⟩ := hZp hx
      rw [hz'j, ← hi, ← hl]
      have h1 : l ≠ i := fun h => hxz (hinj (hZT' hx) (hZT' hz) (by rw [← hl, ← hi, h]))
      have h2 : l ≠ j := fun h => hxz' (hinj (hZT' hx) (hZT' hz') (by rw [← hl, hz'j, h]))
      refine hp.pos ?_
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h1 h2 ⊢
      have h3 := l.isLt
      have h4 := i.isLt
      split_ifs at hj <;> omega
  rw [card_image_of_injOn (hinj.mono (coe_subset.2 hZT'))]
  -- the size of `P`
  have h1 : (P : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    have h2 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : (P : ℝ) ^ 3 ≤ m := by exact_mod_cast hP3
    calc ((P : ℝ) ^ 2) ^ 3 = ((P : ℝ) ^ 3) ^ 2 := by ring
      _ ≤ (2 * √n) ^ 2 := by gcongr; exact h3.trans hmn
      _ = 4 * n := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          norm_num
      _ ≤ (2 * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [mul_pow, h2]
          linarith
  linarith

end TopComb.ConvexPosition
