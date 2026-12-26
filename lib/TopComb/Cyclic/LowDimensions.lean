module

public import TopComb.Cyclic.Map

@[expose] public section

/-!
# The `ℤ/r`-map `J_n → S(W_r^{⊕d})` for composite `r` in low dimensions

`exists_cyclic_equivariant_map_of_not_prime` gives a `ℤ/r`-map from the deleted join
`J_n = [r]^{*(n+1)}`, `n ≤ (r-1)d`, to the unit sphere of `W_r^{⊕d}` for composite `r ≥ 4` and
`d ≥ 3`. Here the range is `d ≥ 1`, except for `(r, d) = (4, 1), (4, 2), (9, 1)`.

* `Cyclic.exists_map_of_weights`: the map for `d ≥ 1` if there are different weights
  `0 < p, b < r/2` with `p` odd and `r ∣ p b`. It is the construction of `Cyclic.exists_map_odd`
  with both complex slots in the same copy of `W_r`: the slots of characters `p` and `b` take
  `u^p - v^p` and `ū v + w`, where `u`, `v`, `w` have characters `1`, `1 + b`, `b`.
* `Cyclic.exists_map_of_odd`: the map for odd composite `r ≠ 9` and `d ≥ 1`. For `r = p b` with
  `3 ≤ p < b` the weights are `p`, `b`; for `r = p²` with `p ≥ 5` they are `p`, `2p`.
* `exists_cyclic_equivariant_map`: all cases together.
-/

noncomputable section

open Finset Complex

namespace TopComb.Cyclic

variable {r d : ℕ} [NeZero r]

/-- **Tight block in one copy of `W_r`.** Let `p ≠ b` be weights with `0 < p, b < r/2`, `p` odd
and `r ∣ p b`. Then for `d ≥ 1` and `n ≤ (r-1)d` there is a `ℤ/r`-map `J_n → S(W_r^{⊕d})`. With
`u = pval_1` of complex slot `(0, p-1)` (character `p`) and `v = pval_{1+b}` of complex slot
`(0, b-1)` (character `b`), slot `(0, p-1)` takes `u^p - v^p` and slot `(0, b-1)` takes
`ū v + vval_b(none)`. -/
theorem exists_map_of_weights {p b : ℕ} (hp : Odd p) (hb : 0 < b) (hne : p ≠ b)
    (hpr : 2 * p < r) (hbr : 2 * b < r) (hpb : r ∣ p * b) (hd : 1 ≤ d) (n : ℕ)
    (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  have hp0 : 0 < p := hp.pos
  let t0 : Fin d := ⟨0, by omega⟩
  let kp : Fin ((r - 1) / 2) := ⟨p - 1, by omega⟩
  let kb : Fin ((r - 1) / 2) := ⟨b - 1, by omega⟩
  have hk : kb ≠ kp := by
    simp only [kb, kp, ne_eq, Fin.mk.injEq]
    omega
  have hkp : ((kp.val + 1 : ℕ) : ZMod r) = p := by simp only [kp]; congr 1; omega
  have hkb : ((kb.val + 1 : ℕ) : ZMod r) = b := by simp only [kb]; congr 1; omega
  have hpbz : (p : ZMod r) * b = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hpb
  let u : (Fin r → Vtx r d → ℝ) → ℂ := fun z => pval 1 z (cv t0 kp 0) (cv t0 kp 1)
  let v : (Fin r → Vtx r d → ℝ) → ℂ :=
    fun z => pval (1 + (b : ZMod r)) z (cv t0 kb 0) (cv t0 kb 1)
  have hu : Continuous u := continuous_pval _ _ _
  have hv : Continuous v := continuous_pval _ _ _
  have hw : Continuous fun z : Fin r → Vtx r d → ℝ => vval (b : ZMod r) z none := continuous_vval _ _
  have hpow : ∀ a : ZMod r, ψ r a ^ p = ψ r (p * a) := fun a => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  refine exists_map_of_slots
    (fun z t k => if t = t0 ∧ k = kp then u z ^ p - v z ^ p else
      if t = t0 ∧ k = kb then (starRingEnd ℂ) (u z) * v z + vval (b : ZMod r) z none
      else effc z t k)
    (fun z t q => effr z t q) ?_ ?_ ?_ ?_ n hn
  · refine continuous_prodMk.mpr ⟨continuous_pi fun t => continuous_pi fun k => ?_,
      continuous_pi fun t => continuous_pi fun q => continuous_effr t q⟩
    split_ifs
    · fun_prop
    · fun_prop
    · exact continuous_effc t k
  · intro z t k
    split_ifs with h0 h1
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [u, v, pval_tupAct, hkp, mul_pow, hpow]
      rw [show (p : ZMod r) * (1 + b) = p * 1 + p * b by ring, hpbz, add_zero, mul_one]
      ring
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [u, v, pval_tupAct, vval_tupAct, hkb, map_mul, conj_ψ]
      have : ψ r (-1) * ψ r (1 + b) = ψ r b := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      linear_combination (starRingEnd ℂ (u z)) * v z * this
    · exact effc_tupAct z t k
  · intro z t q
    exact effr_tupAct z t q
  · intro z hz hvc hvr
    obtain ⟨i₀, hi⟩ := exists_vval_eq hz (none : Vtx r d)
    have h1 : u z ^ p - v z ^ p = 0 := by simpa using hvc t0 kp
    have h2 : (starRingEnd ℂ) (u z) * v z + (wt z none : ℂ) * ψ r (b * ι i₀) = 0 := by
      have := hvc t0 kb
      simp only [hk, and_false, ite_false, and_self, ite_true] at this
      rwa [hi] at this
    have hc : ψ r (b * ι i₀) ^ p = 1 := by
      rw [hpow, ← mul_assoc, hpbz, zero_mul, AddChar.map_zero_eq_one]
    obtain ⟨hu0, hv0, hw0⟩ := eq_zero_of_pow_sub_pow hp (wt_nonneg hz none) hc h1 h2
    obtain ⟨wu0, wu1⟩ := pval_eq_zero hz hu0
    obtain ⟨wv0, wv1⟩ := pval_eq_zero hz hv0
    rintro (_ | ⟨t, ⟨k, c⟩ | q⟩)
    · exact hw0
    · by_cases g0 : t = t0 ∧ k = kp
      · obtain ⟨rfl, rfl⟩ := g0
        fin_cases c
        · exact wu0
        · exact wu1
      by_cases g1 : t = t0 ∧ k = kb
      · obtain ⟨rfl, rfl⟩ := g1
        fin_cases c
        · exact wv0
        · exact wv1
      have := hvc t k
      simp only [g0, g1, ite_false] at this
      exact wt_cv_of_effc hz this c
    · exact wt_rv_of_effr (by have := q.isLt; omega) hz (hvr t q)

/-- **Odd composite `r ≠ 9`**: for all `d ≥ 1` and `n ≤ (r-1)d` there is a `ℤ/r`-map
`J_n → S(W_r^{⊕d})`. -/
theorem exists_map_of_odd (hr : 2 ≤ r) (hnp : ¬ r.Prime) (hodd : Odd r) (h9 : r ≠ 9) (hd : 1 ≤ d)
    (n : ℕ) (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  have hpp := Nat.minFac_prime (show r ≠ 1 by omega)
  have hpodd : Odd r.minFac := hodd.of_dvd_nat (Nat.minFac_dvd r)
  have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨b, hb⟩ := Nat.minFac_dvd r
  generalize r.minFac = p at *
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hpb : p ≤ b := by
    rw [hb, sq] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  rcases hpb.lt_or_eq with hlt | rfl
  · exact exists_map_of_weights hpodd (by omega) hlt.ne (by rw [hb]; nlinarith)
      (by rw [hb]; nlinarith) (by rw [← hb]) hd n hn
  · have hp5 : 5 ≤ p := by
      obtain ⟨k, hk⟩ := hpodd
      have : p ≠ 3 := by
        rintro rfl
        exact h9 hb
      omega
    exact exists_map_of_weights hpodd (show 0 < 2 * p by omega) (by omega)
      (by rw [hb]; nlinarith) (by rw [hb]; nlinarith) ⟨2, by rw [hb]; ring⟩ hd n hn

end TopComb.Cyclic

namespace TopComb

/-- **Özaydin's `ℤ/r`-map in all dimensions.** Let `r ≥ 4` be composite and `d ≥ 1`, and let
`(r, d)` be none of `(4, 1)`, `(4, 2)`, `(9, 1)`. Then for every `n ≤ (r-1)d` there is a `ℤ/r`-map
from the deleted join `J_n = [r]^{*(n+1)}` to the unit sphere of `W_r^{⊕d}`. For `d ≥ 3` this is
`exists_cyclic_equivariant_map_of_not_prime`. -/
theorem exists_cyclic_equivariant_map {r d : ℕ} (hr : 4 ≤ r) (hnp : ¬ r.Prime) (hd : 1 ≤ d)
    (hne : (r, d) ∉ ({(4, 1), (4, 2), (9, 1)} : Set (ℕ × ℕ))) (n : ℕ) (hn : n ≤ (r - 1) * d) :
    ∃ g : (Fin r → Fin (n + 1) → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn g (J r n) ∧ Set.MapsTo g (J r n) (SW r d) ∧
      ∀ z ∈ J r n, g (tupAct (finRotate r) z) = tupAct (finRotate r) (g z) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hne
  have : NeZero r := ⟨by omega⟩
  by_cases h3 : 3 ≤ d
  · exact exists_cyclic_equivariant_map_of_not_prime r d hr hnp h3 n hn
  rcases Nat.even_or_odd r with hev | hodd
  · obtain ⟨k, hk⟩ := hev
    exact Cyclic.exists_map_even (by omega) ⟨k, by omega⟩ hd n hn
  · by_cases h9 : r = 9
    · subst h9
      exact Cyclic.exists_map_odd (p := 3) (b := 3) (by decide) le_rfl le_rfl rfl rfl (by omega)
        n hn
    · exact Cyclic.exists_map_of_odd (by omega) hnp hodd h9 hd n hn

end TopComb
