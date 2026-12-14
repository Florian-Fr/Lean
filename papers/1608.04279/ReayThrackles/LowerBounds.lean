module

public import ReayThrackles.Reay
public import TopComb.LinAlg.AffineCodimensionBound

@[expose] public section

/-!
# Strong general position lower bounds

Theorem 2.4 and the exact value in Remark 2.5 of arXiv:1608.04279.
-/

noncomputable section

open Finset TopComb

namespace ReayThrackles

variable {d r k n : ℕ}

/-- A `k`-good partition of a configuration in strong general position has the cardinality
bound from the proof of Theorem 2.4 of arXiv:1608.04279. -/
theorem cardinal_bound_of_strongGenPos {a : Fin n → Fin d → ℝ}
    (ha : StrongGenPos a) {P : Fin n → Fin r} (hP : KGood a P k)
    (hk : 1 ≤ k) (hkr : k ≤ r) : r * ((k - 1) * d + k) ≤ k * n := by
  classical
  let S (j : Fin r) := univ.filter fun i => P i = j
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    refine disjoint_left.mpr fun v hv hv' => hij ?_
    exact (mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2
  have hsub (K : Finset (Fin r)) (_hKsub : K ⊆ univ) (hK : #K = k) :
      (k - 1) * d + k ≤ ∑ i ∈ K, #(S i) := by
    obtain ⟨x, hx⟩ := hP K hK
    have hcod := ha.sum_acodim_le_of_mem (fun i : K => S i)
      (fun i j hij => hdisj (fun h => hij (Subtype.ext h))) x (fun i => ?_)
    · have hdim := sum_le_sum (s := K)
        (fun i _ => dim_add_one_le_card_add_acodim a (S i))
      simp only [sum_const, smul_eq_mul, sum_add_distrib, hK] at hdim
      rw [sum_coe_sort K (fun j => acodim d (affineSpan ℝ (a '' (S j : Set (Fin n)))))]
        at hcod
      have hkeq : k - 1 + 1 = k := by omega
      nlinarith
    · apply convexHull_subset_affineSpan
      simpa [S] using Set.mem_iInter₂.mp hx i.val i.property
  have htotal : (∑ j, #(S j)) = n := by
    simpa [S] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n))
      (univ : Finset (Fin r)) P
  have hbound := card_mul_le_mul_sum_of_subsets (univ : Finset (Fin r))
    (fun j => #(S j)) (by simpa using hkr) hsub
  simpa [htotal] using hbound

/-- Theorem 2.4 of arXiv:1608.04279, with denominators cleared. -/
theorem theorem_2_4 (hk : 2 ≤ k) (hkr : k ≤ r) :
    r * ((k - 1) * d + k) ≤ k * T d r k := by
  obtain ⟨a, ha⟩ := exists_strongGenPos d (T d r k)
  obtain ⟨P, hP⟩ := reayProp_T (d := d) (k := k) (by omega : 1 ≤ r) a
  exact cardinal_bound_of_strongGenPos ha hP (by omega) hkr

/-- Remarks 2.3 and 2.5 of arXiv:1608.04279: the Reay number for `r`-fold intersections is
the sharp Tverberg cardinality. -/
theorem T_self (d : ℕ) (hr : 2 ≤ r) : T d r r = (r - 1) * (d + 1) + 1 := by
  apply le_antisymm (T_le_tverberg (by omega))
  obtain ⟨a, ha⟩ := exists_strongGenPos d (T d r r)
  obtain ⟨P, hP⟩ := reayProp_T (d := d) (k := r) (by omega : 1 ≤ r) a
  have h := cardinal_bound_of_strongGenPos ha hP (by omega) le_rfl
  have hle := Nat.le_of_mul_le_mul_left h (by omega : 0 < r)
  have hr1 : r - 1 + 1 = r := by omega
  nlinarith

/-- The exact value in Remark 2.5 of arXiv:1608.04279 when `k = r - 1 ≥ d + 1`. -/
theorem remark_2_5 (hk : 2 ≤ k) (hr : r = k + 1) (hdk : d + 1 ≤ k) :
    T d r k = (r - 1) * (d + 1) + 1 := by
  apply le_antisymm (T_le_tverberg (by omega))
  have h := theorem_2_4 (d := d) hk (by omega : k ≤ r)
  have hk1 : k - 1 + 1 = k := by omega
  have hr1 : r - 1 = k := by omega
  rw [hr1]
  by_contra hlt
  have hle : T d r k ≤ k * (d + 1) := by omega
  have hmul := Nat.mul_le_mul_left k hle
  rw [hr] at hmul
  rw [hr] at h
  nlinarith

/-- The first bound of Theorem 2.1(i) of arXiv:1608.04279 (Reay), as a consequence of
Theorem 2.4: `T(d,r,k) ≥ (r - 1) k` for `2 ≤ k ≤ d` and `k ≤ r`. -/
theorem theorem_2_1_i_first (hk : 2 ≤ k) (hkd : k ≤ d) (hkr : k ≤ r) :
    (r - 1) * k ≤ T d r k := by
  have h := theorem_2_4 (d := d) hk hkr
  have hkk : k * k ≤ (k - 1) * d + k := by
    have hmul : (k - 1) * k ≤ (k - 1) * d := Nat.mul_le_mul_left _ hkd
    have hsplit : (k - 1) * k + k = k * k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hrk : k * (r * k) ≤ k * T d r k := by
    calc k * (r * k) = r * (k * k) := by ring
      _ ≤ r * ((k - 1) * d + k) := Nat.mul_le_mul_left _ hkk
      _ ≤ k * T d r k := h
  have hle := Nat.le_of_mul_le_mul_left hrk (by omega)
  exact (Nat.mul_le_mul_right k (Nat.sub_le r 1)).trans hle

/-- The third bound of Theorem 2.1(i) of arXiv:1608.04279 (Reay), as a consequence of
Theorem 2.4: `T(d,d+1,d) ≥ (r - 1)(d + 1)` with `r = d + 1`, that is, `d (d + 1)`. -/
theorem theorem_2_1_i_third (hd : 2 ≤ d) : d * (d + 1) ≤ T d (d + 1) d := by
  have h := theorem_2_4 (d := d) (r := d + 1) hd (Nat.le_succ d)
  have hdd : (d - 1) * d + d = d * d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [hdd] at h
  have hmul : d * (d * (d + 1)) ≤ d * T d (d + 1) d := by
    calc d * (d * (d + 1)) = (d + 1) * (d * d) := by ring
      _ ≤ d * T d (d + 1) d := h
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Ziegler's bound, Theorem 2.1(iii) of arXiv:1608.04279, as a consequence of Theorem 2.4:
`T(d,r,2) ≥ r (⌊d/2⌋ + 1)`. -/
theorem theorem_2_1_iii (hr : 2 ≤ r) : r * (d / 2 + 1) ≤ T d r 2 := by
  have h := theorem_2_4 (d := d) (le_refl 2) hr
  have hfloor : 2 * (d / 2 + 1) ≤ (2 - 1) * d + 2 := by omega
  have hmul : 2 * (r * (d / 2 + 1)) ≤ 2 * T d r 2 := by
    calc 2 * (r * (d / 2 + 1)) = r * (2 * (d / 2 + 1)) := by ring
      _ ≤ r * ((2 - 1) * d + 2) := Nat.mul_le_mul_left _ hfloor
      _ ≤ 2 * T d r 2 := h
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end ReayThrackles
