module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The volume of a set of small diameter in a cube

The number `V(n, d)` is the number of points of a Hamming ball of radius `(d - 1) / 2` in
`{0, 1}^n` if `d` is odd, and of the union of two balls of radius `d / 2 - 1` with adjacent centers
if `d` is even. By a theorem of Kleitman it is the largest size of a set of diameter at most
`d - 1`; this is not used here.

* `TopComb.HammingBalls.diametricVolume`: the number `V(n, d)`;
* `TopComb.HammingBalls.two_mul_diametricVolume_le`: `2 V(n, d) ≤ V(n + 1, d + 1)`;
* `TopComb.HammingBalls.lightSets`: the sets `E` of coordinates that contain less than half of `s`
  elements of a set `D`, or half of `s` elements of `D` and among them a given element `e`;
* `TopComb.HammingBalls.card_lightSets`: for `|D| = t + s` their number is
  `V(t + s, s) 2^{n - (t + s)}`.

## References

* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset

namespace TopComb.HammingBalls

/-- The number `V(n, d)` for `d ≥ 1`: the sum of the binomial coefficients `C(n, i)` with
`i ≤ (d - 1) / 2` if `d` is odd, and the sum of the `C(n, i)` with `i ≤ d / 2 - 1` and of
`C(n - 1, d / 2 - 1)` if `d` is even. -/
def diametricVolume (n d : ℕ) : ℕ :=
  if Even d then ∑ i ∈ range (d / 2), n.choose i + (n - 1).choose (d / 2 - 1)
  else ∑ i ∈ range ((d + 1) / 2), n.choose i

theorem diametricVolume_odd (n k : ℕ) :
    diametricVolume n (2 * k + 1) = ∑ i ∈ range (k + 1), n.choose i := by
  rw [diametricVolume, ite_eq_right (by simp), show (2 * k + 1 + 1) / 2 = k + 1 by omega]

theorem diametricVolume_even (n k : ℕ) : diametricVolume n (2 * k + 2) =
    ∑ i ∈ range (k + 1), n.choose i + (n - 1).choose k := by
  rw [diametricVolume, ite_eq_left (by simp [parity_simps]),
    show (2 * k + 2) / 2 = k + 1 by omega, Nat.add_sub_cancel]

theorem diametricVolume_one (n : ℕ) : diametricVolume n 1 = 1 := by
  simp [diametricVolume_odd n 0]

private theorem sum_choose_succ_add (n k : ℕ) :
    ∑ i ∈ range (k + 1), (n + 1).choose i + n.choose k = 2 * ∑ i ∈ range (k + 1), n.choose i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ (fun i => n.choose i), Nat.choose_succ_succ' n k]
    omega

/-- For even `d` the inequality `2 V(n - 1, d - 1) ≤ V(n, d)` is an equality. -/
theorem diametricVolume_succ_even (n k : ℕ) :
    diametricVolume (n + 1) (2 * k + 2) = 2 * diametricVolume n (2 * k + 1) := by
  rw [diametricVolume_even, diametricVolume_odd, Nat.add_sub_cancel, sum_choose_succ_add]

/-- Claim 2.2 of arXiv:2405.10275: `V(n + 1, d + 1) ≥ 2 V(n, d)` for `1 ≤ d ≤ n`. -/
theorem two_mul_diametricVolume_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    2 * diametricVolume n d ≤ diametricVolume (n + 1) (d + 1) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, d = 2 * k + 1 ∨ d = 2 * k + 2 := ⟨(d - 1) / 2, by omega⟩
  · exact (diametricVolume_succ_even n k).ge
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, diametricVolume_odd, diametricVolume_even,
      Nat.add_sub_cancel, sum_range_succ _ (k + 1), mul_add, ← sum_choose_succ_add,
      Nat.choose_succ_succ' (n + 1) k]
    have h1 := Nat.add_one_mul_choose_eq n k
    have h2 : 2 * n.choose k ≤ (n + 1).choose (k + 1) := by
      refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (by omega)
      calc 2 * n.choose k * (k + 1) = (2 * (k + 1)) * n.choose k := by ring
        _ ≤ (n + 1) * n.choose k := Nat.mul_le_mul_right _ (by omega)
        _ = _ := h1
    omega

theorem two_pow_mul_diametricVolume_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (j : ℕ) :
    2 ^ j * diametricVolume n d ≤ diametricVolume (n + j) (d + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (two_mul_diametricVolume_le (by omega) (by omega))

/-- Claim 2.2 of arXiv:2405.10275: `V(n, d) ≥ 2^{d - 1}` for `1 ≤ d ≤ n`. -/
theorem two_pow_le_diametricVolume {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    2 ^ (d - 1) ≤ diametricVolume n d := by
  have h := two_pow_mul_diametricVolume_le (n := n - (d - 1)) le_rfl (by omega) (d - 1)
  rwa [diametricVolume_one, mul_one, show n - (d - 1) + (d - 1) = n by omega,
    show 1 + (d - 1) = d by omega] at h

/-! ### Counting sets of coordinates -/

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem card_powerset_filter_lt (D : Finset α) (k : ℕ) :
    #{F ∈ D.powerset | #F < k} = ∑ i ∈ range k, (#D).choose i := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := range k) fun F hF =>
    mem_coe.2 (mem_range.2 (mem_filter.1 hF).2)]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_powersetCard]
  congr 1
  ext F
  have := mem_range.1 hi
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, by omega⟩, h.2⟩

private theorem card_powerset_filter_mem {D : Finset α} {e : α} (he : e ∈ D) (k : ℕ) :
    #{F ∈ D.powerset | #F = k + 1 ∧ e ∈ F} = (#D - 1).choose k := by
  rw [← card_erase_of_mem he, ← card_powersetCard]
  refine card_nbij' (fun F => F.erase e) (fun F => insert e F) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF
    simp only [mem_coe, mem_powersetCard]
    exact ⟨erase_subset_erase _ hF.1, by rw [card_erase_of_mem hF.2.2, hF.2.1]; rfl⟩
  · intro F hF
    simp only [mem_coe, mem_powersetCard] at hF
    have heF : e ∉ F := fun h => notMem_erase e D (hF.1 h)
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
    exact ⟨insert_subset he (hF.1.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem heF, hF.2], mem_insert_self _ _⟩
  · intro F hF
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hF
    exact insert_erase hF.2.2
  · intro F hF
    simp only [mem_coe, mem_powersetCard] at hF
    exact erase_insert fun h => notMem_erase e D (hF.1 h)

/-- The subsets `F` of `D` with `2 |F| < s`, or `2 |F| = s` and `e ∈ F`, are counted by
`V(|D|, s)`. -/
theorem card_powerset_filter_light {D : Finset α} {e : α} (he : e ∈ D) {s : ℕ} (hs : 1 ≤ s) :
    #{F ∈ D.powerset | 2 * #F < s ∨ 2 * #F = s ∧ e ∈ F} = diametricVolume (#D) s := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, s = 2 * k + 1 ∨ s = 2 * k + 2 := ⟨(s - 1) / 2, by omega⟩
  · rw [diametricVolume_odd, ← card_powerset_filter_lt]
    congr 1
    ext F
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => Or.inl (by omega)⟩
    rcases h with h | h <;> omega
  · rw [diametricVolume_even, ← card_powerset_filter_lt, ← card_powerset_filter_mem he,
      ← card_union_of_disjoint]
    · congr 1
      ext F
      simp only [mem_filter, mem_union, ← and_or_left]
      refine and_congr_right fun _ => or_congr (by omega) (and_congr_left fun _ => by omega)
    · refine disjoint_filter.2 fun F _ h1 h2 => ?_
      omega

variable [Fintype α]

/-- The sets `E` of coordinates that contain fewer than `s / 2` elements of `D`, or exactly `s / 2`
elements of `D` and among them `e`. -/
def lightSets (D : Finset α) (e : α) (s : ℕ) : Finset (Finset α) :=
  {E | 2 * #(E ∩ D) < s ∨ 2 * #(E ∩ D) = s ∧ e ∈ E}

theorem mem_lightSets {D : Finset α} {e : α} {s : ℕ} {E : Finset α} :
    E ∈ lightSets D e s ↔ 2 * #(E ∩ D) < s ∨ 2 * #(E ∩ D) = s ∧ e ∈ E := by
  simp [lightSets]

/-- The number of the sets in `lightSets D e s` is `V(|D|, s) 2^{n - |D|}`. -/
theorem card_lightSets {D : Finset α} {e : α} (he : e ∈ D) {s : ℕ} (hs : 1 ≤ s) :
    #(lightSets D e s) = diametricVolume (#D) s * 2 ^ (Fintype.card α - #D) := by
  rw [← card_powerset_filter_light he hs, ← card_compl, ← card_powerset, ← card_product]
  refine card_nbij' (fun E => (E ∩ D, E \ D)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro E hE
    have hE := mem_lightSets.1 (mem_coe.1 hE)
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset, mem_inter, he,
      and_true]
    exact ⟨⟨inter_subset_right, hE⟩, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2⟩
  · rintro ⟨F, G⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at h
    obtain ⟨⟨hF, hF'⟩, hG⟩ := h
    have h1 : (F ∪ G) ∩ D = F := by
      ext x
      have := @hF x
      have := fun h => mem_compl.1 (@hG x h)
      grind
    refine mem_coe.2 (mem_lightSets.2 ?_)
    rw [h1]
    exact hF'.imp_right fun h => ⟨h.1, mem_union_left _ h.2⟩
  · intro E _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨F, G⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at h
    obtain ⟨⟨hF, -⟩, hG⟩ := h
    refine Prod.ext ?_ ?_ <;>
    · ext x
      have := @hF x
      have := fun h => mem_compl.1 (@hG x h)
      grind

end TopComb.HammingBalls
