module

public import ErdosKneser.Section2
public import ErdosKneser.Reduction
public import TopComb.Kneser.Stretched
import Mathlib.Tactic.Ring

/-!
# Theorem 5.1 and Corollary 5.2 of arXiv:1712.03456

Theorem 5.1 states, for a prime `r`, `k ≥ 1`, `n ≥ r k`, a partition `P` of `[n]` into parts of
size at most `r - 1` and `1 ≤ t ≤ r(k - 3) + 2`, that the Kneser hypergraph
`KG^r(n, k; P)_{t-wide}` of the `t`-wide `k`-subsets of `[n]` transversal to `P` has chromatic
number `⌈(n - r(k - 1)) / (r - 1)⌉`.

The printed proof takes `d` with `r(k - 1) - 1 ≥ (r - 1) d > r(k - 2)`, the vertex set `[n + m]`
with `m = (r - 1) d - r(k - 2) - 1`, and maps the complex of the sets without a `t`-wide
`k`-subset of `[n]` affinely onto the stretched moment curve. A colorful tuple then has a
part `σ_j` with at least `k` elements in `[n]`, and the proof uses that `σ_j` meets the lowest
and the highest window of the tuple. When `(r - 1) ∣ (k - 1)`, `m = 0`, both windows lie in `[n]`,
and the elements of `σ_j` in them are at distance at least `(r - 1)(d - 1) = r(k - 3) + 2`; this
case is formalized here (`theorem_5_1_of_dvd`). For `m > 0` the element of `σ_j` in the highest
window can be one of the `m` vertices outside `[n]`. The `r(k - 1) + 1` lowest points of the
tuple lie in `[n]`, and they contain the windows `0, …, d - 1`; the elements of `σ_j` in the
windows `0` and `d - 1` are at distance at least `(r - 1)(d - 2) ≥ r(k - 4) + 3`. This gives
Theorem 5.1 for all `k` with `t ≤ r(k - 4) + 3` (`theorem_5_1_weak`). The printed bound
`t ≤ r(k - 3) + 2` for `(r - 1) ∤ (k - 1)` is not formalized (see the package README).

* `tcdWitness_wide`: `n - r(k - 1) ≤ tcd^r` of the `t`-wide `k`-subsets of `[n]` when
  `(r - 1) ∣ (k - 1)`, `k ≥ 3` and `t ≤ r(k - 3) + 2`;
* `theorem_5_1_of_dvd`: Theorem 5.1 for `(r - 1) ∣ (k - 1)`;
* `tcdWitness_wide_weak`: the same bound on `tcd^r` for `k ≥ 4` and `t ≤ r(k - 4) + 3`, with the
  printed witness;
* `theorem_5_1_weak`: Theorem 5.1 for all `k` with `t ≤ r(k - 4) + 3`;
* `corollary_5_2_of_dvd`, `corollary_5_2_uniform_of_dvd`: Corollary 5.2 and its uniform case
  `s_i = s - 1` for `(r - 1) ∣ (k - 1)`, from Lemma 3.1 and the witness of Theorem 5.1 on
  `[s_1 + ⋯ + s_n]`;
* `corollary_5_2_weak`, `corollary_5_2_uniform_weak`: Corollary 5.2 and its uniform case for all
  `k`, with window sums at most `r(k - 4) + 3` and `t = ⌊(r(k - 4) + 3) / (s - 1)⌋`.
-/
@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

/-- An order embedding of `Fin m` into `Fin M` does not shrink gaps. -/
theorem add_le_of_orderEmbedding {m M : ℕ} (f : Fin m ↪o Fin M) :
    ∀ g : ℕ, ∀ a b : Fin m, b.val = a.val + g → (f a).val + g ≤ (f b).val := by
  intro g
  induction g with
  | zero =>
    intro a b h
    rw [show a = b from Fin.ext (by omega)]
    simp
  | succ g ih =>
    intro a b h
    have hb' : b.val - 1 < m := by omega
    have h1 := ih a ⟨b.val - 1, hb'⟩ (by simp; omega)
    have h2 : f ⟨b.val - 1, hb'⟩ < f b := f.lt_iff_lt.mpr (Fin.lt_def.mpr (by simp; omega))
    rw [Fin.lt_def] at h2
    omega

/-- **The witness of Theorem 5.1 of arXiv:1712.03456 for `(r - 1) ∣ (k - 1)`**: for `r ≥ 2`,
`k ≥ 3`, `n ≥ r(k - 1)` and `t ≤ r(k - 3) + 2`, `n - r(k - 1) ≤ tcd^r` of the `t`-wide
`k`-subsets of `[n]`. The complex has as faces the subsets of `[n]` without a `t`-wide `k`-subset;
the map is affine onto the stretched moment curve in `ℝ^d`, `d + 1 = r(k - 1) / (r - 1)`. -/
theorem tcdWitness_wide {r k n t : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (hn : r * (k - 1) ≤ n)
    (hdvd : (r - 1) ∣ (k - 1)) (ht : t ≤ r * (k - 3) + 2) :
    TcdWitness r {σ | σ ∈ kSets n k ∧ IsWide t σ} (n - r * (k - 1)) := by
  classical
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hq; omega
    · exact h
  obtain ⟨d, hd⟩ : ∃ d, d + 1 = r * q := ⟨r * q - 1, by
    have : 1 ≤ r * q := Nat.mul_pos (by omega) hq1
    omega⟩
  have hdeg : (r - 1) * (d + 1) = r * (k - 1) := by
    rw [hd, hq]; ring
  have hgap' : r * (k - 3) + 2 ≤ (r - 1) * d - (r - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hdeg ⊢
    have e1 : r' * (d + 1) = r' * d + r' := by ring
    have e2 : (r' + 1) * (k' + 3 - 1) = (r' + 1) * k' + 2 * r' + 2 := by
      rw [show k' + 3 - 1 = k' + 2 by omega]; ring
    omega
  have hgap : t ≤ (r - 1) * d - (r - 1) := ht.trans hgap'
  have hd1 : 1 ≤ d := by
    have : 2 ≤ r * q := le_trans (by omega) (Nat.mul_le_mul hr hq1)
    omega
  have hrd : r - 1 ≤ (r - 1) * d := Nat.le_mul_of_pos_right _ hd1
  have hn1 : 1 ≤ n := by
    have : 1 ≤ r * (k - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  set N := n - 1 with hN
  have hnN : n ≤ N + 1 := by omega
  refine ⟨N, d, hnN, affMap (stretchedPts d (N + 1)), by omega,
    (continuous_affMap _).continuousOn, ?_⟩
  intro σ hσ hdisj hmeet
  obtain ⟨S, hSσ, e', c, hc, hS⟩ :=
    exists_isColorfulTuple_of_imagesMeet_affMap_stretched (by omega) hdisj hmeet
  -- a part with at least `k` elements
  obtain ⟨j, hj⟩ : ∃ j, k ≤ (univ.filter fun p => c p = j).card := by
    by_contra h
    push Not at h
    have hsum := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := c)
      (fun _ _ => mem_coe.mpr (mem_univ _))
    rw [card_univ, Fintype.card_fin] at hsum
    have : ∑ b : Fin r, (univ.filter fun p => c p = b).card ≤ ∑ _b : Fin r, (k - 1) :=
      sum_le_sum fun b _ => Nat.le_sub_one_of_lt (h b)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  -- its elements in the lowest and in the highest window
  obtain ⟨i₀, hi₀⟩ := (hc ⟨0, by omega⟩).2 j
  obtain ⟨i₁, hi₁⟩ := (hc ⟨d, by omega⟩).2 j
  simp only at hi₀ hi₁
  set a : Fin ((r - 1) * (d + 1) + 1) := ⟨(r - 1) * 0 + i₀.val, _⟩ with ha
  set b : Fin ((r - 1) * (d + 1) + 1) := ⟨(r - 1) * d + i₁.val, _⟩ with hb
  have hab : (e' a).val + ((r - 1) * d - (r - 1)) ≤ (e' b).val := by
    have h := add_le_of_orderEmbedding e' (b.val - a.val) a b (by
      simp only [ha, hb, Nat.mul_zero, Nat.zero_add]
      have := i₀.isLt
      omega)
    have : (r - 1) * d - (r - 1) ≤ b.val - a.val := by
      simp only [ha, hb, Nat.mul_zero, Nat.zero_add]
      have := i₀.isLt
      omega
    omega
  have hcardS : k ≤ (S j).card := by rw [hS j, card_map]; exact hj
  -- a `t`-wide `k`-subset of `σ j`
  set x := e' a
  set y := e' b
  have hxS : x ∈ S j := by rw [hS j]; exact mem_map_of_mem _ (by simp [hi₀])
  have hyS : y ∈ S j := by rw [hS j]; exact mem_map_of_mem _ (by simp [hi₁])
  have hxy : x ≠ y := by
    intro h
    have : x.val = y.val := by rw [h]
    omega
  obtain ⟨U, hU, hUcard⟩ := exists_subset_card_eq (s := S j \ {x, y}) (n := k - 2) (by
    refine le_trans ?_ (le_card_sdiff _ _)
    have : ({x, y} : Finset (Fin (N + 1))).card ≤ 2 := card_le_two
    omega)
  set τ := insert x (insert y U) with hτ
  have hyU : y ∉ U := fun h => by simpa using (mem_sdiff.mp (hU h)).2
  have hxU : x ∉ insert y U := by
    rw [mem_insert]
    rintro (h | h)
    · exact hxy h
    · simpa using (mem_sdiff.mp (hU h)).2
  have hτcard : τ.card = k := by
    rw [hτ, card_insert_of_notMem hxU, card_insert_of_notMem hyU, hUcard]
    omega
  have hτS : τ ⊆ S j := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hxS
    rcases mem_insert.mp hv with rfl | hv
    · exact hyS
    · exact (mem_sdiff.mp (hU hv)).1
  set e : Fin n ↪ Fin (N + 1) := Fin.castLEEmb hnN
  apply (hσ j).2 τ _ (hτS.trans (hSσ j))
  have hlt : ∀ v : Fin (N + 1), v.val < n := fun v => by have := v.isLt; omega
  have hpre : (τ.preimage e e.injective.injOn).map e = τ := by
    ext v
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hv
      have hv' : e ⟨v.val, hlt v⟩ = v := Fin.ext (by simp [e])
      exact ⟨_, hv'.symm ▸ hv, hv'⟩
  refine ⟨τ.preimage e e.injective.injOn, ⟨?_, ?_⟩, hpre⟩
  · show (τ.preimage e _).card = k
    rw [← hτcard, ← card_map e, hpre]
  · intro i _ hall
    have hx' : (⟨x.val, hlt x⟩ : Fin n) ∈ τ.preimage e e.injective.injOn := by
      rw [mem_preimage, show e ⟨x.val, hlt x⟩ = x from Fin.ext (by simp [e])]
      exact mem_insert_self x (insert y U)
    have hy' : (⟨y.val, hlt y⟩ : Fin n) ∈ τ.preimage e e.injective.injOn := by
      rw [mem_preimage, show e ⟨y.val, hlt y⟩ = y from Fin.ext (by simp [e])]
      exact mem_insert_of_mem (mem_insert_self y U)
    have h1 := hall _ hx'
    have h2 := hall _ hy'
    simp only at h1 h2
    omega

/-- For `r ≥ 2` and `1 ≤ r(k - 4) + 3`, `k ≥ 3`. -/
theorem three_le_of_one_le {r k : ℕ} (hr : 2 ≤ r) (h : (1 : ℤ) ≤ r * ((k : ℤ) - 4) + 3) :
    3 ≤ k := by
  by_contra hk
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> push_cast at h <;> omega

/-- For `r ≥ 2`, `(r - 1) ∤ (k - 1)` and `1 ≤ r(k - 4) + 3`, `k ≥ 4`. -/
theorem four_le_of_not_dvd {r k : ℕ} (hr : 2 ≤ r) (hdvd : ¬ (r - 1) ∣ (k - 1))
    (h : (1 : ℤ) ≤ r * ((k : ℤ) - 4) + 3) : 4 ≤ k := by
  have hk3 := three_le_of_one_le hr h
  by_contra hk
  obtain rfl : k = 3 := by omega
  have hr4 : 4 ≤ r := by
    by_contra h'
    have : r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl <;> exact hdvd (by decide)
  push_cast at h
  omega

/-- **The witness of Theorem 5.1 of arXiv:1712.03456 with windows of length `r(k - 4) + 3`**:
for `r ≥ 2`, `k ≥ 4`, `n ≥ r(k - 1)` and `t ≤ r(k - 4) + 3`, `n - r(k - 1) ≤ tcd^r` of the
`t`-wide `k`-subsets of `[n]`. As in the printed proof, `d` is given by
`r(k - 1) - 1 ≥ (r - 1) d > r(k - 2)`, the vertex set is `[n + m]` with
`m = (r - 1)(d + 1) - r(k - 1)`, the complex has as faces the subsets of `[n + m]` without a
`t`-wide `k`-subset of `[n]`, and the map is affine onto the stretched moment curve in `ℝ^d`. The
`r(k - 1) + 1` lowest points of a colorful tuple lie in `[n]`; a part `σ_j` has `k` of them, among
them its elements in the windows `0` and `d - 1`, at distance at least
`(r - 1)(d - 2) ≥ r(k - 4) + 3`. -/
theorem tcdWitness_wide_weak {r k n t : ℕ} (hr : 2 ≤ r) (hk : 4 ≤ k) (hn : r * (k - 1) ≤ n)
    (ht : t ≤ r * (k - 4) + 3) :
    TcdWitness r {σ | σ ∈ kSets n k ∧ IsWide t σ} (n - r * (k - 1)) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = (r * (k - 1) - 1) / (r - 1) := ⟨_, rfl⟩
  have hrk1 : 1 ≤ r * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hd1 : (r - 1) * d ≤ r * (k - 1) - 1 := by
    rw [hd, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hd2 : r * (k - 1) - 1 < (r - 1) * (d + 1) := hd ▸ Nat.lt_mul_div_succ _ (by omega)
  have hQ : (r - 1) * (d + 1) = (r - 1) * d + (r - 1) := Nat.mul_add_one _ _
  have hRK : r * (k - 1) = r * (k - 4) + 3 * r := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
    rw [show k' + 4 - 1 = k' + 3 by omega, Nat.add_sub_cancel]
    ring
  have hgap : t ≤ (r - 1) * d - (r - 1) - (r - 1) := by omega
  set m := (r - 1) * (d + 1) - r * (k - 1) with hm
  set N := n + m - 1 with hN
  have hnN : n ≤ N + 1 := by omega
  refine ⟨N, d, hnN, affMap (stretchedPts d (N + 1)), by omega,
    (continuous_affMap _).continuousOn, ?_⟩
  intro σ hσ hdisj hmeet
  obtain ⟨S, hSσ, e', c, hc, hS⟩ :=
    exists_isColorfulTuple_of_imagesMeet_affMap_stretched (by omega) hdisj hmeet
  -- the `r(k - 1) + 1` lowest points of the tuple lie in `[n]`
  have hlow : ∀ p : Fin ((r - 1) * (d + 1) + 1), p.val ≤ r * (k - 1) → (e' p).val < n := by
    intro p hp
    by_contra hge
    push Not at hge
    have hv : n < N + 1 := by have := (e' p).isLt; omega
    have hcard := card_le_card_of_injOn (s := Ici p) (t := Ici (⟨n, hv⟩ : Fin (N + 1))) e'
      (fun q hq => by
        simp only [coe_Ici, Set.mem_Ici] at hq ⊢
        exact le_trans (Fin.le_def.mpr hge) (e'.monotone hq))
      e'.injective.injOn
    rw [Fin.card_Ici, Fin.card_Ici] at hcard
    simp only at hcard
    omega
  -- a part with at least `k` of them
  set p₀ : Fin ((r - 1) * (d + 1) + 1) := ⟨r * (k - 1), by omega⟩ with hp₀
  obtain ⟨j, hj⟩ : ∃ j, k ≤ ((Iic p₀).filter fun p => c p = j).card := by
    by_contra h
    push Not at h
    have hsum := card_eq_sum_card_fiberwise (s := Iic p₀) (t := univ) (f := c)
      (fun _ _ => mem_coe.mpr (mem_univ _))
    rw [Fin.card_Iic] at hsum
    have : ∑ b : Fin r, ((Iic p₀).filter fun p => c p = b).card ≤ ∑ _b : Fin r, (k - 1) :=
      sum_le_sum fun b _ => Nat.le_sub_one_of_lt (h b)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    have hp₀v : p₀.val = r * (k - 1) := rfl
    rw [hp₀v] at hsum
    omega
  set S' := ((Iic p₀).filter fun p => c p = j).map e'.toEmbedding with hS'
  have hS'S : S' ⊆ S j := by
    rw [hS j]
    exact map_subset_map.mpr fun p hp => by simp [(mem_filter.mp hp).2]
  have hS'n : ∀ v ∈ S', v.val < n := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hv
    exact hlow p (by simpa [hp₀, Fin.le_def] using (mem_filter.mp hp).1)
  -- its elements in the windows `0` and `d - 1`
  obtain ⟨i₀, hi₀⟩ := (hc ⟨0, by omega⟩).2 j
  obtain ⟨i₁, hi₁⟩ := (hc ⟨d - 1, by omega⟩).2 j
  simp only at hi₀ hi₁
  have hi₀' := i₀.isLt
  have hi₁' := i₁.isLt
  have hd1' : (r - 1) * (d - 1) = (r - 1) * d - (r - 1) := Nat.mul_sub_one _ _
  set a : Fin ((r - 1) * (d + 1) + 1) := ⟨(r - 1) * 0 + i₀.val, _⟩ with ha
  set b : Fin ((r - 1) * (d + 1) + 1) := ⟨(r - 1) * (d - 1) + i₁.val, _⟩ with hb
  have hab : (e' a).val + ((r - 1) * d - (r - 1) - (r - 1)) ≤ (e' b).val := by
    have h := add_le_of_orderEmbedding e' (b.val - a.val) a b (by
      simp only [ha, hb, Nat.mul_zero, Nat.zero_add]
      omega)
    have : (r - 1) * d - (r - 1) - (r - 1) ≤ b.val - a.val := by
      simp only [ha, hb, Nat.mul_zero, Nat.zero_add]
      omega
    omega
  have hcardS : k ≤ S'.card := by rw [hS', card_map]; exact hj
  -- a `t`-wide `k`-subset of `σ j`
  set x := e' a
  set y := e' b
  have hxS : x ∈ S' := by
    refine mem_map_of_mem _ (mem_filter.mpr ⟨mem_Iic.mpr (Fin.le_def.mpr ?_), hi₀⟩)
    simp only [ha, hp₀, Nat.mul_zero, Nat.zero_add]
    omega
  have hyS : y ∈ S' := by
    refine mem_map_of_mem _ (mem_filter.mpr ⟨mem_Iic.mpr (Fin.le_def.mpr ?_), hi₁⟩)
    simp only [hb, hp₀]
    omega
  have hxy : x ≠ y := by
    intro h
    have : x.val = y.val := by rw [h]
    omega
  obtain ⟨U, hU, hUcard⟩ := exists_subset_card_eq (s := S' \ {x, y}) (n := k - 2) (by
    refine le_trans ?_ (le_card_sdiff _ _)
    have : ({x, y} : Finset (Fin (N + 1))).card ≤ 2 := card_le_two
    omega)
  set τ := insert x (insert y U) with hτ
  have hyU : y ∉ U := fun h => by simpa using (mem_sdiff.mp (hU h)).2
  have hxU : x ∉ insert y U := by
    rw [mem_insert]
    rintro (h | h)
    · exact hxy h
    · simpa using (mem_sdiff.mp (hU h)).2
  have hτcard : τ.card = k := by
    rw [hτ, card_insert_of_notMem hxU, card_insert_of_notMem hyU, hUcard]
    omega
  have hτS : τ ⊆ S' := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hxS
    rcases mem_insert.mp hv with rfl | hv
    · exact hyS
    · exact (mem_sdiff.mp (hU hv)).1
  have hlt : ∀ v ∈ τ, v.val < n := fun v hv => hS'n v (hτS hv)
  set e : Fin n ↪ Fin (N + 1) := Fin.castLEEmb hnN
  apply (hσ j).2 τ _ ((hτS.trans hS'S).trans (hSσ j))
  have hpre : (τ.preimage e e.injective.injOn).map e = τ := by
    ext v
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hv
      have hv' : e ⟨v.val, hlt v hv⟩ = v := Fin.ext (by simp [e])
      exact ⟨_, hv'.symm ▸ hv, hv'⟩
  have hxτ : x ∈ τ := mem_insert_self x (insert y U)
  have hyτ : y ∈ τ := mem_insert_of_mem (mem_insert_self y U)
  refine ⟨τ.preimage e e.injective.injOn, ⟨?_, ?_⟩, hpre⟩
  · show (τ.preimage e _).card = k
    rw [← hτcard, ← card_map e, hpre]
  · intro i _ hall
    have hx' : (⟨x.val, hlt x hxτ⟩ : Fin n) ∈ τ.preimage e e.injective.injOn := by
      rw [mem_preimage, show e ⟨x.val, hlt x hxτ⟩ = x from Fin.ext (by simp [e])]
      exact hxτ
    have hy' : (⟨y.val, hlt y hyτ⟩ : Fin n) ∈ τ.preimage e e.injective.injOn := by
      rw [mem_preimage, show e ⟨y.val, hlt y hyτ⟩ = y from Fin.ext (by simp [e])]
      exact hyτ
    have h1 := hall _ hx'
    have h2 := hall _ hy'
    simp only at h1 h2
    omega

/-- **Theorem 5.1 of arXiv:1712.03456 in the case `(r - 1) ∣ (k - 1)`**: for a prime `r`,
`k ≥ 1` with `(r - 1) ∣ (k - 1)`, `n ≥ r k`, a partition `P` of `[n]` into parts of size at most
`r - 1` (the classes of `col`) and an integer `1 ≤ t ≤ r(k - 3) + 2`,
`χ(KG^r(n, k; P)_{t-wide}) = ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem theorem_5_1_of_dvd {r k n t : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hn : r * k ≤ n)
    {ι : Type*} [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1) (hdvd : (r - 1) ∣ (k - 1))
    (ht1 : 1 ≤ t) (ht : (t : ℤ) ≤ r * ((k : ℤ) - 3) + 2) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsTransversal col σ ∧ IsWide t σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hr2 := hr.two_le
  have hk3 : 3 ≤ k := by
    by_contra h
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · push_cast at ht; omega
    · push_cast at ht; omega
  have ht' : t ≤ r * (k - 3) + 2 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    push_cast at ht
    simp only [Nat.add_sub_cancel]
    have : (t : ℤ) ≤ ((r * k' + 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  refine familyChromatic_eq_of_subset_kSets hr2 hk hn (fun _ hσ => hσ.1) fun L hL hcolor => ?_
  refine lemma_2_1 hr col hcol (tcdWitness_wide hr2 hk3
    (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn) hdvd ht') hL
    (hcolor.mono fun σ hσ => ⟨hσ.1.1, hσ.2, hσ.1.2⟩)

/-- **Theorem 5.1 of arXiv:1712.03456 for all `k`, with windows of length `r(k - 4) + 3`**: for a
prime `r`, `k ≥ 1`, `n ≥ r k`, a partition `P` of `[n]` into parts of size at most `r - 1` (the
classes of `col`) and an integer `1 ≤ t ≤ r(k - 4) + 3`,
`χ(KG^r(n, k; P)_{t-wide}) = ⌈(n - r(k - 1)) / (r - 1)⌉`. For `(r - 1) ∣ (k - 1)` this is a
case of `theorem_5_1_of_dvd`; otherwise `k ≥ 4` and the witness is `tcdWitness_wide_weak`. -/
theorem theorem_5_1_weak {r k n t : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hn : r * k ≤ n)
    {ι : Type*} [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1)
    (ht1 : 1 ≤ t) (ht : (t : ℤ) ≤ r * ((k : ℤ) - 4) + 3) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsTransversal col σ ∧ IsWide t σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hr2 := hr.two_le
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  by_cases hdvd : (r - 1) ∣ (k - 1)
  · exact theorem_5_1_of_dvd hr hk hn col hcol hdvd ht1 (by linarith)
  have hk4 := four_le_of_not_dvd hr2 hdvd (le_trans (by exact_mod_cast ht1) ht)
  have ht' : t ≤ r * (k - 4) + 3 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
    push_cast at ht
    simp only [Nat.add_sub_cancel]
    have : (t : ℤ) ≤ ((r * k' + 3 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  refine familyChromatic_eq_of_subset_kSets hr2 hk hn (fun _ hσ => hσ.1) fun L hL hcolor => ?_
  refine lemma_2_1 hr col hcol (tcdWitness_wide_weak hr2 hk4
    (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn) ht') hL
    (hcolor.mono fun σ hσ => ⟨hσ.1.1, hσ.2, hσ.1.2⟩)

/-! ### Corollary 5.2 -/

section Blocks

variable {n : ℕ} (s : Fin n → ℕ)

/-- The number of elements of `[s_1 + ⋯ + s_n]` in the blocks of index below `m`. -/
def blockStart (m : ℕ) : ℕ := ∑ i ∈ univ.filter (fun i : Fin n => i.val < m), s i

theorem blockStart_mono {m m' : ℕ} (h : m ≤ m') : blockStart s m ≤ blockStart s m' :=
  sum_le_sum_of_subset (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega)

theorem blockStart_succ (l : Fin n) : blockStart s (l.val + 1) = blockStart s l.val + s l := by
  unfold blockStart
  rw [show (univ.filter fun i : Fin n => i.val < l.val + 1) =
      insert l (univ.filter fun i : Fin n => i.val < l.val) by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega, sum_insert (by simp), Nat.add_comm]

theorem blockStart_add (j t : ℕ) : blockStart s (j + t) = blockStart s j +
    ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i := by
  unfold blockStart
  rw [← sum_union (disjoint_filter.mpr fun i _ h1 h2 => by omega)]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_union]
  omega

/-- The element `x` lies in its block:
`blockStart (blockCol x) ≤ x < blockStart (blockCol x + 1)`. -/
theorem blockStart_le_and_lt (x : Fin (∑ i, s i)) :
    blockStart s (blockCol s x).val ≤ x.val ∧ x.val < blockStart s ((blockCol s x).val + 1) := by
  set k := finSigmaFinEquiv.symm x with hk
  have hx : x.val = ∑ i : Fin k.1, s (Fin.castLE k.1.2.le i) + k.2 := by
    rw [← finSigmaFinEquiv_apply, hk, Equiv.apply_symm_apply]
  have hsum : ∑ i : Fin k.1, s (Fin.castLE k.1.2.le i) = blockStart s k.1.val := by
    unfold blockStart
    rw [show (∑ i : Fin k.1, s (Fin.castLE k.1.2.le i)) =
        ∑ v ∈ univ.map (Fin.castLEEmb k.1.2.le), s v by rw [sum_map]; rfl]
    refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_map, mem_univ, true_and, mem_filter, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨a, rfl⟩
      simp
    · intro hv
      exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  have hb : blockCol s x = k.1 := rfl
  rw [hb, blockStart_succ, ← hsum, hx]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.2.isLt _⟩

/-- A transversal set whose projection lies in `t` consecutive blocks of total size at most `T`
is not `T`-wide, for `T ≤ s_1 + ⋯ + s_n`. -/
theorem not_isWide_of_image_subset {t T : ℕ} (hT : T ≤ ∑ i, s i) {σ : Finset (Fin (∑ i, s i))}
    {j : ℕ}
    (hwin : ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i ≤ T)
    (hσ : ∀ v ∈ σ.image (blockCol s), j ≤ v.val ∧ v.val < j + t) : ¬ IsWide T σ := by
  intro hwide
  apply hwide (min (blockStart s j) ((∑ i, s i) - T)) (by omega)
  intro x hx
  have hb := hσ _ (mem_image_of_mem _ hx)
  have h1 := blockStart_le_and_lt s x
  have h2 := blockStart_mono s (show j ≤ (blockCol s x).val from hb.1)
  have h3 := blockStart_mono s (show (blockCol s x).val + 1 ≤ j + t by omega)
  have h4 := blockStart_add s j t
  have := x.isLt
  omega

end Blocks

/-- **Corollary 5.2 of arXiv:1712.03456 in the case `(r - 1) ∣ (k - 1)`**, in colorability form:
for a prime `r`, `k ≥ 1` with `(r - 1) ∣ (k - 1)`, `n ≥ k`, `s_i ∈ [r - 1]` and `t ≥ 1` such that
`s_j + ⋯ + s_{j+t-1} ≤ r(k - 3) + 2` for all `t` consecutive indices in `[n]`, the hypergraph
`KG^r_s(n, k)_{t-wide}` has no proper coloring with `L` colors when
`(r - 1) L < ∑ s_i - r(k - 1)`; so
`χ(KG^r_s(n, k)_{t-wide}) ≥ ⌈(∑ s_i - r(k - 1)) / (r - 1)⌉`. -/
theorem corollary_5_2_of_dvd {r k n t L : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (_hn : k ≤ n)
    (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ r - 1) (hdvd : (r - 1) ∣ (k - 1)) (ht1 : 1 ≤ t)
    (hwin : ∀ j, j + t ≤ n →
      ((∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i : ℕ) : ℤ) ≤
        r * ((k : ℤ) - 3) + 2)
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < (∑ i, s i) - r * (k - 1)) :
    ¬ MultiColoringOn r s {σ | σ ∈ kSets n k ∧ IsWide t σ} c := by
  classical
  intro hc
  have hr2 := hr.two_le
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    exact (c ∅).elim0
  have hN : r * k ≤ ∑ i, s i := by
    have : r * k = r * (k - 1) + (r - 1) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
      omega
    have : r - 1 ≤ (r - 1) * L := Nat.le_mul_of_pos_right _ hpos
    omega
  have hcol : ∀ a, (univ.filter fun x => blockCol s x = a).card ≤ r - 1 :=
    fun a => (card_blockCol s a).le.trans (hs a).2
  have hcolor := multiColoringOn_blockCol s hc
  by_cases htn : t ≤ n
  · -- the window `{0, …, t - 1}` gives `k ≥ 3`
    have hk3 : 3 ≤ k := by
      have h0 := hwin 0 (by omega)
      have hmem : (⟨0, by omega⟩ : Fin n) ∈
          univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < 0 + t) := by simp; omega
      have h1 := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hmem
      have h2 := (hs ⟨0, by omega⟩).1
      generalize (∑ i ∈ univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < 0 + t), s i) = S
        at h0 h1
      by_contra h
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> push_cast at h0 <;> omega
    set T := r * (k - 3) + 2 with hT
    have hTN : T ≤ ∑ i, s i := by
      have : r * (k - 3) + 2 ≤ r * k := by
        have := Nat.mul_le_mul_left r (show k - 3 + 1 ≤ k by omega)
        rw [Nat.mul_succ] at this
        omega
      omega
    have hwin' : ∀ j, j + t ≤ n →
        ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i ≤ T := by
      intro j hj
      have h := hwin j hj
      generalize (∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i) = S
        at h ⊢
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      push_cast at h
      simp only [hT, Nat.add_sub_cancel]
      have : (S : ℤ) ≤ ((r * k' + 2 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    refine lemma_2_1 hr (blockCol s) hcol (tcdWitness_wide hr2 hk3
      (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hN) hdvd le_rfl) hL
      (hcolor.mono fun σ hσ => ⟨hσ.2, ?_, ?_⟩)
    · change (σ.image (blockCol s)).card = k
      rw [hσ.2.card_image]
      exact hσ.1.1
    · intro j hj hall
      exact not_isWide_of_image_subset s hTN (hwin' j hj) hall hσ.1.2
  · -- no `t` consecutive elements in `[n]`: every set is `t`-wide
    refine lemma_2_2_lower hr hk hN (blockCol s) hcol hL
      (hcolor.mono fun σ hσ => ⟨hσ.2, ?_, fun j hj => absurd hj (by omega)⟩)
    change (σ.image (blockCol s)).card = k
    rw [hσ.2.card_image]
    exact hσ.1

/-- **The uniform case of Corollary 5.2 of arXiv:1712.03456 for `(r - 1) ∣ (k - 1)`** (its "in
particular"): for a prime `r`, `k ≥ 3` with `(r - 1) ∣ (k - 1)`, `n ≥ k`, `2 ≤ s ≤ r` and
`t = ⌊(r(k - 3) + 2) / (s - 1)⌋ ≥ 1`,
`χ(KG^r_{s-1}(n, k)_{t-wide}) ≥ ⌈((s - 1) n - r(k - 1)) / (r - 1)⌉`, in colorability form. -/
theorem corollary_5_2_uniform_of_dvd {r k n s L : ℕ} (hr : r.Prime) (hk : 3 ≤ k) (hn : k ≤ n)
    (hs : 2 ≤ s) (hsr : s ≤ r) (hdvd : (r - 1) ∣ (k - 1))
    (ht1 : 1 ≤ (r * (k - 3) + 2) / (s - 1)) (c : Finset (Fin n) → Fin L)
    (hL : (r - 1) * L < (s - 1) * n - r * (k - 1)) :
    ¬ MultiColoringOn r (fun _ => s - 1)
      {σ | σ ∈ kSets n k ∧ IsWide ((r * (k - 3) + 2) / (s - 1)) σ} c := by
  classical
  set t := (r * (k - 3) + 2) / (s - 1)
  refine corollary_5_2_of_dvd hr (by omega) hn _ (fun _ => ⟨by omega, by omega⟩) hdvd ht1
    (fun j _ => ?_) c (by simpa [Nat.mul_comm] using hL)
  have hcard : (univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t)).card ≤ t := by
    calc (univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t)).card
        ≤ (range t).card := by
          apply card_le_card_of_injOn (fun i => i.val - j)
          · intro i hi
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simp only [coe_range, Set.mem_Iio]
            omega
          · intro u hu v hv huv
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            exact Fin.ext (by simp only at huv; omega)
      _ = t := card_range t
  have hsum : ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), (s - 1) ≤
      r * (k - 3) + 2 := by
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hcard).trans (Nat.div_mul_le_self _ _)
  generalize (∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), (s - 1)) = S
    at hsum ⊢
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at hsum
  push_cast
  have := Int.ofNat_le.mpr hsum
  push_cast at this
  linarith

/-- **Corollary 5.2 of arXiv:1712.03456 for all `k`, with window sums at most `r(k - 4) + 3`**,
in colorability form: for a prime `r`, `k ≥ 1`, `n ≥ k`, `s_i ∈ [r - 1]` and `t ≥ 1` such that
`s_j + ⋯ + s_{j+t-1} ≤ r(k - 4) + 3` for all `t` consecutive indices in `[n]`, the hypergraph
`KG^r_s(n, k)_{t-wide}` has no proper coloring with `L` colors when
`(r - 1) L < ∑ s_i - r(k - 1)`; so
`χ(KG^r_s(n, k)_{t-wide}) ≥ ⌈(∑ s_i - r(k - 1)) / (r - 1)⌉`. -/
theorem corollary_5_2_weak {r k n t L : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hn : k ≤ n)
    (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ r - 1) (ht1 : 1 ≤ t)
    (hwin : ∀ j, j + t ≤ n →
      ((∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i : ℕ) : ℤ) ≤
        r * ((k : ℤ) - 4) + 3)
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < (∑ i, s i) - r * (k - 1)) :
    ¬ MultiColoringOn r s {σ | σ ∈ kSets n k ∧ IsWide t σ} c := by
  classical
  have hr2 := hr.two_le
  have hrZ : (2 : ℤ) ≤ r := by exact_mod_cast hr2
  by_cases hdvd : (r - 1) ∣ (k - 1)
  · exact corollary_5_2_of_dvd hr hk hn s hs hdvd ht1
      (fun j hj => (hwin j hj).trans (by linarith)) c hL
  intro hc
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · subst h0
    exact (c ∅).elim0
  have hN : r * k ≤ ∑ i, s i := by
    have : r * k = r * (k - 1) + (r - 1) + 1 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
      omega
    have : r - 1 ≤ (r - 1) * L := Nat.le_mul_of_pos_right _ hpos
    omega
  have hcol : ∀ a, (univ.filter fun x => blockCol s x = a).card ≤ r - 1 :=
    fun a => (card_blockCol s a).le.trans (hs a).2
  have hcolor := multiColoringOn_blockCol s hc
  by_cases htn : t ≤ n
  · -- the window `{0, …, t - 1}` gives `k ≥ 4`
    have hk4 : 4 ≤ k := by
      have h0 := hwin 0 (by omega)
      have hmem : (⟨0, by omega⟩ : Fin n) ∈
          univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < 0 + t) := by simp; omega
      have h1 := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hmem
      have h2 := (hs ⟨0, by omega⟩).1
      generalize (∑ i ∈ univ.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < 0 + t), s i) = S
        at h0 h1
      exact four_le_of_not_dvd hr2 hdvd (le_trans (by exact_mod_cast h2.trans h1) h0)
    set T := r * (k - 4) + 3 with hT
    have hTN : T ≤ ∑ i, s i := by
      have : r * (k - 4) + 3 ≤ r * k := by
        have := Nat.mul_le_mul_left r (show k - 4 + 2 ≤ k by omega)
        rw [Nat.mul_add] at this
        omega
      omega
    have hwin' : ∀ j, j + t ≤ n →
        ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i ≤ T := by
      intro j hj
      have h := hwin j hj
      generalize (∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), s i) = S
        at h ⊢
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
      push_cast at h
      simp only [hT, Nat.add_sub_cancel]
      have : (S : ℤ) ≤ ((r * k' + 3 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    refine lemma_2_1 hr (blockCol s) hcol (tcdWitness_wide_weak hr2 hk4
      (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hN) le_rfl) hL
      (hcolor.mono fun σ hσ => ⟨hσ.2, ?_, ?_⟩)
    · change (σ.image (blockCol s)).card = k
      rw [hσ.2.card_image]
      exact hσ.1.1
    · intro j hj hall
      exact not_isWide_of_image_subset s hTN (hwin' j hj) hall hσ.1.2
  · -- no `t` consecutive elements in `[n]`: every set is `t`-wide
    refine lemma_2_2_lower hr hk hN (blockCol s) hcol hL
      (hcolor.mono fun σ hσ => ⟨hσ.2, ?_, fun j hj => absurd hj (by omega)⟩)
    change (σ.image (blockCol s)).card = k
    rw [hσ.2.card_image]
    exact hσ.1

/-- **The uniform case of Corollary 5.2 of arXiv:1712.03456 for all `k`, with
`t = ⌊(r(k - 4) + 3) / (s - 1)⌋`** (its "in particular"): for a prime `r`, `k ≥ 4`, `n ≥ k`,
`2 ≤ s ≤ r` and `t = ⌊(r(k - 4) + 3) / (s - 1)⌋ ≥ 1`,
`χ(KG^r_{s-1}(n, k)_{t-wide}) ≥ ⌈((s - 1) n - r(k - 1)) / (r - 1)⌉`, in colorability form. -/
theorem corollary_5_2_uniform_weak {r k n s L : ℕ} (hr : r.Prime) (hk : 4 ≤ k) (hn : k ≤ n)
    (hs : 2 ≤ s) (hsr : s ≤ r) (ht1 : 1 ≤ (r * (k - 4) + 3) / (s - 1))
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < (s - 1) * n - r * (k - 1)) :
    ¬ MultiColoringOn r (fun _ => s - 1)
      {σ | σ ∈ kSets n k ∧ IsWide ((r * (k - 4) + 3) / (s - 1)) σ} c := by
  classical
  set t := (r * (k - 4) + 3) / (s - 1)
  refine corollary_5_2_weak hr (by omega) hn _ (fun _ => ⟨by omega, by omega⟩) ht1
    (fun j _ => ?_) c (by simpa [Nat.mul_comm] using hL)
  have hcard : (univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t)).card ≤ t := by
    calc (univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t)).card
        ≤ (range t).card := by
          apply card_le_card_of_injOn (fun i => i.val - j)
          · intro i hi
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
            simp only [coe_range, Set.mem_Iio]
            omega
          · intro u hu v hv huv
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
            exact Fin.ext (by simp only at huv; omega)
      _ = t := card_range t
  have hsum : ∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), (s - 1) ≤
      r * (k - 4) + 3 := by
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hcard).trans (Nat.div_mul_le_self _ _)
  generalize (∑ i ∈ univ.filter (fun i : Fin n => j ≤ i.val ∧ i.val < j + t), (s - 1)) = S
    at hsum ⊢
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
  simp only [Nat.add_sub_cancel] at hsum
  push_cast
  have := Int.ofNat_le.mpr hsum
  push_cast at this
  linarith

end ErdosKneser
