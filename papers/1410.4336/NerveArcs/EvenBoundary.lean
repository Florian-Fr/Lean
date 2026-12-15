module

public import NerveArcs.EvenGenerators
public import NerveArcs.CyclicBoundary

/-!
# The facets of the cyclic polytope in the even regime

The first claim of Remark 6.2 of arXiv:1410.4336: for `k/n = l/(l+1)` and `k ≤ n - 2`, the
complex `N(n, k)` contains every maximal face of `∂C_{2l+2}(n)` (an even block set with `l + 1`
blocks, `TopComb.Polytope.IsEvenBlockSet`) except the rotations `gⁱΔ` of the simplex `Δ` of
Section 6, which are facets of `∂C_{2l+2}(n)` and not faces of `N(n, k)`.

* `NerveArcs.isEvenBlockSet_rot_delta`: `gⁱΔ` is an even block set with `l + 1` blocks.
* `NerveArcs.remark_6_2`: an even block set with `l + 1` blocks is a face of `N(n, k)` exactly
  when it is not a rotation of `Δ`.

The proof follows the gap argument of Lemma 5.8: if an even block set `σ = s ∪ (s + 1)` is not a
face, every window of `n - k - 1` consecutive vertices meets `σ`, so each block start `x ∈ s` has
another block start among `x + 1, …, x + (n - k)`. The `l + 1` gaps then add up to
`n = (l + 1)(n - k)`, so all of them are `n - k`, and `s` is a rotation of `{0, n-k, …, l(n-k)}`.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Polytope TopComb.Nerve TopComb.Nerve.Circular
open Fin.NatCast Fin.CommRing

namespace NerveArcs

variable {n k l : ℕ} [NeZero n]

theorem image_rot_mem_nerveComplex_iff (i : ℤ) {s : Finset (Fin n)} :
    s.image (rot n i) ∈ nerveComplex n k ↔ s ∈ nerveComplex n k := by
  have key : ∀ (j : ℤ) {t : Finset (Fin n)}, t ∈ nerveComplex n k →
      t.image (rot n j) ∈ nerveComplex n k := fun j t ht => by
    rcases image_rot_mem (k := k) j (Or.inr ht) with h | h
    · exact absurd h (Finset.image_nonempty.2 (mem_nerveComplex_iff.1 ht).1).ne_empty
    · exact h
  refine ⟨fun h => ?_, key i⟩
  have := key (-i) h
  rwa [Finset.image_image, rot_comp, neg_add_cancel, rot_zero, Finset.image_id] at this

/-- `a - b` for natural numbers below `n`. -/
theorem val_natCast_sub_natCast {a b : ℕ} (ha : a < n) (hb : b < n) :
    (((a : Fin n) - (b : Fin n)) : Fin n).val = if b ≤ a then a - b else a + n - b := by
  rw [Fin.val_sub, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs with h
  · rw [show n - b + a = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

section Regime

variable {q : ℕ} (hn : n = k + q) (hk : k = l * q) (hq : 2 ≤ q)
include hn hk hq

/-- The block starts `j (n - k) + i`, `j ≤ l`, of the rotation `gⁱΔ`. -/
def blockStarts (n q l : ℕ) [NeZero n] (c : Fin n) : Finset (Fin n) :=
  (range (l + 1)).image fun j => ((j * q : ℕ) : Fin n) + c

omit hq in
theorem natCast_mul_injective {j j' : ℕ} (hj : j ≤ l) (hj' : j' ≤ l) (hq0 : 0 < q)
    (h : ((j * q : ℕ) : Fin n) = ((j' * q : ℕ) : Fin n)) : j = j' := by
  have := congrArg Fin.val h
  rw [val_natCast_mul hn hk hj hq0, val_natCast_mul hn hk hj' hq0] at this
  exact Nat.eq_of_mul_eq_mul_right hq0 this

theorem card_blockStarts (c : Fin n) : (blockStarts n q l c).card = l + 1 := by
  rw [blockStarts, card_image_of_injOn, card_range]
  intro j hj j' hj' h
  simp only [coe_range, Set.mem_Iio] at hj hj'
  exact natCast_mul_injective hn hk (by omega) (by omega) (by omega) (add_right_cancel h)

theorem mem_blockStarts_add_one {c x : Fin n} (hx : x ∈ blockStarts n q l c) :
    x + 1 ∉ blockStarts n q l c := by
  simp only [blockStarts, mem_image, mem_range] at hx ⊢
  rintro ⟨j', hj', hx'⟩
  obtain ⟨j, hj, rfl⟩ := hx
  have h1 : ((j * q + 1 : ℕ) : Fin n) = ((j' * q : ℕ) : Fin n) := by
    push_cast at hx' ⊢
    linear_combination -hx'
  have := congrArg Fin.val h1
  rw [val_natCast_mul_add hn hk (by omega) (by omega), val_natCast_mul hn hk (by omega)
    (by omega)] at this
  have := congrArg (· % q) this
  simp only [Nat.mul_mod_left] at this
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem image_rot_deltaSet (i : ℤ) :
    (deltaList n k l).toFinset.image (rot n i) =
      blockStarts n q l (i : Fin n) ∪ (blockStarts n q l (i : Fin n)).image (· + 1) := by
  ext x
  simp only [mem_image, List.mem_toFinset, mem_union, blockStarts, mem_range, rot_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj, h | h⟩ := (mem_deltaList hn hk hq).1 hy
    · refine Or.inl ⟨j, by omega, ?_⟩
      rw [Fin.ext_iff.2 (h.trans (val_natCast_mul hn hk hj (by omega)).symm)]
    · refine Or.inr ⟨_, ⟨j, by omega, rfl⟩, ?_⟩
      rw [Fin.ext_iff.2 (h.trans (val_natCast_mul_add hn hk hj (by omega)).symm)]
      push_cast
      ring
  · rintro (⟨j, hj, rfl⟩ | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · exact ⟨_, (mem_deltaList hn hk hq).2 ⟨j, by omega, Or.inl
        (val_natCast_mul hn hk (by omega) (by omega))⟩, rfl⟩
    · refine ⟨((j * q + 1 : ℕ) : Fin n), (mem_deltaList hn hk hq).2 ⟨j, by omega, Or.inr
        (val_natCast_mul_add hn hk (by omega) (by omega))⟩, ?_⟩
      push_cast
      ring

/-- The rotation `gⁱΔ` is a facet of `∂C_{2l+2}(n)`: an even block set with `l + 1` blocks. -/
theorem isEvenBlockSet_rot_delta (i : ℤ) :
    IsEvenBlockSet (l + 1) ((deltaList n k l).toFinset.image (rot n i)) :=
  ⟨_, card_blockStarts hn hk hq _, fun _ hx => mem_blockStarts_add_one hn hk hq hx,
    image_rot_deltaSet hn hk hq i⟩

/-- If an even block set `s ∪ (s + 1)` is not a face, every block start `x ∈ s` has another one
among `x + 1, …, x + (n - k)`. -/
theorem exists_next_of_notMem {s : Finset (Fin n)}
    (hσ : s ∪ s.image (· + 1) ∉ nerveComplex n k) {x : Fin n} (hx : x ∈ s) :
    ∃ j, 1 ≤ j ∧ j ≤ q ∧ x + (j : Fin n) ∈ s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine ⟨q, by omega, le_rfl, ?_⟩
    rwa [show ((q : ℕ) : Fin n) = 0 by rw [show q = n by omega]; simp, add_zero]
  by_contra hno
  push Not at hno
  apply hσ
  rw [mem_nerveComplex_iff]
  refine ⟨⟨x, mem_union_left _ hx⟩, x + ((q + 1 : ℕ) : Fin n), fun y hy => ?_⟩
  have hql : q + 1 < n := by
    have := mul_le_mul_of_le (q := q) (show 1 ≤ l by omega)
    omega
  rw [mem_cyclicInterval_iff_val_sub]
  set t := (y - x).val with ht
  have hy' : y = x + (t : Fin n) := eq_add_val_sub x y
  have htn : t < n := (y - x).isLt
  -- `y` is not in the window `x + 2, …, x + q`
  have hwin : ¬ (2 ≤ t ∧ t ≤ q) := by
    rintro ⟨h2, hq'⟩
    rcases mem_union.1 hy with hys | hys
    · exact hno t (by omega) hq' (hy' ▸ hys)
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hys
      refine hno (t - 1) (by omega) (by omega) ?_
      have : x + ((t - 1 : ℕ) : Fin n) = w := by
        have h1 : ((t : ℕ) : Fin n) = ((t - 1 : ℕ) : Fin n) + 1 := by
          have : ((t : ℕ) : Fin n) = ((t - 1 + 1 : ℕ) : Fin n) := by congr 1; omega
          rw [this, Nat.cast_succ]
        rw [h1, ← add_assoc] at hy'
        exact add_right_cancel hy'.symm
      rwa [this]
  have : y - (x + ((q + 1 : ℕ) : Fin n)) = (t : Fin n) - ((q + 1 : ℕ) : Fin n) := by
    rw [hy']
    ring
  rw [this, val_natCast_sub_natCast htn hql]
  split_ifs <;> omega

omit hq in
/-- The counting step: if each of the `l + 1` block starts has another one within distance
`n - k`, the gaps are all `n - k`, so `s` is closed under `x ↦ x + (n - k)`. -/
theorem add_mem_of_forall_exists_next {s : Finset (Fin n)} (hs : s.card = l + 1)
    (hnext : ∀ x ∈ s, ∃ j, 1 ≤ j ∧ j ≤ q ∧ x + (j : Fin n) ∈ s) {x : Fin n} (hx : x ∈ s) :
    x + (q : Fin n) ∈ s := by
  classical
  have hex : ∀ y ∈ s, ∃ j : ℕ, 1 ≤ j ∧ y + (j : Fin n) ∈ s := fun y hy => by
    obtain ⟨j, hj, -, h⟩ := hnext y hy
    exact ⟨j, hj, h⟩
  let d : Fin n → ℕ := fun y => if hy : y ∈ s then Nat.find (hex y hy) else 0
  have hd : ∀ y (hy : y ∈ s), 1 ≤ d y ∧ d y ≤ q ∧ y + (d y : Fin n) ∈ s ∧
      ∀ j, 1 ≤ j → j < d y → y + (j : Fin n) ∉ s := by
    intro y hy
    simp only [d, hy, ↓reduceDIte]
    obtain ⟨j, hj1, hjq, hjs⟩ := hnext y hy
    refine ⟨(Nat.find_spec (hex y hy)).1, (Nat.find_min' _ ⟨hj1, hjs⟩).trans hjq,
      (Nat.find_spec (hex y hy)).2, fun j hj1 hj => ?_⟩
    exact fun h => Nat.find_min (hex y hy) hj ⟨hj1, h⟩
  have hsne : s.Nonempty := ⟨x, hx⟩
  -- the arcs `[y, y + d y)` with `y ∈ s` cover `ℤ/n`
  have hcover : (univ : Finset (Fin n)) ⊆
      s.biUnion fun y => (range (d y)).image fun j : ℕ => y + (j : Fin n) := by
    intro v _
    obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun y => (v - y).val) hsne
    rw [mem_biUnion]
    refine ⟨y, hy, mem_image.2 ⟨(v - y).val, mem_range.2 ?_, by simp⟩⟩
    by_contra hge
    push Not at hge
    obtain ⟨hd1, -, hds, -⟩ := hd y hy
    have hdn : d y < n := lt_of_le_of_lt hge (v - y).isLt
    have hval : ((d y : ℕ) : Fin n).val = d y := by
      rw [Fin.val_natCast, Nat.mod_eq_of_lt hdn]
    have hle : ((d y : ℕ) : Fin n) ≤ v - y := by
      rw [Fin.le_iff_val_le_val, hval]
      exact hge
    have := hmin _ hds
    rw [sub_add_eq_sub_sub, Fin.sub_val_of_le hle, hval] at this
    omega
  have h1 := card_le_card hcover
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := h1.trans (card_biUnion_le.trans (sum_le_sum fun y _ => card_image_le))
  simp only [card_range] at h2
  by_contra hxq
  have hlt : d x < q := by
    obtain ⟨-, hdq, hds, -⟩ := hd x hx
    refine lt_of_le_of_ne hdq fun h => hxq ?_
    rwa [← h]
  have h3 : ∑ y ∈ s, d y < ∑ y ∈ s, q :=
    sum_lt_sum (fun y hy => (hd y hy).2.1) ⟨x, hx, hlt⟩
  rw [sum_const, hs, smul_eq_mul] at h3
  have : (l + 1) * q = n := by rw [hn, hk]; ring
  omega

/-- `remark_6_2` with `q = n - k`. -/
theorem remark_6_2_aux {σ : Finset (Fin n)} (hσ : IsEvenBlockSet (l + 1) σ) :
    σ ∈ nerveComplex n k ↔ ∀ i : ℤ, σ ≠ (deltaList n k l).toFinset.image (rot n i) := by
  constructor
  · rintro hmem i rfl
    rw [image_rot_mem_nerveComplex_iff] at hmem
    exact deltaSet_notMem hn hk hq hmem
  · intro hne
    by_contra hnot
    obtain ⟨s, hs, hcons, rfl⟩ := hσ
    have hclosed : ∀ x ∈ s, x + (q : Fin n) ∈ s := fun x hx =>
      add_mem_of_forall_exists_next hn hk hs
        (fun y hy => exists_next_of_notMem hn hk hq hnot hy) hx
    obtain ⟨a, ha⟩ : s.Nonempty := card_pos.1 (by omega)
    have hsub : blockStarts n q l a ⊆ s := by
      intro y hy
      simp only [blockStarts, mem_image, mem_range] at hy
      obtain ⟨j, -, rfl⟩ := hy
      induction j with
      | zero => simpa using ha
      | succ j ih =>
        have := hclosed _ ih
        rw [show (((j + 1) * q : ℕ) : Fin n) + a = ((j * q : ℕ) : Fin n) + a + (q : Fin n) by
          push_cast
          ring]
        exact this
    have heq : blockStarts n q l a = s :=
      eq_of_subset_of_card_le hsub (by rw [hs, card_blockStarts hn hk hq])
    apply hne (a.val : ℤ)
    rw [image_rot_deltaSet hn hk hq, Int.cast_natCast, Fin.cast_val_eq_self, heq]

end Regime

/-- **Remark 6.2 of arXiv:1410.4336, first claim.** Suppose `k/n = l/(l+1)` for some `l ≥ 0`, and
`k ≤ n - 2`. Then `N(n, k)` contains every maximal face of `∂C_{2l+2}(n)` (an even block set with
`l + 1` blocks) except the rotations `gⁱΔ` of the simplex `Δ` of Section 6, which are maximal
faces of `∂C_{2l+2}(n)` (`isEvenBlockSet_rot_delta`) and not faces of `N(n, k)`. -/
theorem remark_6_2 (h : k * (l + 1) = l * n) (hk : k + 2 ≤ n) {σ : Finset (Fin n)}
    (hσ : IsEvenBlockSet (l + 1) σ) :
    σ ∈ nerveComplex n k ↔ ∀ i : ℤ, σ ≠ (deltaList n k l).toFinset.image (rot n i) := by
  obtain ⟨-, hn, hk'⟩ := regime_eq' h
  exact remark_6_2_aux hn hk' (by omega) hσ

end NerveArcs
