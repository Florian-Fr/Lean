module

public import TopComb.Kneser.StableCount
public import TopComb.Kneser.StableVector

/-!
# A reduction for the chromatic number of `3`-stable Kneser graphs

The Kneser graph of the `3`-stable `k`-subsets of `[n]` has a proper coloring with `n - 3k + 3`
colors. This module shows that the chromatic number has this value if the intersecting families of
`3`-stable `k`-sets without a common point are small, following Section 4 of arXiv:2607.12912. All
statements hold for every `k ≥ 1` and `n ≥ 3k`.

* `StableKneser.exists_notMem_of_proper`: in a proper coloring with at most `n - 3k + 2` colors no
  color class has a common point; in particular every color occurs.
* `StableKneser.familyChromatic_threeStable_of_weight`: the chromatic number is `n - 3k + 3` if for
  some weights on the sets every intersecting family without a common point has less than the
  `(n - 3k + 2)`-th part of the total weight.
* `StableKneser.familyChromatic_threeStable_of_card`: the case of equal weights, Lemma 4.1 of
  arXiv:2607.12912.

If all sets of one color contain the point `x`, remove `x` from the cycle. The sets of the remaining
path that are stable for the vector `(3, …, 3, 2)` are `3`-stable on the cycle, since the arc
around `x` becomes longer by one. They need `(n - 1) - 3k + 3` colors by
`not_familyColorable_isVectorStable_three`, but only `n - 3k + 1` colors are left.
-/

@[expose] public section

open Finset

namespace TopComb.StableKneser

variable {n k : ℕ}

/-- In a set that is stable for the vector `(3, …, 3, 2)` any two elements differ by at least three,
and the arc around the end has length at least two. -/
theorem le_of_isVectorStable_three {σ : Finset (Fin n)} (h : IsVectorStable (threeVector k) σ)
    {i j : Fin n} (hi : i ∈ σ) (hj : j ∈ σ) (hij : i < j) :
    i.val + 3 ≤ j.val ∧ j.val + 2 ≤ n + i.val := by
  obtain ⟨a, ha, rfl, h1, h2⟩ := isVectorStable_iff.1 h
  obtain ⟨p, -, rfl⟩ := mem_image.1 hi
  obtain ⟨q, -, rfl⟩ := mem_image.1 hj
  have hpq : p.val < q.val := ha.lt_iff_lt.1 hij
  have hq := q.isLt
  constructor
  · have h3 := h1 p ⟨p + 1, by omega⟩ rfl
    have h4 : a ⟨p + 1, by omega⟩ ≤ a q := ha.monotone (Fin.le_def.2 hpq)
    have h5 := Fin.le_def.1 h4
    rw [threeVector, ite_eq_right (by omega)] at h3
    exact h3.trans h5
  · have h3 := h2 ⟨0, by omega⟩ ⟨k - 1, by omega⟩ rfl (Nat.sub_add_cancel (by omega))
    have h4 : a ⟨0, by omega⟩ ≤ a p := ha.monotone (Fin.le_def.2 (Nat.zero_le _))
    have h5 : a q ≤ a ⟨k - 1, by omega⟩ :=
      ha.monotone (Fin.le_def.2 (by change q.val ≤ k - 1; omega))
    have h6 := Fin.le_def.1 h4
    have h7 := Fin.le_def.1 h5
    rw [threeVector, ite_eq_left (Nat.sub_add_cancel (by omega))] at h3
    omega

/-- The path `[m]` as the cycle `[m + 1]` without the point `x`, beginning after `x`. -/
def cutEmbedding {m : ℕ} (x : Fin (m + 1)) : Fin m ↪ Fin (m + 1) where
  toFun y := if h : x.val + 1 + y.val ≤ m then ⟨x + 1 + y, by omega⟩
    else ⟨x + y - m, by have := x.isLt; have := y.isLt; omega⟩
  inj' y z h := by
    have hy := y.isLt
    have hz := z.isLt
    have hx := x.isLt
    refine Fin.ext ?_
    dsimp only at h
    split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega

theorem val_cutEmbedding {m : ℕ} (x : Fin (m + 1)) (y : Fin m) :
    (cutEmbedding x y).val =
      if x.val + 1 + y.val ≤ m then x.val + 1 + y.val else x.val + y.val - m := by
  change (dite _ _ _ : Fin (m + 1)).val = _
  split_ifs <;> rfl

theorem notMem_map_cutEmbedding {m : ℕ} (x : Fin (m + 1)) (σ : Finset (Fin m)) :
    x ∉ σ.map (cutEmbedding x) := by
  intro h
  obtain ⟨y, -, hy⟩ := mem_map.1 h
  have h1 := congrArg Fin.val hy
  rw [val_cutEmbedding] at h1
  have := y.isLt
  split_ifs at h1 <;> omega

/-- Sets of the path that are stable for the vector `(3, …, 3, 2)` are `3`-stable on the cycle with
one more point. -/
theorem map_cutEmbedding_mem_stableSets {m : ℕ} (x : Fin (m + 1)) {σ : Finset (Fin m)}
    (h : IsVectorStable (threeVector k) σ) : σ.map (cutEmbedding x) ∈ stableSets 3 (m + 1) k := by
  refine mem_stableSets.2 ⟨by rw [card_map, h.card_eq], isStable_iff.2 fun i hi j hj hij => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hi
  obtain ⟨z, hz, rfl⟩ := mem_map.1 hj
  have hyz : y ≠ z := fun h => hij.ne (h ▸ rfl)
  have h1 := Fin.lt_def.1 hij
  have h2 := y.isLt
  have h3 := z.isLt
  have h4 := x.isLt
  rw [val_cutEmbedding, val_cutEmbedding] at *
  rcases lt_or_gt_of_ne hyz with h5 | h5
  · have h6 := le_of_isVectorStable_three h hy hz h5
    split_ifs at * <;> omega
  · have h6 := le_of_isVectorStable_three h hz hy h5
    split_ifs at * <;> omega

/-- **No color class is a star** (Section 4 of arXiv:2607.12912). In a proper coloring of the
Kneser graph of the `3`-stable `k`-subsets of `[n]`, `n ≥ 3k`, with `c ≤ n - 3k + 2` colors, no
color class has a common point: for every color and every point some set of this color misses the
point. In particular every color occurs. -/
theorem exists_notMem_of_proper (hk : 1 ≤ k) (hn : 3 * k ≤ n) {c : ℕ} (hc : c + 3 * k ≤ n + 2)
    {col : Finset (Fin n) → ℕ} (hcol : ∀ σ ∈ stableSets 3 n k, col σ < c)
    (hproper : ∀ σ ∈ stableSets 3 n k, ∀ τ ∈ stableSets 3 n k, Disjoint σ τ → col σ ≠ col τ)
    {i : ℕ} (hi : i < c) (x : Fin n) : ∃ σ ∈ stableSets 3 n k, col σ = i ∧ x ∉ σ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra! hstar
  -- the color `i` is free on the sets that miss `x`
  refine not_familyColorable_isVectorStable_three (n := m) (c := c - 1) hk hn (by omega)
    ⟨fun σ => if col (σ.map (cutEmbedding x)) < i then col (σ.map (cutEmbedding x))
      else col (σ.map (cutEmbedding x)) - 1, fun σ hσ => ?_, fun σ hσ hd => ⟨0, 1, ?_⟩⟩
  · have h1 := map_cutEmbedding_mem_stableSets x hσ
    have h2 := hcol _ h1
    have h3 : col (σ.map (cutEmbedding x)) ≠ i := fun h =>
      notMem_map_cutEmbedding x _ (hstar _ h1 h)
    dsimp only
    split_ifs <;> omega
  · have h1 (j) := map_cutEmbedding_mem_stableSets x (hσ j)
    have h2 (j) : col ((σ j).map (cutEmbedding x)) ≠ i := fun h =>
      notMem_map_cutEmbedding x _ (hstar _ (h1 j) h)
    have h3 := hproper _ (h1 0) _ (h1 1) ((disjoint_map _).2 (hd 0 1 (by decide)))
    have h4 := h2 0
    have h5 := h2 1
    dsimp only
    split_ifs <;> omega

/-- The `3`-stable `k`-subsets of `[n]` have a proper coloring with `n - 3k + 3` colors: the least
element of such a set is one of the first `n - 3k + 3` elements. -/
theorem familyColorable_threeStable (hk : 1 ≤ k) :
    FamilyColorable 2 (n + 3 - 3 * k) {σ | σ ∈ kSets n k ∧ IsStable 3 σ} := by
  refine familyColorable_two_of_exists_lt fun σ hσ => ?_
  obtain ⟨hcard, hst⟩ := hσ
  rw [mem_kSets] at hcard
  rw [isStable_iff] at hst
  let a := σ.orderEmbOfFin hcard
  have h1 : ∀ m (hm : m < k), (a ⟨0, hk⟩).val + 3 * m ≤ a ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 := (hst _ (σ.orderEmbOfFin_mem hcard ⟨m, by omega⟩) _
        (σ.orderEmbOfFin_mem hcard ⟨m + 1, hm⟩)
        ((σ.orderEmbOfFin hcard).lt_iff_lt.2 (Fin.lt_def.2 (Nat.lt_succ_self m)))).1
      change (a ⟨m, _⟩).val + 3 ≤ (a ⟨m + 1, _⟩).val at h3
      omega
  have h2 := h1 (k - 1) (by omega)
  have h3 := (a ⟨k - 1, by omega⟩).isLt
  exact ⟨a ⟨0, hk⟩, σ.orderEmbOfFin_mem hcard _, by omega⟩

/-- **Reduction to families without a common point, with weights** (after Lemma 4.1 of
arXiv:2607.12912). Let `k ≥ 1`, `n ≥ 3k`, and let `ω` be weights on the `k`-subsets of `[n]` such
that every intersecting family `C` of `3`-stable `k`-sets without a common point satisfies
`(n - 3k + 2) ω(C) < ω(all 3-stable k-sets)`. Then the Kneser graph of the `3`-stable `k`-subsets of
`[n]` has chromatic number `n - 3k + 3`. -/
theorem familyChromatic_threeStable_of_weight (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    (ω : Finset (Fin n) → ℕ)
    (h : ∀ C ⊆ stableSets 3 n k, (C : Set (Finset (Fin n))).Intersecting →
      (∀ x, ∃ σ ∈ C, x ∉ σ) → (n - 3 * k + 2) * ∑ σ ∈ C, ω σ < ∑ σ ∈ stableSets 3 n k, ω σ) :
    familyChromatic 2 {σ | σ ∈ kSets n k ∧ IsStable 3 σ} = n - 3 * k + 3 := by
  have hne : (∅ : Finset (Fin n)) ∉ {σ | σ ∈ kSets n k ∧ IsStable 3 σ} := fun h => by
    have := mem_kSets.1 h.1
    rw [card_empty] at this
    omega
  refine le_antisymm (familyChromatic_le ?_) (le_familyChromatic le_rfl hne fun c hc => ?_)
  · rw [show n - 3 * k + 3 = n + 3 - 3 * k by omega]
    exact familyColorable_threeStable hk
  by_contra! hlt
  obtain ⟨col, hcol, hp⟩ := hc.mono_colors (l := n - 3 * k + 2) (by omega)
  have hcol' : ∀ σ ∈ stableSets 3 n k, col σ < n - 3 * k + 2 := fun σ hσ =>
    hcol σ (mem_stableSets.1 hσ)
  have hproper : ∀ σ ∈ stableSets 3 n k, ∀ τ ∈ stableSets 3 n k, Disjoint σ τ →
      col σ ≠ col τ := by
    intro σ hσ τ hτ hd heq
    obtain ⟨i, j, hij⟩ := hp ![σ, τ]
      (fun i => by fin_cases i; exacts [mem_stableSets.1 hσ, mem_stableSets.1 hτ])
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij])
    fin_cases i <;> fin_cases j
    exacts [hij rfl, hij heq, hij heq.symm, hij rfl]
  -- the total weight is the sum of the weights of the color classes
  have hsum : ∑ σ ∈ stableSets 3 n k, ω σ = ∑ i ∈ range (n - 3 * k + 2),
      ∑ σ ∈ (stableSets 3 n k).filter (fun σ => col σ = i), ω σ :=
    (sum_fiberwise_of_maps_to (fun σ hσ => mem_range.2 (hcol' σ hσ)) _).symm
  have hclass : ∀ i ∈ range (n - 3 * k + 2), (n - 3 * k + 2) *
      ∑ σ ∈ (stableSets 3 n k).filter (fun σ => col σ = i), ω σ <
        ∑ σ ∈ stableSets 3 n k, ω σ := by
    intro i hi
    refine h _ (filter_subset _ _) (fun σ hσ τ hτ hd => ?_) fun x => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      obtain ⟨h3, h4⟩ := mem_filter.1 hτ
      exact hproper σ h1 τ h3 hd (h2.trans h4.symm)
    · obtain ⟨σ, h1, h2, h3⟩ := exists_notMem_of_proper hk hn (by omega) hcol' hproper
        (mem_range.1 hi) x
      exact ⟨σ, mem_filter.2 ⟨h1, h2⟩, h3⟩
  have h1 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hclass
  rw [← mul_sum, ← hsum, sum_const, card_range, smul_eq_mul] at h1
  exact lt_irrefl _ h1

/-- **The reduction lemma** (Lemma 4.1 of arXiv:2607.12912). Let `k ≥ 1` and `n ≥ 3k`, and suppose
that every intersecting family `C` of `3`-stable `k`-subsets of `[n]` without a common point
satisfies `|C| < n / (k (n - 3k + 2)) * C(n - 2k - 1, k - 1)`. Then the Kneser graph of the
`3`-stable `k`-subsets of `[n]` has chromatic number `n - 3k + 3`. -/
theorem familyChromatic_threeStable_of_card (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    (h : ∀ C ⊆ stableSets 3 n k, (C : Set (Finset (Fin n))).Intersecting →
      (∀ x, ∃ σ ∈ C, x ∉ σ) →
        k * (n - 3 * k + 2) * C.card < n * (n - 2 * k - 1).choose (k - 1)) :
    familyChromatic 2 {σ | σ ∈ kSets n k ∧ IsStable 3 σ} = n - 3 * k + 3 := by
  refine familyChromatic_threeStable_of_weight hk hn (fun _ => 1) fun C hC hint hstar => ?_
  have h1 := h C hC hint hstar
  rw [← mul_card_stableSets_three hk hn, mul_assoc] at h1
  simpa using lt_of_mul_lt_mul_left h1 (Nat.zero_le k)

/-- The chromatic number of the Kneser graph, as a graph, from the number of colors of the
family. -/
theorem chromaticNumber_threeStable_eq (hk : 1 ≤ k) {c : ℕ}
    (h : familyChromatic 2 {σ : Finset (Fin n) | σ ∈ kSets n k ∧ IsStable 3 σ} = c) :
    (kneserGraph {σ : Finset (Fin n) | σ ∈ kSets n k ∧ IsStable 3 σ}).chromaticNumber = c := by
  have hne : (∅ : Finset (Fin n)) ∉ {σ | σ ∈ kSets n k ∧ IsStable 3 σ} := fun h => by
    have := mem_kSets.1 h.1
    rw [card_empty] at this
    omega
  refine le_antisymm ?_ (SimpleGraph.le_chromaticNumber_iff_colorable.2 fun m hm => ?_)
  · exact ((familyColorable_two_iff hne).1
      (h ▸ familyColorable_familyChromatic le_rfl hne)).chromaticNumber_le
  · exact_mod_cast h ▸ familyChromatic_le ((familyColorable_two_iff hne).2 hm)

end TopComb.StableKneser
