module

public import TopComb.Kneser.Greedy
public import TopComb.Kneser.Defect
public import TopComb.Kneser.Stretched

/-!
# The Alon–Frankl–Lovász bound

The chromatic number `⌈(n - r(k - 1)) / (r - 1)⌉` of the Kneser hypergraph `KG^r(n, k)` of the
`k`-element subsets of `[n]` (Theorem 2.2 of arXiv:1710.09434):

* `familyColorable_kSets`: the upper bound for every `r ≥ 2`, by the greedy coloring: the sets
  meeting the first `(r - 1)(m - 1)` elements get the block of `r - 1` elements of one of their
  elements, and the remaining sets lie in fewer than `r k` elements and get one further color;
* `tcdWitness_kSets`: `n - r(k - 1) ≤ tcd^r` of the `k`-element sets, witnessed by the complex
  with missing faces the `k`-element subsets of `[n]`, with free additional vertices, and the
  affine map onto the stretched moment curve (the proof of Theorem 2.2 of arXiv:1710.09434);
* `familyChromatic_kSets_of_isPrimePow`: the chromatic number for prime powers `r`;
* `familyChromatic_eq_of_subset_kSets`: the chromatic number of a subfamily of the `k`-element sets
  for which the lower bound holds.

The natural-number ceiling `⌈a / (r - 1)⌉` is written `(a + r - 2) / (r - 1)`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {r n k : ℕ}

/-- The ceiling `(a + p - 1) / p` is at least `a / p`. -/
theorem le_mul_ceil_div {a p : ℕ} (hp : 0 < p) : a ≤ p * ((a + p - 1) / p) := by
  have h1 := Nat.div_add_mod (a + p - 1) p
  have h2 := Nat.mod_lt (a + p - 1) hp
  omega

/-- **The Alon–Frankl–Lovász upper bound**: for `r ≥ 2`, `k ≥ 1` and `n ≥ r k`, the
`k`-element subsets of `[n]` have a proper coloring with `⌈(n - r(k - 1)) / (r - 1)⌉` colors
(Theorem 2.2 of arXiv:1710.09434; a greedy coloring). -/
theorem familyColorable_kSets (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    FamilyColorable r ((n - r * (k - 1) + r - 2) / (r - 1)) (kSets n k) := by
  classical
  have hp : 0 < r - 1 := by omega
  set a := n - r * (k - 1) with ha
  set m := (a + r - 2) / (r - 1) with hm
  have hrk : r * k = r * (k - 1) + r := by
    rw [← Nat.mul_succ]; congr 1; omega
  have ha_ge : r ≤ a := by omega
  have hceil : a ≤ (r - 1) * m := by
    have := le_mul_ceil_div (a := a) hp
    rwa [show a + (r - 1) - 1 = a + r - 2 by omega] at this
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.mul_zero] at hceil
      omega
    · exact h
  set B := (r - 1) * (m - 1) with hB
  have hBm : B + (r - 1) = (r - 1) * m := by
    rw [hB, ← Nat.mul_succ]; congr 1; omega
  -- the sets meeting the first `B` elements
  have h₁ : FamilyColorable r (m - 1)
      {σ | σ ∈ kSets n k ∧ ∃ v ∈ σ, v.val < B} := by
    apply familyColorable_of_meets_finset hr (univ.filter fun v : Fin n => v.val < B)
    · rw [Fin.card_filter_val_lt]
      exact min_le_right _ _
    · rintro σ ⟨-, v, hv, hvB⟩
      exact ⟨v, hv, by simp [hvB]⟩
  -- the remaining sets lie in fewer than `r k` elements
  have h₂ : FamilyColorable r 1 {σ | σ ∈ kSets n k ∧ ∀ v ∈ σ, B ≤ v.val} := by
    apply familyColorable_one_iff.mpr
    intro σ hσ hd
    set T := univ.filter fun v : Fin n => B ≤ v.val
    have hT : T.card + B ≤ n := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun v : Fin n => B ≤ v.val)
      have hlow : (univ.filter fun v : Fin n => ¬ B ≤ v.val).card = min n B := by
        simp only [not_le]
        exact Fin.card_filter_val_lt
      rw [hlow, card_univ, Fintype.card_fin] at h
      change T.card + min n B = n at h
      have : B ≤ n := by
        have : (r - 1) * m ≤ a + r - 2 := by
          have := Nat.div_mul_le_self (a + r - 2) (r - 1)
          rw [Nat.mul_comm]; exact this
        omega
      rw [min_eq_right this] at h
      omega
    have hsub : univ.biUnion σ ⊆ T := by
      intro v hv
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp hv
      simpa [T] using (hσ i).2 v hvi
    have hsum : ∑ i, (σ i).card ≤ T.card := by
      rw [← card_biUnion (fun i _ j _ hij => hd i j hij)]
      exact card_le_card hsub
    have hk' : ∑ i : Fin r, (σ i).card = r * k := by
      simp only [show ∀ i, (σ i).card = k from fun i => (hσ i).1, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    omega
  have hU := h₁.union h₂
  rw [Nat.sub_add_cancel hm1] at hU
  refine hU.mono fun σ hσ => ?_
  by_cases h : ∃ v ∈ σ, v.val < B
  · exact Or.inl ⟨hσ, h⟩
  · push Not at h
    exact Or.inr ⟨hσ, h⟩

/-- **The lower-bound witness of Theorem 2.2 of arXiv:1710.09434**: `n - r(k - 1) ≤ tcd^r` of the
`k`-element subsets of `[n]`. The complex has as faces the sets with fewer than `k` of the first `n`
vertices, the other vertices being free; the map is affine onto the stretched moment curve, and
`r` pairwise disjoint faces have at most `r(k - 1)` vertices among the first `n`. -/
theorem tcdWitness_kSets (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * (k - 1) ≤ n) :
    TcdWitness r (kSets n k) (n - r * (k - 1)) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = r * k := ⟨_, rfl⟩
  set t := (r - 1) * (d + 1) - r * (k - 1) with ht
  have hle : r * (k - 1) + 1 ≤ (r - 1) * (d + 1) := by
    have h1 : r * (k - 1) ≤ d := hd ▸ Nat.mul_le_mul_left _ (by omega)
    have h2 : d + 1 ≤ (r - 1) * (d + 1) := by
      have : 1 ≤ r - 1 := by omega
      calc d + 1 = 1 * (d + 1) := by ring
        _ ≤ (r - 1) * (d + 1) := Nat.mul_le_mul_right _ this
    omega
  have ht1 : 1 ≤ t := by omega
  set N := n + t - 1 with hN
  have hN1 : N + 1 = n + t := by omega
  have hnN : n ≤ N + 1 := by omega
  refine ⟨N, d, hnN, affMap (stretchedPts d (N + 1)), by omega,
    (continuous_affMap _).continuousOn, ?_⟩
  intro σ hσ hdisj hmeet
  set e : Fin n ↪ Fin (N + 1) := Fin.castLEEmb hnN
  apply not_imagesMeet_affMap_stretched (by omega) hdisj _ hmeet
  -- vertices among the first `n`
  have hlow : ∀ i, (σ i |>.filter fun v => v.val < n).card ≤ k - 1 := by
    intro i
    by_contra hlarge
    obtain ⟨τ, hτ, hτcard⟩ := exists_subset_card_eq (s := (σ i).filter fun v => v.val < n)
      (n := k) (by omega)
    apply (hσ i).2 τ _ (hτ.trans (filter_subset _ _))
    have hpre : (τ.preimage e e.injective.injOn).map e = τ := by
      ext v
      simp only [mem_map, mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hv
        have hv' : e ⟨v.val, (mem_filter.mp (hτ hv)).2⟩ = v := Fin.ext (by simp [e])
        exact ⟨_, hv'.symm ▸ hv, hv'⟩
    refine ⟨τ.preimage e e.injective.injOn, ?_, hpre⟩
    show (τ.preimage e _).card = k
    rw [← hτcard, ← card_map e, hpre]
  -- vertices among the additional `t`
  have hhigh : ∑ i, (σ i |>.filter fun v => ¬ v.val < n).card ≤ t := by
    rw [← card_biUnion (fun i _ j _ hij => disjoint_filter_filter (hdisj i j hij))]
    have hsub : univ.biUnion (fun i => (σ i).filter fun v => ¬ v.val < n) ⊆
        univ.filter fun v : Fin (N + 1) => ¬ v.val < n := by
      intro v hv
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp hv
      simpa using (mem_filter.mp hvi).2
    refine (card_le_card hsub).trans ?_
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (N + 1))))
      (fun v : Fin (N + 1) => v.val < n)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin, min_eq_right hnN] at h
    omega
  have hsplit : ∑ i, (σ i).card = ∑ i, (σ i |>.filter fun v => v.val < n).card +
      ∑ i, (σ i |>.filter fun v => ¬ v.val < n).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (card_filter_add_card_filter_not _).symm
  have hlow' : ∑ i, (σ i |>.filter fun v => v.val < n).card ≤ r * (k - 1) := by
    calc ∑ i, (σ i |>.filter fun v => v.val < n).card ≤ ∑ _i : Fin r, (k - 1) :=
          sum_le_sum fun i _ => hlow i
      _ = r * (k - 1) := by simp
  omega

/-- The chromatic number of a subfamily of the `k`-element subsets of `[n]` that satisfies the
Alon–Frankl–Lovász lower bound is `⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem familyChromatic_eq_of_subset_kSets (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n)
    {S : Set (Finset (Fin n))} (hS : S ⊆ kSets n k)
    (hlow : ∀ c, (r - 1) * c < n - r * (k - 1) → ¬ FamilyColorable r c S) :
    familyChromatic r S = (n - r * (k - 1) + r - 2) / (r - 1) :=
  familyChromatic_eq_of_bounds hr ((familyColorable_kSets hr hk hn).mono hS) hlow

/-- **Theorem 2.2 of arXiv:1710.09434 for prime powers** (Alon–Frankl–Lovász):
`χ(KG^r(n, k)) = ⌈(n - r(k - 1)) / (r - 1)⌉` for a prime power `r`, `k ≥ 1` and `n ≥ r k`. -/
theorem familyChromatic_kSets_of_isPrimePow (hpp : IsPrimePow r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r (kSets n k) = (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hr := hpp.two_le
  refine familyChromatic_eq_of_subset_kSets hr hk hn subset_rfl fun c hc =>
    not_familyColorable_of_tcdWitness hpp (tcdWitness_kSets hr hk ?_) hc
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn

end TopComb
