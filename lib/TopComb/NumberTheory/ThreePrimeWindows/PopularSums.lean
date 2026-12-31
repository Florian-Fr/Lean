module

public import TopComb.NumberTheory.ThreePrimeWindows.RobustFreiman
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Popular sums of sets with large density on progressions (core of Prop 3.3′)

Let `α > 2 / (3 + θ)` with `θ = (1 + √5) / 2`. If `A, B ⊆ ℤ` have density at least `α` on each
of the `2k` *blocks* of `[1, N]` (the even and the odd elements of `k` consecutive intervals of
length `2m`, `N ∈ [2km, 2k(m + 1))`), then at least `(2 - 2α + δ/8) N` integers have at least
`η N` representations `a + b`
(`TopComb.NumberTheory.ThreePrimeWindows.card_popularSums_ge_of_blocks`). This replaces
Proposition 3.3 of Matomäki–Maynard–Shao (density `1/3`, proved there from the arithmetic
regularity lemma of Eberhard–Green–Manners) by an argument from the robust Freiman `3k - 4`
theorem of Shao–Xu, as planned for the three-primes formalization.

Proof: keep `⌈α m⌉` elements of `A` (and of `B`) in each block, so that the trimmed sets have the
same size `n = 2k⌈α m⌉`; the pairs with a popular sum form a set `Γ` with `|Γ| ≥ (1 - ε) n²`. If
there are few popular sums, Shao–Xu, Theorem 1.1, gives a progression `P` of difference `d` with
`|A' ∩ P| ≥ (1 - √ε) n` and `|P|` small. For `d ≥ 3`, `P` meets `[1, N]` in at most `N/3 + 1`
points; for `d = 2`, `P` misses all blocks of one parity; for `d = 1`, `P` misses all but
`|P|/(2m) + 2` intervals. Each case leaves more than `√ε n` elements of `A'` outside `P`.

## References

* X. Shao, M. W. Xu, *A robust version of Freiman's `3k - 4` theorem and applications*,
  arXiv:1711.11060, Theorem 1.1 and Corollary 4.2.
* K. Matomäki, J. Maynard, X. Shao, *Vinogradov's theorem with almost equal summands*,
  arXiv:1610.02017, Proposition 3.3.
-/

@[expose] public section

open Finset Pointwise

namespace TopComb.NumberTheory.ThreePrimeWindows

/-- The popular sums `{x ∈ A + B | r_{A + B}(x) ≥ τ}`. -/
noncomputable def popularSums (A B : Finset ℤ) (τ : ℝ) : Finset ℤ :=
  (A + B).filter fun x => τ ≤ repCount A B x

/-- The block `{2mj + 1 + c + 2i | i < m}`: for `c ∈ {0, 1}`, the elements of parity `c + 1` of
the interval `[2mj + 1, 2mj + 2m]`. -/
def block (m j c : ℕ) : Finset ℤ :=
  (range m).image fun i : ℕ => ((2 * (m * j) + 1 + c + 2 * i : ℕ) : ℤ)

theorem mem_block {m j c : ℕ} {x : ℤ} :
    x ∈ block m j c ↔ ∃ i < m, ((2 * (m * j) + 1 + c + 2 * i : ℕ) : ℤ) = x := by
  simp [block]

theorem card_block (m j c : ℕ) : #(block m j c) = m := by
  rw [block, card_image_of_injective _ (fun a b h => by simp only [Nat.cast_inj] at h; omega),
    card_range]

theorem block_subset_Icc {m j c k : ℕ} (hj : j < k) (hc : c < 2) :
    block m j c ⊆ Icc 1 (2 * (k * m) : ℤ) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_block.1 hx
  have : m * j + m ≤ k * m := by nlinarith
  rw [mem_Icc]; constructor <;> push_cast <;> omega

theorem block_subset_interval {m j c : ℕ} (hc : c < 2) :
    block m j c ⊆ Icc ((2 * (m * j) + 1 : ℕ) : ℤ) ((2 * (m * j) + 2 * m : ℕ) : ℤ) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_block.1 hx
  rw [mem_Icc]; constructor <;> push_cast <;> omega

theorem emod_two_of_mem_block {m j c : ℕ} {x : ℤ} (hx : x ∈ block m j c) :
    x % 2 = (1 + c : ℤ) % 2 := by
  obtain ⟨i, hi, rfl⟩ := mem_block.1 hx
  push_cast; omega

theorem disjoint_block {m j c j' c' : ℕ} (hc : c < 2) (hc' : c' < 2) (h : (j, c) ≠ (j', c')) :
    Disjoint (block m j c) (block m j' c') := by
  refine disjoint_left.2 fun x hx hx' => h ?_
  obtain ⟨i, hi, rfl⟩ := mem_block.1 hx
  obtain ⟨i', hi', he⟩ := mem_block.1 hx'
  have he' : 2 * (m * j') + 1 + c' + 2 * i' = 2 * (m * j) + 1 + c + 2 * i := by exact_mod_cast he
  have hcc : c = c' := by omega
  subst hcc
  have h2 : m * j' + i' = m * j + i := by omega
  have hm : 0 < m := by omega
  have h3 := congrArg (· / m) h2
  simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi', add_zero] at h3
  rw [h3]

/-- Trimming: if `A` has at least `t` elements in each block, a subset `A'` has exactly `t`
elements in each block and none outside the blocks. -/
theorem exists_trim {A : Finset ℤ} {m k t : ℕ}
    (hA : ∀ j < k, ∀ c < 2, t ≤ #(A ∩ block m j c)) :
    ∃ A' ⊆ A, #A' = 2 * k * t ∧ (∀ j < k, ∀ c < 2, #(A' ∩ block m j c) = t) ∧
      A' ⊆ Icc 1 (2 * (k * m) : ℤ) := by
  classical
  have hT : ∀ p ∈ range k ×ˢ range 2, ∃ T ⊆ A ∩ block m p.1 p.2, #T = t := by
    intro p hp
    have := mem_product.1 hp
    exact exists_subset_card_eq (hA p.1 (mem_range.1 this.1) p.2 (mem_range.1 this.2))
  choose! T hTsub hTcard using hT
  have hdisj : ((range k ×ˢ range 2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint T := by
    intro p hp q hq hpq
    have hp' := mem_product.1 (mem_coe.1 hp)
    have hq' := mem_product.1 (mem_coe.1 hq)
    refine Disjoint.mono ((hTsub p (mem_coe.1 hp)).trans inter_subset_right)
      ((hTsub q (mem_coe.1 hq)).trans inter_subset_right)
      (disjoint_block (mem_range.1 hp'.2) (mem_range.1 hq'.2) ?_)
    exact hpq
  refine ⟨(range k ×ˢ range 2).biUnion T, fun x hx => ?_, ?_, fun j hj c hc => ?_, fun x hx => ?_⟩
  · obtain ⟨p, hp, hx⟩ := mem_biUnion.1 hx
    exact (mem_inter.1 (hTsub p hp hx)).1
  · rw [card_biUnion hdisj, sum_congr rfl hTcard, sum_const, card_product, card_range,
      card_range, smul_eq_mul]
    ring
  · have hjc : (j, c) ∈ range k ×ˢ range 2 := mem_product.2 ⟨mem_range.2 hj, mem_range.2 hc⟩
    have : (range k ×ˢ range 2).biUnion T ∩ block m j c = T (j, c) := by
      ext x
      simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨⟨p, hp, hxp⟩, hxb⟩
        by_cases hpe : p = (j, c)
        · rwa [hpe] at hxp
        · have hp' := mem_product.1 hp
          exact absurd hxb (disjoint_left.1 (disjoint_block (mem_range.1 hp'.2) hc hpe)
            (mem_inter.1 (hTsub p hp hxp)).2)
      · intro hx
        exact ⟨⟨(j, c), hjc, hx⟩, (mem_inter.1 (hTsub _ hjc hx)).2⟩
    rw [this, hTcard _ hjc]
  · obtain ⟨p, hp, hx⟩ := mem_biUnion.1 hx
    have hp' := mem_product.1 hp
    exact block_subset_Icc (mem_range.1 hp'.1) (mem_range.1 hp'.2)
      (mem_inter.1 (hTsub p hp hx)).2

/-- The blocks indexed by `J` that miss `P` contribute their elements of `A'` to `A' \ P`. -/
theorem card_mul_le_card_sdiff {A' P : Finset ℤ} {m t : ℕ} {J : Finset (ℕ × ℕ)}
    (hJ2 : ∀ p ∈ J, p.2 < 2) (hJP : ∀ p ∈ J, Disjoint (block m p.1 p.2) P)
    (hcard : ∀ p ∈ J, #(A' ∩ block m p.1 p.2) = t) : #J * t ≤ #(A' \ P) := by
  classical
  have hdisj : (J : Set (ℕ × ℕ)).PairwiseDisjoint fun p => A' ∩ block m p.1 p.2 := by
    intro p hp q hq hpq
    exact Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_block (hJ2 p hp) (hJ2 q hq) hpq)
  have hsub : J.biUnion (fun p => A' ∩ block m p.1 p.2) ⊆ A' \ P := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.1 hx
    exact mem_sdiff.2 ⟨(mem_inter.1 hx).1, disjoint_left.1 (hJP p hp) (mem_inter.1 hx).2⟩
  have := card_le_card hsub
  rwa [card_biUnion hdisj, sum_congr rfl hcard, sum_const, smul_eq_mul] at this

/-- A progression of difference `d ≥ 3` has at most `T/3 + 1` terms in `[1, T]`. -/
theorem card_inter_progression_le {X : Finset ℤ} {T : ℕ} (hX : X ⊆ Icc 1 (T : ℤ)) (a₀ d : ℤ)
    (hd : 3 ≤ d) (ℓ : ℕ) :
    (#(X.filter fun x => ∃ i : ℕ, i ≤ ℓ ∧ x = a₀ + d * i) : ℝ) ≤ T / 3 + 1 := by
  have hd0 : d ≠ 0 := by omega
  have hmaps : ∀ x ∈ X.filter (fun x => ∃ i : ℕ, i ≤ ℓ ∧ x = a₀ + d * i),
      x / d ∈ Icc 0 ((T : ℤ) / d) := by
    intro x hx
    have := mem_Icc.1 (hX (mem_filter.1 hx).1)
    rw [mem_Icc]
    exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_ediv (by omega) this.2⟩
  have hinj : Set.InjOn (· / d) (X.filter fun x => ∃ i : ℕ, i ≤ ℓ ∧ x = a₀ + d * i :
      Finset ℤ) := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := (mem_filter.1 hx).2
    obtain ⟨j, -, rfl⟩ := (mem_filter.1 hy).2
    simp only at hxy
    rw [mul_comm d, mul_comm d, Int.add_mul_ediv_right _ _ hd0,
      Int.add_mul_ediv_right _ _ hd0] at hxy
    have : (i : ℤ) = j := by omega
    rw [this]
  have h1 := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at h1
  have h2 : d * ((T : ℤ) / d) ≤ T := Int.mul_ediv_self_le hd0
  have h3 : 3 * ((T : ℤ) / d) ≤ T := by
    have : 0 ≤ (T : ℤ) / d := Int.ediv_nonneg (by omega) (by omega)
    nlinarith
  have h4 : (#(X.filter fun x => ∃ i : ℕ, i ≤ ℓ ∧ x = a₀ + d * i) : ℤ) ≤ (T : ℤ) / d + 1 := by
    have : (0 : ℤ) ≤ (T : ℤ) / d + 1 - 0 := by
      have := Int.ediv_nonneg (a := (T : ℤ)) (b := d) (by omega) (by omega); omega
    have h5 := Int.toNat_of_nonneg this
    omega
  have h5 : ((#(X.filter fun x => ∃ i : ℕ, i ≤ ℓ ∧ x = a₀ + d * i) : ℤ) : ℝ) ≤
      (((T : ℤ) / d : ℤ) : ℝ) + 1 := by exact_mod_cast h4
  have h6 : ((((T : ℤ) / d : ℤ)) : ℝ) * 3 ≤ T := by exact_mod_cast (by linarith : _ ≤ _)
  push_cast at h5
  linarith

/-- An interval `[a₀, a₀ + ℓ]` meets at most `(ℓ + 1)/(2m) + 2` of the intervals
`[2mj + 1, 2mj + 2m]`. -/
theorem card_filter_not_disjoint_le {m k : ℕ} (hm : 0 < m) (a₀ : ℤ) (ℓ : ℕ) :
    (#((range k).filter fun j : ℕ => ¬ Disjoint
      (Icc ((2 * (m * j) + 1 : ℕ) : ℤ) ((2 * (m * j) + 2 * m : ℕ) : ℤ))
      ((range (ℓ + 1)).image fun i : ℕ => a₀ + i)) : ℝ) ≤ (ℓ + 1) / (2 * m) + 2 := by
  classical
  set Jn := (range k).filter fun j : ℕ => ¬ Disjoint
      (Icc ((2 * (m * j) + 1 : ℕ) : ℤ) ((2 * (m * j) + 2 * m : ℕ) : ℤ))
      ((range (ℓ + 1)).image fun i : ℕ => a₀ + i)
  rcases Jn.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; positivity
  set j₀ := Jn.min' hne
  have hmeet : ∀ j ∈ Jn, ∃ i : ℕ, i ≤ ℓ ∧ ((2 * (m * j) + 1 : ℕ) : ℤ) ≤ a₀ + i ∧
      a₀ + i ≤ ((2 * (m * j) + 2 * m : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 (mem_filter.1 hj).2
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx2
    exact ⟨i, by rw [mem_range] at hi; omega, (mem_Icc.1 hx1).1, (mem_Icc.1 hx1).2⟩
  have hsub : Jn ⊆ Icc j₀ (j₀ + (ℓ + 2 * m) / (2 * m)) := by
    intro j hj
    have hj₀ : j₀ ≤ j := min'_le _ _ hj
    obtain ⟨i, hi, h1, -⟩ := hmeet j hj
    obtain ⟨i', hi', -, h2⟩ := hmeet j₀ (min'_mem _ _)
    have h3 : 2 * (m * j) + 1 ≤ 2 * (m * j₀) + 2 * m + ℓ := by
      have : ((2 * (m * j) + 1 : ℕ) : ℤ) ≤ ((2 * (m * j₀) + 2 * m + ℓ : ℕ) : ℤ) := by
        have : (i : ℤ) ≤ ℓ := by exact_mod_cast hi
        have : (0 : ℤ) ≤ i' := by positivity
        push_cast at h1 h2 ⊢
        linarith
      exact_mod_cast this
    have h4 : (j - j₀) * (2 * m) ≤ ℓ + 2 * m := by
      rw [Nat.sub_mul]
      have : j₀ * (2 * m) ≤ j * (2 * m) := Nat.mul_le_mul_right _ hj₀
      have e1 : j * (2 * m) = 2 * (m * j) := by ring
      have e2 : j₀ * (2 * m) = 2 * (m * j₀) := by ring
      omega
    have h5 : j - j₀ ≤ (ℓ + 2 * m) / (2 * m) := (Nat.le_div_iff_mul_le (by omega)).2 h4
    rw [mem_Icc]; omega
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : (((ℓ + 2 * m) / (2 * m) : ℕ) : ℝ) ≤ ((ℓ + 2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) :=
    Nat.cast_div_le
  have h3' : #Jn ≤ (ℓ + 2 * m) / (2 * m) + 1 := by
    generalize (ℓ + 2 * m) / (2 * m) = t at h1 ⊢
    omega
  have h3 : (#Jn : ℝ) ≤ ((ℓ + 2 * m) / (2 * m) : ℕ) + 1 := by exact_mod_cast h3'
  have hm' : (0 : ℝ) < 2 * m := by positivity
  have h4 : ((ℓ + 2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = (ℓ + 1) / (2 * m) + 1 - 1 / (2 * m) := by
    push_cast; field_simp; ring
  have h5 : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
  linarith

theorem repCount_mono {A A' B B' : Finset ℤ} (hA : A' ⊆ A) (hB : B' ⊆ B) (x : ℤ) :
    repCount A' B' x ≤ repCount A B x :=
  card_le_card (filter_subset_filter _ (product_subset_product hA hB))

/-- **Popular sums of sets that are dense on blocks** (core of Prop 3.3′). Let `0 < δ`,
`δ ≤ (3 + θ) α - 2`, `δ ≤ α - 1/3` and `α ≤ 1`, and let `k, m, N` satisfy `δ k ≥ 16`,
`δ m ≥ 4`, `δ k α m ≥ 100`, `α m ≥ 1` and `2km ≤ N < 2k(m + 1)`. If `A` and `B` have at least
`α m` elements in each block `block m j c` (`j < k`, `c < 2`), then at least `(2 - 2α + δ/8) N`
integers have at least `η N` representations `a + b`, where `η = (δ/100)² α² / 16`. -/
theorem card_popularSums_ge_of_blocks {α δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ (3 + Real.goldenRatio) * α - 2) (hδ2 : δ ≤ α - 1 / 3) (hα1 : α ≤ 1) {k m N : ℕ}
    (hk : 16 ≤ δ * k) (hm1 : 4 ≤ δ * m) (hm2 : 100 ≤ δ * k * α * m) (hm3 : 1 ≤ α * m)
    (hN1 : 2 * (k * m) ≤ N) (hN2 : N < 2 * (k * (m + 1))) {A B : Finset ℤ}
    (hA : ∀ j < k, ∀ c < 2, α * m ≤ #(A ∩ block m j c))
    (hB : ∀ j < k, ∀ c < 2, α * m ≤ #(B ∩ block m j c)) :
    (2 - 2 * α + δ / 8) * N ≤ #(popularSums A B ((δ / 100) ^ 2 * α ^ 2 / 16 * N)) := by
  classical
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  set τ : ℝ := (δ / 100) ^ 2 * α ^ 2 / 16 * N with hτ
  have hα0 : 0 < α := by linarith
  have hδ3 : δ ≤ 2 / 3 := by linarith
  have hk0 : (0 : ℝ) < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hk; linarith
    · exact_mod_cast h
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hm1; linarith
    · exact_mod_cast h
  have hkk : (k : ℝ) ≤ k * m := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ m by
      have : 0 < m := by exact_mod_cast hm0
      exact_mod_cast this) hk0.le
    linarith
  have hkm0 : (0 : ℝ) < k * m := mul_pos hk0 hm0
  have hm1' : (1 : ℝ) ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    exact_mod_cast this
  set t := ⌈α * m⌉₊ with htdef
  have ht1 : α * m ≤ t := Nat.le_ceil _
  have ht0 : (0 : ℝ) < t := by linarith
  obtain ⟨A', hA'A, hA'card, hA'blk, hA'Icc⟩ := exists_trim (m := m) (k := k) (t := t)
    (fun j hj c hc => Nat.ceil_le.2 (hA j hj c hc))
  obtain ⟨B', hB'B, hB'card, -, hB'Icc⟩ := exists_trim (m := m) (k := k) (t := t)
    (fun j hj c hc => Nat.ceil_le.2 (hB j hj c hc))
  set n := 2 * k * t with hndef
  have hnR : (n : ℝ) = 2 * k * t := by rw [hndef]; push_cast; ring
  have hn : 2 * (α * (k * m)) ≤ (n : ℝ) := by
    rw [hnR]
    have := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 2 * k)
    linarith
  have hNR1 : (2 * (k * m) : ℝ) ≤ N := by exact_mod_cast hN1
  have hNR2 : (N : ℝ) < 2 * (k * m) + 2 * k := by
    have : (N : ℝ) < ((2 * (k * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hN2
    push_cast at this; linarith
  by_contra hcon
  push Not at hcon
  -- The pairs with a popular sum.
  set Γ := (A' ×ˢ B').filter fun p => τ ≤ repCount A' B' (p.1 + p.2) with hΓdef
  have hRΓ : restrictedSum Γ ⊆ popularSums A B τ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_restrictedSum.1 hx
    have hp' := mem_filter.1 hp
    have hpp := mem_product.1 hp'.1
    refine mem_filter.2 ⟨add_mem_add (hA'A hpp.1) (hB'B hpp.2), le_trans hp'.2 ?_⟩
    exact_mod_cast repCount_mono hA'A hB'B _
  -- Few pairs have an unpopular sum.
  have hsumset : #(A' + B') ≤ 4 * (k * m) := by
    have hsub : A' + B' ⊆ Icc 2 (4 * (k * m) : ℤ) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
      have h1 := mem_Icc.1 (hA'Icc ha)
      have h2 := mem_Icc.1 (hB'Icc hb)
      rw [mem_Icc]; constructor <;> omega
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have hmiss : (#((A' ×ˢ B').filter fun p => ¬ τ ≤ repCount A' B' (p.1 + p.2)) : ℝ) ≤
      τ * (4 * (k * m)) := by
    set X := (A' + B').filter fun x => ¬ τ ≤ repCount A' B' x
    have hsub : (A' ×ˢ B').filter (fun p => ¬ τ ≤ repCount A' B' (p.1 + p.2)) ⊆
        X.biUnion fun x => (A' ×ˢ B').filter fun p => p.1 + p.2 = x := by
      intro p hp
      have hp' := mem_filter.1 hp
      have hpp := mem_product.1 hp'.1
      exact mem_biUnion.2 ⟨p.1 + p.2, mem_filter.2 ⟨add_mem_add hpp.1 hpp.2, hp'.2⟩,
        mem_filter.2 ⟨hp'.1, rfl⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : (∑ x ∈ X, (#((A' ×ˢ B').filter fun p => p.1 + p.2 = x) : ℝ)) ≤ ∑ _x ∈ X, τ :=
      sum_le_sum fun x hx => le_of_lt (not_le.1 (mem_filter.1 hx).2)
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (#X : ℝ) ≤ 4 * (k * m) := by
      have := (card_le_card (filter_subset (fun x => ¬ τ ≤ repCount A' B' x) (A' + B'))).trans
        hsumset
      exact_mod_cast this
    have h4 : (#((A' ×ˢ B').filter fun p => ¬ τ ≤ repCount A' B' (p.1 + p.2)) : ℝ) ≤
        ∑ x ∈ X, (#((A' ×ˢ B').filter fun p => p.1 + p.2 = x) : ℝ) := by exact_mod_cast h1
    have hτ0 : 0 ≤ τ := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 hτ0
    linarith
  have hΓcard : (1 - (δ / 100) ^ 2) * (n : ℝ) ^ 2 ≤ #Γ := by
    have h1 := card_filter_add_card_filter_not (s := A' ×ˢ B')
      (fun p : ℤ × ℤ => τ ≤ repCount A' B' (p.1 + p.2))
    rw [card_product, hA'card, hB'card] at h1
    have h2 : (#Γ : ℝ) + #((A' ×ˢ B').filter fun p => ¬ τ ≤ repCount A' B' (p.1 + p.2)) =
        n * n := by exact_mod_cast h1
    have h3 : τ * (4 * (k * m)) ≤ (δ / 100) ^ 2 * (n : ℝ) ^ 2 := by
      have e1 : τ ≤ (δ / 100) ^ 2 * α ^ 2 / 16 * (4 * (k * m)) := by
        rw [hτ]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      clear h1
      have e2 : (2 * (α * (k * m))) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
      calc τ * (4 * (k * m)) ≤ (δ / 100) ^ 2 * α ^ 2 / 16 * (4 * (k * m)) * (4 * (k * m)) :=
            mul_le_mul_of_nonneg_right e1 (by positivity)
        _ = (δ / 100) ^ 2 * (2 * (α * (k * m))) ^ 2 / 4 := by ring
        _ ≤ (δ / 100) ^ 2 * (n : ℝ) ^ 2 / 4 := by gcongr
        _ ≤ (δ / 100) ^ 2 * (n : ℝ) ^ 2 := by
            have : 0 ≤ (δ / 100) ^ 2 * (n : ℝ) ^ 2 := by positivity
            linarith
    have hsq' : (n : ℝ) ^ 2 = n * n := sq _
    linarith
  -- Few popular sums: the hypothesis of Shao–Xu, Theorem 1.1.
  have hRΓc : (#(restrictedSum Γ) : ℝ) ≤ #(popularSums A B τ) := by
    exact_mod_cast card_le_card hRΓ
  have hsmall : (#(restrictedSum Γ) : ℝ) < (1 + Real.goldenRatio - 11 * (δ / 100)) * n := by
    have e1 : (2 - 2 * α + δ) * m ≤ (1 + Real.goldenRatio) * α * m :=
      mul_le_mul_of_nonneg_right (by linarith) hm0.le
    have e2 : 11 * (δ / 100) * α * m ≤ 11 * (δ / 100) * m := by
      have := mul_le_mul_of_nonneg_left hα1 (by positivity : (0 : ℝ) ≤ 11 * (δ / 100) * m)
      linarith
    have e3 : (2 - 2 * α + δ / 8) * (m + 1) ≤ (1 + Real.goldenRatio - 11 * (δ / 100)) * α * m := by
      linarith
    have e4 : (2 - 2 * α + δ / 8) * N < (2 - 2 * α + δ / 8) * (2 * k * (m + 1)) := by
      refine mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have e5 : (1 + Real.goldenRatio - 11 * (δ / 100)) * (2 * (α * (k * m))) ≤
        (1 + Real.goldenRatio - 11 * (δ / 100)) * n :=
      mul_le_mul_of_nonneg_left hn (by linarith)
    have e6 : (2 - 2 * α + δ / 8) * (2 * k * (m + 1)) ≤
        (1 + Real.goldenRatio - 11 * (δ / 100)) * (2 * (α * (k * m))) := by
      have := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 2 * k)
      linarith
    linarith
  have hsq : Real.sqrt ((δ / 100) ^ 2) = δ / 100 := Real.sqrt_sq (by positivity)
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by
      have ht1' : (1 : ℝ) ≤ t := by linarith
      have : δ * k ≤ 2 / 3 * k := mul_le_mul_of_nonneg_right hδ3 hk0.le
      have hk16 : (16 : ℝ) ≤ k := by linarith
      have := mul_le_mul_of_nonneg_left ht1' (by positivity : (0 : ℝ) ≤ 2 * k)
      rw [hnR]; linarith
    exact_mod_cast this
  have hnε : 2 ≤ Real.sqrt ((δ / 100) ^ 2) * n := by
    rw [hsq]
    have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ δ / 100)
    linarith
  obtain ⟨a₀, b₀, d, ℓ, hd, hL, hAP, -⟩ := robust_freiman ((δ / 100) ^ 2) (by positivity) A' B'
    Γ n hA'card hB'card hn3 hnε (filter_subset _ _) hΓcard (by rw [hsq]; exact hsmall)
  rw [hsq] at hL hAP
  set P := (range (ℓ + 1)).image fun i : ℕ => a₀ + d * i with hP
  have hfilt : A'.filter (fun a => ∃ i : ℕ, i ≤ ℓ ∧ a = a₀ + d * i) = A' ∩ P := by
    ext x
    simp only [mem_filter, mem_inter, hP, mem_image, mem_range]
    constructor
    · rintro ⟨hx, i, hi, rfl⟩; exact ⟨hx, i, by omega, rfl⟩
    · rintro ⟨hx, i, hi, rfl⟩; exact ⟨hx, i, by omega, rfl⟩
  have hout : (#(A' \ P) : ℝ) ≤ (δ / 100) * n := by
    have h1 := card_sdiff_add_card_inter A' P
    rw [hA'card] at h1
    have h2 : (#(A' \ P) : ℝ) + #(A' ∩ P) = n := by exact_mod_cast h1
    rw [hfilt] at hAP
    linarith
  have hLR : (ℓ : ℝ) + 1 < (2 - 2 * α + δ / 8) * (2 * k * (m + 1)) - (1 - 5 * (δ / 100)) * n := by
    have e4 : (2 - 2 * α + δ / 8) * N < (2 - 2 * α + δ / 8) * (2 * k * (m + 1)) := by
      refine mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  -- The three cases for the common difference `d`.
  obtain hd1 | hd2 | hd3 : d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
  · -- `d = 1`: `P` meets few of the intervals.
    subst hd1
    set Jn := (range k).filter fun j : ℕ => ¬ Disjoint
      (Icc ((2 * (m * j) + 1 : ℕ) : ℤ) ((2 * (m * j) + 2 * m : ℕ) : ℤ))
      ((range (ℓ + 1)).image fun i : ℕ => a₀ + i)
    set Jf := (range k).filter fun j : ℕ => Disjoint
      (Icc ((2 * (m * j) + 1 : ℕ) : ℤ) ((2 * (m * j) + 2 * m : ℕ) : ℤ))
      ((range (ℓ + 1)).image fun i : ℕ => a₀ + i)
    have hJn := card_filter_not_disjoint_le (k := k) (by exact_mod_cast hm0) a₀ ℓ
    have hsplit := card_filter_add_card_filter_not (s := range k) fun j : ℕ => Disjoint
      (Icc ((2 * (m * j) + 1 : ℕ) : ℤ) ((2 * (m * j) + 2 * m : ℕ) : ℤ))
      ((range (ℓ + 1)).image fun i : ℕ => a₀ + i)
    rw [card_range] at hsplit
    have hPeq : P = (range (ℓ + 1)).image fun i : ℕ => a₀ + i := by
      rw [hP]; congr 1; funext i; ring
    have hcount := card_mul_le_card_sdiff (A' := A') (P := P) (m := m) (t := t)
      (J := Jf ×ˢ range 2) (fun p hp => mem_range.1 (mem_product.1 hp).2)
      (fun p hp => by
        have hp' := mem_product.1 hp
        rw [hPeq]
        exact Disjoint.mono_left (block_subset_interval (mem_range.1 hp'.2))
          (mem_filter.1 hp'.1).2)
      (fun p hp => by
        have hp' := mem_product.1 hp
        exact hA'blk p.1 (mem_range.1 (mem_filter.1 hp'.1).1) p.2 (mem_range.1 hp'.2))
    rw [card_product, card_range] at hcount
    have hc1 : ((#Jf * 2 * t : ℕ) : ℝ) ≤ #(A' \ P) := by exact_mod_cast hcount
    push_cast at hc1
    have hc2 : (#Jf : ℝ) + #Jn = k := by exact_mod_cast hsplit
    -- `#Jf ≤ (δ/100) k`.
    have hc3 : (#Jf : ℝ) ≤ (δ / 100) * k := by
      have : (#Jf : ℝ) * (2 * t) ≤ (δ / 100) * k * (2 * t) := by
        rw [hnR] at hout
        linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hc4 : ((k : ℝ) - 2 - (δ / 100) * k) * (2 * m) ≤ ℓ + 1 := by
      have : (k : ℝ) - 2 - (δ / 100) * k ≤ (ℓ + 1) / (2 * m) := by linarith
      rwa [le_div_iff₀ (by linarith)] at this
    -- Contradiction with the length of `P`.
    have f1 : (1 / 3 + δ) * (k * m) ≤ α * (k * m) := mul_le_mul_of_nonneg_right (by linarith)
      hkm0.le
    have f2 : δ * α * (k * m) ≤ δ * (k * m) := by
      have := mul_le_mul_of_nonneg_left hα1 (by positivity : (0 : ℝ) ≤ δ * (k * m)); linarith
    have f3 : 16 * m ≤ δ * k * m := mul_le_mul_of_nonneg_right hk hm0.le
    have f4 : 4 * k ≤ δ * m * k := mul_le_mul_of_nonneg_right hm1 hk0.le
    have f5 : 2 * (α * (k * m)) * (1 - 5 * (δ / 100)) ≤ n * (1 - 5 * (δ / 100)) :=
      mul_le_mul_of_nonneg_right hn (by linarith)
    have f6 : 0 ≤ α * k := by positivity
    have f7 : δ * k ≤ 2 / 3 * k := mul_le_mul_of_nonneg_right hδ3 hk0.le
    linarith
  · -- `d = 2`: `P` misses every block of the other parity.
    subst hd2
    set c₀ : ℕ := if a₀ % 2 = 0 then 0 else 1 with hc₀
    have hc₀2 : c₀ < 2 := by rw [hc₀]; split_ifs <;> omega
    have hcount := card_mul_le_card_sdiff (A' := A') (P := P) (m := m) (t := t)
      (J := range k ×ˢ {c₀}) (fun p hp => (mem_singleton.1 (mem_product.1 hp).2) ▸ hc₀2)
      (fun p hp => by
        have hp' := mem_product.1 hp
        rw [mem_singleton.1 hp'.2]
        refine disjoint_left.2 fun x hx hxP => ?_
        have h1 := emod_two_of_mem_block hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 hxP
        rw [hc₀] at h1
        split_ifs at h1 with h <;> push_cast at h1 <;> omega)
      (fun p hp => by
        have hp' := mem_product.1 hp
        rw [mem_singleton.1 hp'.2]
        exact hA'blk p.1 (mem_range.1 hp'.1) c₀ hc₀2)
    rw [card_product, card_range, card_singleton, mul_one] at hcount
    have : ((k * t : ℕ) : ℝ) ≤ #(A' \ P) := by exact_mod_cast hcount
    push_cast at this
    have hkt : (0 : ℝ) < k * t := mul_pos hk0 ht0
    rw [hnR] at hout
    have f1 : δ * (k * t) ≤ 2 / 3 * (k * t) := mul_le_mul_of_nonneg_right hδ3 hkt.le
    linarith
  · -- `d ≥ 3`: `P` has at most `2km/3 + 1` terms in `[1, 2km]`.
    have h1 := card_inter_progression_le (T := 2 * (k * m)) (by exact_mod_cast hA'Icc) a₀ d hd3 ℓ
    have f1 : (1 / 3 + δ) * (k * m) ≤ α * (k * m) := mul_le_mul_of_nonneg_right (by linarith)
      hkm0.le
    have f2 : δ * α * (k * m) ≤ δ * (k * m) := by
      have := mul_le_mul_of_nonneg_left hα1 (by positivity : (0 : ℝ) ≤ δ * (k * m)); linarith
    have f3 : 16 * m ≤ δ * k * m := mul_le_mul_of_nonneg_right hk hm0.le
    have f5 : 2 * (α * (k * m)) * (1 - δ / 100) ≤ n * (1 - δ / 100) :=
      mul_le_mul_of_nonneg_right hn (by linarith)
    push_cast at h1
    linarith

end TopComb.NumberTheory.ThreePrimeWindows

end
