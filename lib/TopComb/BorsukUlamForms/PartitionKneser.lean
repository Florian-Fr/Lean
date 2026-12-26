module

public import TopComb.Kneser.AFL
public import TopComb.Kneser.Schrijver
public import TopComb.Kneser.Stable
public import TopComb.Kneser.Transversal
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Kneser hypergraphs of a partition, and sets with bounded multiplicities

Let the `k`-subsets of a finite set be divided into classes. The theorem of N. Alon, P. Frankl and
L. Lovász gives `r` pairwise disjoint `k`-subsets in one class, if the set is large enough.
K. S. Sarkaria studied the generalization to families of `r` sets such that every `j` of them have
no common element, that is, every element is in at most `j - 1` of the sets. J. Aslam, S. Chen,
E. Coldren, F. Frick and L. Setiabrata deduce this generalization from a statement on partitions:
replace every element `x` by `s x` copies. A `k`-subset of the new set that contains at most one
copy of every element gives a `k`-subset of the original set, and `r` pairwise disjoint sets of
this kind give `r` sets such that `x` is in at most `s x` of them.

The statement on partitions for the number `r` and for parts with at most `m` elements is
`PartitionBound r m`. It holds for a prime number `r` and `m = r - 1` by the optimal colored
Tverberg theorem, for `r = 2` and `m = 2` by the theorem of A. Schrijver, and with `(r₁, m₁)` and
`(r₂, m₂)` it holds for `(r₁ r₂, m₁ m₂)`. So it holds for every `r` and `m = multiplicityBound r`,
where `multiplicityBound r = 2^{α₀} (p₁ - 1)^{α₁} ⋯ (p_t - 1)^{α_t}` for
`r = 2^{α₀} p₁^{α₁} ⋯ p_t^{α_t}`.

* `partitionBound_mul`: the induction on the prime factors.
* `partitionBound_multiplicityBound`: the statement on partitions.
* `exists_monochromatic_card_le`: **the theorem on multiplicities**: for a function
  `s ≤ multiplicityBound r` on a finite set with `∑ s ≥ r k + (r - 1)(L - 1)` and every division of
  the `k`-subsets into `L` classes there are `r` sets of one class, not necessarily different, such
  that every element `x` is in at most `s x` of them.
* `exists_monochromatic_jwise`: the case of a constant function: every `j` of the sets have no
  common element.
* `sub_one_le_multiplicityBound`: `j - 1 ≤ multiplicityBound r` if `r` has a prime factor `p ≥ j`.

The definitions and proofs up to `partitionBound_multiplicityBound` are those of the formalization
of arXiv:1712.03456 in `papers/1712.03456` (`ErdosKneser.PartBound`, `ErdosKneser.lemma_3_2`,
`ErdosKneser.partBound_b`).

## References

* K. S. Sarkaria, *A generalized Kneser conjecture*, J. Combin. Theory Ser. B 49 (1990), 236–240.
* J. Aslam, S. Chen, E. Coldren, F. Frick, L. Setiabrata, *On the generalized Erdős–Kneser
  conjecture: proofs and reductions*, J. Combin. Theory Ser. B 135 (2019), 227–237,
  arXiv:1712.03456.
* C. Lange, G. M. Ziegler, *On generalized Kneser hypergraph colorings*, J. Combin. Theory Ser. A
  114 (2007), 159–166, arXiv:math/0504607.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.PartitionKneser

/-! ### The number of copies -/

/-- The factor of a prime `p` in `multiplicityBound`: `2` for `p = 2` and `p - 1` for odd `p`. -/
def primeMultiplicity (p : ℕ) : ℕ := if p = 2 then 2 else p - 1

/-- The number `2^{α₀} (p₁ - 1)^{α₁} ⋯ (p_t - 1)^{α_t}` for
`r = 2^{α₀} p₁^{α₁} ⋯ p_t^{α_t}` with odd primes `p_i` (`b(r)` in arXiv:1712.03456, Section 1). -/
def multiplicityBound (r : ℕ) : ℕ := r.factorization.prod fun p a => primeMultiplicity p ^ a

@[simp] theorem multiplicityBound_one : multiplicityBound 1 = 1 := by
  simp [multiplicityBound]

theorem multiplicityBound_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    multiplicityBound (m * n) = multiplicityBound m * multiplicityBound n := by
  unfold multiplicityBound
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index']
  · intro p; simp
  · intro p a a'; rw [pow_add]

theorem multiplicityBound_prime {p : ℕ} (hp : p.Prime) :
    multiplicityBound p = primeMultiplicity p := by
  simp [multiplicityBound, hp.factorization]

theorem multiplicityBound_two : multiplicityBound 2 = 2 := by
  rw [multiplicityBound_prime Nat.prime_two]; rfl

theorem multiplicityBound_two_pow (t : ℕ) : multiplicityBound (2 ^ t) = 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, multiplicityBound_mul (pow_ne_zero _ two_ne_zero) two_ne_zero, ih,
      multiplicityBound_two]

/-- `1 ≤ multiplicityBound r ≤ r` for `r ≥ 1`. -/
theorem one_le_multiplicityBound_and_le {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ multiplicityBound r ∧ multiplicityBound r ≤ r := by
  induction r using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at hr
    obtain ⟨h1, h2⟩ := ih (Nat.one_le_iff_ne_zero.mpr ha)
    rw [multiplicityBound_mul hp.ne_zero ha, multiplicityBound_prime hp]
    have hp2 := hp.two_le
    have hf : 1 ≤ primeMultiplicity p ∧ primeMultiplicity p ≤ p := by
      unfold primeMultiplicity; split_ifs <;> omega
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
      Nat.mul_le_mul hf.2 h2⟩

/-- The partition statement for `r` and parts of size at most `b`: for all `k ≥ 1`, `n ≥ r k`
and partitions of `[n]` into parts of size at most `b` (the color classes of `col`), the Kneser
hypergraph `KG^r(n, k; P)` of the `k`-subsets of `[n]` transversal to the partition has no proper
coloring with `L` colors when `(r - 1) L < n - r(k - 1)`, that is,
`χ(KG^r(n, k; P)) ≥ ⌈(n - r(k - 1)) / (r - 1)⌉`. -/
def PartitionBound (r b : ℕ) : Prop :=
  ∀ (n k L : ℕ) (col : Fin n → ℕ), 1 ≤ k → r * k ≤ n →
    (∀ a, (univ.filter fun v => col v = a).card ≤ b) →
    (r - 1) * L < n - r * (k - 1) →
    ¬ FamilyColorable r L {σ | σ ∈ kSets n k ∧ IsTransversal col σ}

/-- A bound for parts of size at most `b` holds for parts of size at most `b' ≤ b`. -/
theorem PartitionBound.mono {r b b' : ℕ} (h : PartitionBound r b) (hb : b' ≤ b) :
    PartitionBound r b' :=
  fun n k L col hk hn hcol hL => h n k L col hk hn (fun a => (hcol a).trans hb) hL

/-! ### The product of two numbers -/

section Product

variable {n : ℕ}

/-- The rank of `v` in its class: the number of smaller elements of the same class. -/
def classRank (col : Fin n → ℕ) (v : Fin n) : ℕ :=
  (univ.filter fun u => col u = col v ∧ u < v).card

theorem classRank_lt_classRank {col : Fin n → ℕ} {u v : Fin n} (h : col u = col v)
    (huv : u < v) : classRank col u < classRank col v := by
  apply card_lt_card
  refine ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hw.1.trans h, hw.2.trans huv⟩
  · have : u ∈ univ.filter fun w => col w = col u ∧ w < u := hsub (by simp [h, huv])
    simp at this

theorem classRank_injOn {col : Fin n → ℕ} {u v : Fin n} (h : col u = col v)
    (hr : classRank col u = classRank col v) : u = v := by
  rcases lt_trichotomy u v with huv | huv | huv
  · exact absurd hr (classRank_lt_classRank h huv).ne
  · exact huv
  · exact absurd hr (classRank_lt_classRank h.symm huv).ne'

theorem classRank_lt_card (col : Fin n → ℕ) (v : Fin n) :
    classRank col v < (univ.filter fun u => col u = col v).card := by
  apply card_lt_card
  refine ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.1
  · have : v ∈ univ.filter fun w => col w = col v ∧ w < v := hsub (by simp)
    simp at this

/-- The refinement of the partition `col` into pieces of at most `b₁` elements: the elements of
a class with ranks in `[q b₁, (q + 1) b₁)` form a piece. -/
def refineCol (col : Fin n → ℕ) (b₁ : ℕ) (v : Fin n) : ℕ :=
  Nat.pair (col v) (classRank col v / b₁)

theorem col_eq_of_refineCol_eq {col : Fin n → ℕ} {b₁ : ℕ} {u v : Fin n}
    (h : refineCol col b₁ u = refineCol col b₁ v) : col u = col v :=
  (Nat.pair_eq_pair.mp h).1

theorem card_refineCol_le (col : Fin n → ℕ) {b₁ : ℕ} (hb : 0 < b₁) (a : ℕ) :
    (univ.filter fun v => refineCol col b₁ v = a).card ≤ b₁ := by
  classical
  rcases (univ.filter fun v => refineCol col b₁ v = a).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
  · simp [he]
  have hv₀' : refineCol col b₁ v₀ = a := (mem_filter.mp hv₀).2
  set q := classRank col v₀ / b₁
  have hmem : ∀ v ∈ univ.filter (fun v => refineCol col b₁ v = a),
      col v = col v₀ ∧ classRank col v / b₁ = q := by
    intro v hv
    have h := (mem_filter.mp hv).2.trans hv₀'.symm
    exact Nat.pair_eq_pair.mp h
  calc (univ.filter fun v => refineCol col b₁ v = a).card
      ≤ (Ico (q * b₁) (q * b₁ + b₁)).card := by
        apply card_le_card_of_injOn (classRank col)
        · intro v hv
          have hq := (hmem v hv).2
          simp only [coe_Ico, Set.mem_Ico]
          constructor
          · rw [← hq]; exact Nat.div_mul_le_self _ _
          · rw [← hq]
            exact Nat.lt_div_mul_add hb
        · intro u hu v hv huv
          exact classRank_injOn ((hmem u hu).1.trans (hmem v hv).1.symm) huv
    _ = b₁ := by simp

theorem card_filter_le_of_isTransversal_refineCol {col : Fin n → ℕ} {b₁ b₂ : ℕ} (hb : 0 < b₁)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ b₁ * b₂) {A : Finset (Fin n)}
    (hA : IsTransversal (refineCol col b₁) A) (a : ℕ) :
    (A.filter fun v => col v = a).card ≤ b₂ := by
  calc (A.filter fun v => col v = a).card ≤ (range b₂).card := by
        apply card_le_card_of_injOn (fun v => classRank col v / b₁)
        · intro v _
          simp only [coe_range, Set.mem_Iio]
          have h1 := classRank_lt_card col v
          have h2 := hcol (col v)
          exact (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm]; omega)
        · intro u hu v hv huv
          have hu' := mem_filter.mp hu
          have hv' := mem_filter.mp hv
          apply hA hu'.1 hv'.1
          simp only [refineCol] at huv ⊢
          rw [hu'.2, hv'.2, huv]
    _ = b₂ := card_range _

/-- A set transversal to `col ∘ e` maps to a set transversal to `col`. -/
theorem IsTransversal.map {m : ℕ} {ι : Type*} {col : Fin n → ι} (e : Fin m ↪ Fin n)
    {σ : Finset (Fin m)} (h : IsTransversal (col ∘ e) σ) : IsTransversal col (σ.map e) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  exact congrArg e (h ha hb hxy)

/-- The step of `partitionBound_mul` inside one `K`-set `A`: if `A` meets every part in at
most `b₂` elements, the statement for `(r₂, b₂)`, transported to `A`, gives a monochromatic
hyperedge of `r₂` pairwise disjoint transversal `k`-subsets of `A`. -/
theorem exists_mono_tuple_of_partitionBound {r₂ b₂ k L K : ℕ} (h₂ : PartitionBound r₂ b₂)
    (col : Fin n → ℕ) (hk : 1 ≤ k) (hK : r₂ * k ≤ K) (hL : (r₂ - 1) * L < K - r₂ * (k - 1))
    (c : Finset (Fin n) → ℕ)
    (hc : ∀ σ ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ}, c σ < L)
    {A : Finset (Fin n)} (hAcard : A.card = K)
    (hA : ∀ a, (A.filter fun v => col v = a).card ≤ b₂) :
    ∃ τ : Fin r₂ → Finset (Fin n), (∀ j, τ j ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ}) ∧
      (∀ j, τ j ⊆ A) ∧ (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, c (τ i) = c (τ j) := by
  classical
  set e := A.orderEmbOfFin hAcard
  have hmem : ∀ σ' ∈ {σ' | σ' ∈ kSets K k ∧ IsTransversal (fun v => col (e v)) σ'},
      σ'.map e.toEmbedding ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
    intro σ' hσ'
    exact ⟨by simpa using hσ'.1, IsTransversal.map e.toEmbedding hσ'.2⟩
  have hnot := h₂ K k L (fun v => col (e v)) hk hK (fun a => by
    refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) (hA a)
    intro v hv
    simp only [coe_filter, mem_univ, true_and] at hv
    simp only [coe_filter]
    exact ⟨A.orderEmbOfFin_mem hAcard v, hv⟩) hL
  rw [not_familyColorable_iff] at hnot
  obtain ⟨τ', hτ', hd, heq⟩ := hnot (fun σ' => c (σ'.map e.toEmbedding))
    (fun σ' hσ' => hc _ (hmem σ' hσ'))
  refine ⟨fun j => (τ' j).map e.toEmbedding, fun j => hmem _ (hτ' j), fun j => ?_,
    fun i j hij => (disjoint_map _).mpr (hd i j hij), heq⟩
  intro x hx
  obtain ⟨a, -, rfl⟩ := mem_map.mp hx
  exact A.orderEmbOfFin_mem hAcard a

/-- The arithmetic of `partitionBound_mul`, with `r₁ = a + 1`, `r₂ = b + 1`,
`k = j + 1`, `L = l + 1` and `K₁ = L(r₂ - 1) + r₂(k - 1) + 1`. -/
theorem partitionBound_mul_arith (a b j l n : ℕ)
    (hL : (a * b + a + b) * (l + 1) < n - (a + 1) * (b + 1) * j) :
    (b + 1) * (j + 1) ≤ (l + 1) * b + (b + 1) * j + 1 ∧
    b * (l + 1) < (l + 1) * b + (b + 1) * j + 1 - (b + 1) * j ∧
    (a + 1) * ((l + 1) * b + (b + 1) * j + 1) ≤ n ∧
    a * (l + 1) < n - (a + 1) * ((l + 1) * b + (b + 1) * j) := by
  ring_nf at hL ⊢
  omega

/-- **Lemma 3.2 of arXiv:1712.03456**: if the partition statement holds for `r₁` with parts of
size at most `b₁` and for `r₂` with parts of size at most `b₂`, it holds for `r₁ r₂` with parts of
size at most `b₁ b₂`. -/
theorem partitionBound_mul {r₁ r₂ b₁ b₂ : ℕ} (h₁ : PartitionBound r₁ b₁)
    (h₂ : PartitionBound r₂ b₂) :
    PartitionBound (r₁ * r₂) (b₁ * b₂) := by
  classical
  intro n k L col hk hn hcol hL hcolor
  rcases Nat.eq_zero_or_pos r₁ with hr₁ | hr₁
  · subst hr₁
    rw [zero_mul] at hcolor
    exact not_familyColorable_zero hcolor
  rcases Nat.eq_zero_or_pos r₂ with hr₂ | hr₂
  · subst hr₂
    rw [mul_zero] at hcolor
    exact not_familyColorable_zero hcolor
  have hrk : r₁ * r₂ * k = r₁ * r₂ * (k - 1) + r₁ * r₂ := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hr1 : 1 ≤ r₁ * r₂ := Nat.mul_pos hr₁ hr₂
  -- at least one color
  obtain ⟨L, hL1, hL, hcolor⟩ : ∃ L', 1 ≤ L' ∧ (r₁ * r₂ - 1) * L' < n - r₁ * r₂ * (k - 1) ∧
      FamilyColorable (r₁ * r₂) L' {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · exact ⟨1, le_rfl, by omega, hcolor.mono_colors (by omega)⟩
    · exact ⟨L, hpos, hL, hcolor⟩
  have hn0 : 0 < n := by
    have : 1 ≤ r₁ * r₂ * k := Nat.mul_pos hr1 hk
    omega
  have hb₁ : 0 < b₁ := by
    rcases Nat.eq_zero_or_pos b₁ with h0 | h
    · exfalso
      have h := hcol (col ⟨0, hn0⟩)
      rw [h0, zero_mul, Nat.le_zero, card_eq_zero] at h
      have : (⟨0, hn0⟩ : Fin n) ∈ univ.filter (fun v => col v = col ⟨0, hn0⟩) := by simp
      rw [h] at this
      simp at this
    · exact h
  obtain ⟨c, hc, hp⟩ := hcolor
  -- the arithmetic, with `r₁ = a + 1`, `r₂ = q + 1`, `k = j + 1`, `L = l + 1`
  obtain ⟨a, rfl⟩ : ∃ a, r₁ = a + 1 := ⟨r₁ - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r₂ = q + 1 := ⟨r₂ - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have hL' : (a * q + a + q) * (l + 1) < n - (a + 1) * (q + 1) * j := by
    have e1 : (a + 1) * (q + 1) - 1 = a * q + a + q := by ring_nf; omega
    simpa [e1] using hL
  obtain ⟨ha1, ha2, ha3, ha4⟩ := partitionBound_mul_arith a q j l n hL'
  set K := (l + 1) * q + (q + 1) * j + 1 with hK
  set F := {σ | σ ∈ kSets n (j + 1) ∧ IsTransversal col σ} with hF
  -- every `K`-set transversal to the pieces contains a monochromatic hyperedge
  have key : ∀ A ∈ {A | A ∈ kSets n K ∧ IsTransversal (refineCol col b₁) A},
      ∃ τ : Fin (q + 1) → Finset (Fin n), (∀ i, τ i ∈ F) ∧ (∀ i, τ i ⊆ A) ∧
        (∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) ∧ ∀ i i', c (τ i) = c (τ i') :=
    fun A hA => exists_mono_tuple_of_partitionBound h₂ col (by omega) ha1 (by simpa using ha2) c hc
      hA.1 (card_filter_le_of_isTransversal_refineCol hb₁ hcol hA.2)
  choose! τ hτF hτA hτd hτc using key
  have hnot := h₁ n K (l + 1) (refineCol col b₁) (by omega) ha3 (card_refineCol_le col hb₁)
    (by rw [hK, Nat.add_sub_cancel]; simpa using ha4)
  rw [not_familyColorable_iff] at hnot
  obtain ⟨A, hA, hAd, hAc⟩ := hnot (fun A => c (τ A 0)) (fun A hA => hc _ (hτF A hA 0))
  let σ : Fin ((a + 1) * (q + 1)) → Finset (Fin n) := fun x =>
    τ (A (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
  have hall : ∀ x, c (σ x) = c (τ (A 0) 0) := fun x =>
    (hτc _ (hA _) _ _).trans (hAc _ _)
  obtain ⟨x, y, hxy⟩ := hp σ (fun x => hτF _ (hA _) _) (by
    intro x y hne
    by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := by
        intro hj
        exact hne (finProdFinEquiv.symm.injective (Prod.ext hi hj))
      have := hτd _ (hA (finProdFinEquiv.symm x).1) _ _ hj
      simp only [σ]
      rwa [← hi]
    · exact (hAd _ _ hi).mono (hτA _ (hA _) _) (hτA _ (hA _) _))
  exact hxy ((hall x).trans (hall y).symm)

end Product

/-! ### The statement on partitions -/

/-- The partition statement for `r = 1` and singleton parts: there is a transversal `k`-set. -/
theorem partitionBound_one_one : PartitionBound 1 1 := by
  intro n k L col _ hn hcol _
  obtain ⟨σ, -, hσ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
    (by simpa using hn)
  refine not_familyColorable_one_of_mem (σ := σ) ⟨hσ, fun u _ v _ huv => ?_⟩
  by_contra hne
  have h2 : 2 ≤ (univ.filter fun w => col w = col u).card := by
    rw [← card_pair hne]
    refine card_le_card fun w hw => ?_
    rcases mem_insert.mp hw with rfl | hw
    · simp
    · rw [mem_singleton.mp hw]
      simp [huv]
  have := hcol (col u)
  omega

/-- **Schrijver's theorem for partitions** (the case `r = 2` of Lemma 3.4 of arXiv:1712.03456):
for parts of size at most `2`, `χ(KG^2(n, k; P)) ≥ n - 2(k - 1)`. The ground set is ordered
lexicographically by (part, element), so that every part is a pair of consecutive elements; a
cyclically stable set in this order is transversal to the partition. -/
theorem partitionBound_two_two : PartitionBound 2 2 := by
  classical
  intro n k L col hk hn hcol hL hcolor
  let g : Fin n ↪ ℕ ×ₗ Fin n :=
    ⟨fun v => toLex (col v, v), fun u v h => by
      simpa using congrArg (fun p => (ofLex p).2) h⟩
  set X : Finset (ℕ ×ₗ Fin n) := univ.map g with hX
  have hXcard : X.card = n := by simp [hX]
  apply not_familyColorable_two_cyclicallyStableSubsets X hk (by omega)
  have hsub : {A | A ∈ X.cyclicallyStableSubsets k} ⊆
      (fun σ => σ.map g) '' {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
    intro A hA
    have hA' : A ∈ X.cyclicallyStableSubsets k := hA
    obtain ⟨hAX, hAcard, hsep⟩ := Finset.mem_cyclicallyStableSubsets_iff.mp hA'
    set σ := univ.filter fun v => g v ∈ A with hσ
    have hmap : σ.map g = A := by
      ext z
      constructor
      · intro hz
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
        exact (mem_filter.mp hv).2
      · intro hz
        obtain ⟨v, -, rfl⟩ := mem_map.mp (hAX hz)
        exact mem_map_of_mem _ (by simp [hσ, hz])
    refine ⟨σ, ⟨?_, ?_⟩, hmap⟩
    · change σ.card = k
      rw [← card_map g, hmap, hAcard]
    · -- two elements of one part in `σ` have a third one of the part between them
      have key : ∀ u ∈ σ, ∀ v ∈ σ, u < v → col u ≠ col v := by
        intro u hu v hv huv hcuv
        have hgu : g u < g v := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hcuv, huv⟩)
        obtain ⟨⟨z, hz, hz1, hz2⟩, -⟩ :=
          hsep (g u) (mem_filter.mp hu).2 (g v) (mem_filter.mp hv).2 hgu
        obtain ⟨w, -, rfl⟩ := mem_map.mp hz
        have h1 := Prod.Lex.toLex_lt_toLex.mp hz1
        have h2 := Prod.Lex.toLex_lt_toLex.mp hz2
        simp only at h1 h2
        have hcw : col w = col u ∧ u < w ∧ w < v := by
          rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega
        have h3 : 2 < (univ.filter fun x => col x = col u).card :=
          two_lt_card_iff.mpr ⟨u, v, w, by simp, by simp [hcuv], by simp [hcw.1],
            huv.ne, hcw.2.1.ne, (hcw.2.2).ne'⟩
        have := hcol (col u)
        omega
      intro u hu v hv huv
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key u hu v hv h huv
      · exact key v hv u hu h huv.symm
  refine ((hcolor.map g).mono hsub).mono_colors ?_
  omega

/-- The partition statement for a prime number `r` and parts of size at most `r - 1`, from the
optimal colored Tverberg theorem and the color constraint theorem. -/
theorem partitionBound_prime {r : ℕ} (hr : r.Prime) : PartitionBound r (r - 1) :=
  fun _ _ _ col hk hn hcol hL => not_familyColorable_transversal_of_tcdWitness hr col hcol
    (tcdWitness_kSets hr.two_le hk
      (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn)) hL

/-- The partition statement for every `r ≥ 1` and parts of size at most
`multiplicityBound r` (the lower bound of Theorem 3.6 of arXiv:1712.03456): by induction on the
prime factors of `r` with `partitionBound_mul`, from the optimal colored Tverberg theorem for odd
primes and from Schrijver's theorem for `2`. -/
theorem partitionBound_multiplicityBound : ∀ r, 1 ≤ r → PartitionBound r (multiplicityBound r) := by
  intro r hr
  induction r using induction_on_primes with
  | zero => omega
  | one => simpa using partitionBound_one_one
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at hr
    rw [multiplicityBound_mul hp.ne_zero ha, multiplicityBound_prime hp]
    refine partitionBound_mul ?_ (ih (Nat.one_le_iff_ne_zero.mpr ha))
    unfold primeMultiplicity
    split_ifs with h2
    · subst h2
      exact partitionBound_two_two
    · exact partitionBound_prime hp

/-- `j - 1 ≤ multiplicityBound r` if `r` has a prime factor `p ≥ j`. -/
theorem sub_one_le_multiplicityBound {r p j : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hpr : p ∣ r)
    (hj : j ≤ p) : j - 1 ≤ multiplicityBound r := by
  obtain ⟨a, rfl⟩ := hpr
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hr
  rw [multiplicityBound_mul hp.ne_zero ha, multiplicityBound_prime hp]
  have h1 := (one_le_multiplicityBound_and_le (Nat.one_le_iff_ne_zero.2 ha)).1
  have h2 : j - 1 ≤ primeMultiplicity p := by
    unfold primeMultiplicity
    split_ifs <;> omega
  exact h2.trans (Nat.le_mul_of_pos_right _ h1)

/-! ### Families of sets with bounded multiplicities -/

/-- **Monochromatic sets with bounded multiplicities** (J. Aslam, S. Chen, E. Coldren, F. Frick and
L. Setiabrata, arXiv:1712.03456, Theorem 3.7): let `s` be a function on a finite set `X` with
`s x ≤ multiplicityBound r` for all `x` and `∑ s ≥ r k + (r - 1)(L - 1)`. If the `k`-subsets of `X`
are divided into `L` classes, then there are `r` sets of one class, not necessarily different, such
that every element `x` is in at most `s x` of them. -/
theorem exists_monochromatic_card_le {X : Type*} [Fintype X] [DecidableEq X] {r k L : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (s : X → ℕ) (hs : ∀ x, s x ≤ multiplicityBound r)
    (hX : r * k + (r - 1) * (L - 1) ≤ ∑ x, s x) (c : {A : Finset X // A.card = k} → Fin L) :
    ∃ A : Fin r → {A : Finset X // A.card = k}, (∀ i j, c (A i) = c (A j)) ∧
      ∀ x, (univ.filter fun i => x ∈ (A i).1).card ≤ s x := by
  classical
  let e : Fin (Fintype.card (Σ x, Fin (s x))) ≃ Σ x, Fin (s x) := (Fintype.equivFin _).symm
  let π : Fin (Fintype.card (Σ x, Fin (s x))) → X := fun v => (e v).1
  let f : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let col : Fin (Fintype.card (Σ x, Fin (s x))) → ℕ := fun v => (f (π v)).val
  have hcolπ {u v} : col u = col v ↔ π u = π v :=
    ⟨fun h => f.injective (Fin.ext h), fun h => by simp only [col, h]⟩
  have hfiber (x : X) : (univ.filter fun v => π v = x).card = s x := by
    rw [← Fintype.card_subtype, ← Fintype.card_fin (s x)]
    exact Fintype.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype x))
  have hcard : Fintype.card (Σ x, Fin (s x)) = ∑ x, s x := by simp
  have hcol (a : ℕ) : (univ.filter fun v => col v = a).card ≤ multiplicityBound r := by
    rcases (univ.filter fun v => col v = a).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, card_empty]
      exact Nat.zero_le _
    · obtain rfl := (mem_filter.1 hv).2
      simp only [hcolπ]
      exact (hfiber _).trans_le (hs _)
  have hrk : r * k = r * (k - 1) + r := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hL : (r - 1) * L ≤ (r - 1) * (L - 1) + (r - 1) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hnot := partitionBound_multiplicityBound r hr _ k L col hk (by omega) hcol (by omega)
  rw [not_familyColorable_iff] at hnot
  have himg {σ : Finset (Fin (Fintype.card (Σ x, Fin (s x))))}
      (hσ : σ ∈ {σ | σ ∈ kSets _ k ∧ IsTransversal col σ}) : (σ.image π).card = k :=
    (card_image_of_injOn fun u hu v hv h => hσ.2 hu hv (hcolπ.2 h)).trans hσ.1
  obtain ⟨σ, hσ, hd, hc⟩ := hnot
    (fun σ => if h : (σ.image π).card = k then (c ⟨_, h⟩).val else 0) fun σ hσ => by
      rw [dite_eq_left (himg hσ)]
      exact (c _).2
  refine ⟨fun i => ⟨_, himg (hσ i)⟩, fun i j => ?_, fun x => ?_⟩
  · have h := hc i j
    rw [dite_eq_left (himg (hσ i)), dite_eq_left (himg (hσ j))] at h
    exact Fin.ext h
  · have hex (i) (hi : x ∈ (σ i).image π) : ∃ v ∈ σ i, π v = x := mem_image.1 hi
    rw [← hfiber x]
    refine card_le_card_of_forall_subsingleton (fun i v => v ∈ σ i) (fun i hi => ?_)
      fun v _ i hi j hj => ?_
    · obtain ⟨v, hv, hvx⟩ := hex i (mem_filter.1 hi).2
      exact ⟨v, mem_filter.2 ⟨mem_univ v, hvx⟩, hv⟩
    · by_contra hne
      exact disjoint_left.1 (hd i j hne) hi.2 hj.2

/-- **Monochromatic `j`-wise disjoint sets** (K. S. Sarkaria; for `j - 1 ≤ multiplicityBound r`
proved by J. Aslam, S. Chen, E. Coldren, F. Frick and L. Setiabrata, arXiv:1712.03456, Theorem 1.1):
if `(j - 1) |X| ≥ r k + (r - 1)(L - 1)` and the `k`-subsets of `X` are divided into `L` classes,
then there are `r` sets of one class, not necessarily different, such that every `j` of them have no
common element. -/
theorem exists_monochromatic_jwise {X : Type*} [Fintype X] {r k L j : ℕ} (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hjr : j - 1 ≤ multiplicityBound r)
    (hX : r * k + (r - 1) * (L - 1) ≤ (j - 1) * Fintype.card X)
    (c : {A : Finset X // A.card = k} → Fin L) :
    ∃ A : Fin r → {A : Finset X // A.card = k}, (∀ i i', c (A i) = c (A i')) ∧
      ∀ T : Finset (Fin r), T.card = j → ¬∃ x, ∀ i ∈ T, x ∈ (A i).1 := by
  classical
  obtain ⟨A, hA, h⟩ := exists_monochromatic_card_le hr hk (fun _ : X => j - 1) (fun _ => hjr)
    (by simpa [Nat.mul_comm] using hX) c
  refine ⟨A, hA, fun T hT ⟨x, hx⟩ => ?_⟩
  have h1 : T ⊆ univ.filter fun i => x ∈ (A i).1 := fun i hi =>
    mem_filter.2 ⟨mem_univ i, hx i hi⟩
  have h2 := (card_le_card h1).trans (h x)
  omega

end TopComb.PartitionKneser
