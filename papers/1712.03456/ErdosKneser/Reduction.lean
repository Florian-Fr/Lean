module

public import ErdosKneser.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Lemmas 3.1 and 3.2 of arXiv:1712.03456: the reductions

* `lemma_3_1`: Lemma 3.1, `χ(KG^r_s(n, k)) ≥ χ(KG^r(N, k; P))` for `N = s_1 + ⋯ + s_n` and the
  partition `P` of `[N]` into consecutive blocks of sizes `s_1, …, s_n`: a proper coloring of
  `KG^r_s(n, k)` gives one of `KG^r(N, k; P)` with the same colors;
  `multiColoringOn_blockCol` is the same for a family `F` in place of the `k`-sets.
* `lemma_3_2`: Lemma 3.2, the prime-factor induction: the partition statements for `(r₁, b₁)` and
  `(r₂, b₂)` give the one for `(r₁ r₂, b₁ b₂)`.

The proofs are the paper's. For Lemma 3.1, a set transversal to the blocks projects injectively
to `[n]`, and `r` pairwise disjoint such sets project to sets in which `i` lies in at most `s_i`
of them. For Lemma 3.2, each part of size at most `b₁ b₂` is split into at most `b₂` pieces of
size at most `b₁`; every `K₁`-set transversal to the pieces, `K₁ = L(r₂ - 1) + r₂(k - 1) + 1`,
contains a monochromatic hyperedge of `r₂` sets by the statement for `r₂`, and takes its color;
the statement for `r₁` gives `r₁` pairwise disjoint `K₁`-sets of one color, and their hyperedges
form a monochromatic hyperedge of `r₁ r₂` sets.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

/-! ### Lemma 3.1 -/

/-- Lemma 3.1 of arXiv:1712.03456 for a family `F`: a proper coloring of `KG^r_s(F)` colors the
Kneser hypergraph of the sets transversal to the blocks of sizes `s_i` whose projection lies in
`F`. -/
theorem multiColoringOn_blockCol {n r L : ℕ} (s : Fin n → ℕ) {F : Set (Finset (Fin n))}
    {c : Finset (Fin n) → Fin L} (hc : MultiColoringOn r s F c) :
    FamilyColorable r L
      {σ | IsTransversal (blockCol s) σ ∧ σ.image (blockCol s) ∈ F} := by
  classical
  refine ⟨fun σ => (c (σ.image (blockCol s))).val, fun σ _ => (c _).isLt, ?_⟩
  intro σ hσ hd
  obtain ⟨j, j', hjj'⟩ := hc (fun j => (σ j).image (blockCol s)) (fun j => (hσ j).2) (by
    intro i
    have hex : ∀ j ∈ univ.filter (fun j => i ∈ (σ j).image (blockCol s)),
        ∃ x ∈ σ j, blockCol s x = i := by
      intro j hj
      simpa using (mem_filter.mp hj).2
    by_cases hN : Nonempty (Fin (∑ i, s i))
    swap
    · refine le_of_eq_of_le (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ hj => ?_))
        (Nat.zero_le _)
      obtain ⟨x, -, -⟩ := hex j (by simpa using hj)
      exact hN ⟨x⟩
    choose! x hx using hex
    rw [← card_blockCol s i]
    apply card_le_card_of_injOn x
    · intro j hj
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact (hx j hj).2
    · intro j hj j' hj' h
      by_contra hne
      exact disjoint_left.mp (hd j j' hne) (hx j hj).1 (h ▸ (hx j' hj').1))
  exact ⟨j, j', fun h => hjj' (Fin.ext h)⟩

/-- **Lemma 3.1 of arXiv:1712.03456**: for `1 ≤ s_i ≤ r - 1`, a proper coloring of
`KG^r_s(n, k)` with `L` colors gives a proper coloring of `KG^r(N, k; P)` with `L` colors, where
`N = s_1 + ⋯ + s_n` and `P` is the partition of `[N]` into consecutive blocks of sizes
`s_1, …, s_n`; so `χ(KG^r_s(n, k)) ≥ χ(KG^r(N, k; P))`. -/
theorem lemma_3_1 {n r k L : ℕ} (s : Fin n → ℕ) (_hs : ∀ i, 1 ≤ s i ∧ s i ≤ r - 1)
    {c : Finset (Fin n) → Fin L} (hc : MultiColoring r s k c) :
    FamilyColorable r L {σ | σ ∈ kSets (∑ i, s i) k ∧ IsTransversal (blockCol s) σ} := by
  classical
  refine (multiColoringOn_blockCol s hc).mono fun σ hσ => ⟨hσ.2, ?_⟩
  change (σ.image (blockCol s)).card = k
  rw [hσ.2.card_image]
  exact hσ.1

/-! ### Lemma 3.2 -/

section Lemma32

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

/-- The step of Lemma 3.2 of arXiv:1712.03456 inside one `K`-set `A`: if `A` meets every part in at
most `b₂` elements, the statement for `(r₂, b₂)`, transported to `A`, gives a monochromatic
hyperedge of `r₂` pairwise disjoint transversal `k`-subsets of `A`. -/
theorem exists_mono_tuple_of_partBound {r₂ b₂ k L K : ℕ} (h₂ : PartBound r₂ b₂)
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

/-- The arithmetic of Lemma 3.2 of arXiv:1712.03456, with `r₁ = a + 1`, `r₂ = b + 1`,
`k = j + 1`, `L = l + 1` and `K₁ = L(r₂ - 1) + r₂(k - 1) + 1`. -/
theorem lemma_3_2_arith (a b j l n : ℕ)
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
theorem lemma_3_2 {r₁ r₂ b₁ b₂ : ℕ} (h₁ : PartBound r₁ b₁) (h₂ : PartBound r₂ b₂) :
    PartBound (r₁ * r₂) (b₁ * b₂) := by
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
  obtain ⟨ha1, ha2, ha3, ha4⟩ := lemma_3_2_arith a q j l n hL'
  set K := (l + 1) * q + (q + 1) * j + 1 with hK
  set F := {σ | σ ∈ kSets n (j + 1) ∧ IsTransversal col σ} with hF
  -- every `K`-set transversal to the pieces contains a monochromatic hyperedge
  have key : ∀ A ∈ {A | A ∈ kSets n K ∧ IsTransversal (refineCol col b₁) A},
      ∃ τ : Fin (q + 1) → Finset (Fin n), (∀ i, τ i ∈ F) ∧ (∀ i, τ i ⊆ A) ∧
        (∀ i i', i ≠ i' → Disjoint (τ i) (τ i')) ∧ ∀ i i', c (τ i) = c (τ i') :=
    fun A hA => exists_mono_tuple_of_partBound h₂ col (by omega) ha1 (by simpa using ha2) c hc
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

end Lemma32

end ErdosKneser
