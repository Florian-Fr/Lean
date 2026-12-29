module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Rat.Cast.Order
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner

/-!
# A lower bound for the number of missing faces

Let `K` be a finite simplicial complex with `n` vertices, `f_i` faces of dimension `i` and `m_i`
missing faces of dimension `i`; a missing face is a set that is not a face, all of whose nonempty
proper subsets are faces. For `k ≥ 1`

`m_k ≥ k² / ((k + 1) binom n (k - 1)) f_{k-1}² - (n (k - 1) - k (k - 2)) / (k + 1) f_{k-1} - f_k`.

For `k = 2` this is the bound of A. W. Goodman for the number of triangles of a graph.

* `TopComb.NearlyNeighborly.missingFaceCount`: the numbers `m_k`.
* `TopComb.NearlyNeighborly.goodmanBound_le_missingFaceCount`: the bound.
* `TopComb.NearlyNeighborly.goodmanBound_eq_missingFaceCount_iff`: **equality** holds if
  and only if every set of `k - 1` vertices is in the same number of `k`-sets that are not faces,
  and no set of `k + 1` vertices contains `i` such `k`-sets with `2 ≤ i ≤ k`.

For a set `t` of `k + 1` vertices let `c t` be the number of its subsets with `k` elements that are
faces. The polynomial `c (c - k)` is `k + 1` for `c = k + 1` and at most `0` for `0 ≤ c ≤ k`, with
equality only for `c = 0` and `c = k`; its sum over all `t` is at most `(k + 1) (f_k + m_k)`. The
sum of the `c t (c t - 1)` is the sum of the `d L (d L - 1)`, where `d L` is the number of faces
with `k` elements that contain the set `L` with `k - 1` elements, and the inequality of Cauchy and
Schwarz gives the bound.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Theorem 5.3.
* A. W. Goodman, *On sets of acquaintances and strangers at any party*, Amer. Math. Monthly 66
  (1959), 778–783.
-/

@[expose] public section

open Finset

namespace TopComb.NearlyNeighborly

/-! ### Families of `k`-sets -/

section Family

variable {α : Type*} [DecidableEq α] {V : Finset α} {A : Finset (Finset α)} {k : ℕ}

/-- The number of sets of the family `A` that are subsets of `t`. -/
def subsetCount (A : Finset (Finset α)) (t : Finset α) : ℕ := #{s ∈ A | s ⊆ t}

/-- The number of sets of the family `A` that contain `L`. -/
def supersetCount (A : Finset (Finset α)) (L : Finset α) : ℕ := #{s ∈ A | L ⊆ s}

theorem subsetCount_le (hA : ∀ s ∈ A, #s = k) {t : Finset α} (ht : #t = k + 1) :
    subsetCount A t ≤ k + 1 := by
  have h : {s ∈ A | s ⊆ t} ⊆ t.powersetCard k := fun s hs => by
    rw [mem_filter] at hs
    exact mem_powersetCard.2 ⟨hs.2, hA s hs.1⟩
  refine (card_le_card h).trans ?_
  rw [card_powersetCard, ht, Nat.choose_succ_self_right]

theorem subsetCount_eq_iff (hA : ∀ s ∈ A, #s = k) {t : Finset α} (ht : #t = k + 1) :
    subsetCount A t = k + 1 ↔ t.powersetCard k ⊆ A := by
  have h : {s ∈ A | s ⊆ t} ⊆ t.powersetCard k := fun s hs => by
    rw [mem_filter] at hs
    exact mem_powersetCard.2 ⟨hs.2, hA s hs.1⟩
  have hc : #(t.powersetCard k) = k + 1 := by
    rw [card_powersetCard, ht, Nat.choose_succ_self_right]
  constructor
  · intro h1 s hs
    have h2 := eq_of_subset_of_card_le h (by rw [hc]; exact h1.ge)
    exact (mem_filter.1 (h2 ▸ hs)).1
  · intro h1
    rw [subsetCount, ← hc]
    refine congrArg card (h.antisymm fun s hs => mem_filter.2 ⟨h1 hs, (mem_powersetCard.1 hs).1⟩)

/-- Each `k`-subset of `V` lies in `|V| - k` subsets with `k + 1` elements. -/
theorem sum_subsetCount (hA : A ⊆ V.powersetCard k) :
    ∑ t ∈ V.powersetCard (k + 1), subsetCount A t = (#V - k) * #A := by
  simp only [subsetCount, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [sum_const_nat (m := #V - k), Nat.mul_comm]
  intro s hs
  obtain ⟨hsV, hsk⟩ := mem_powersetCard.1 (hA hs)
  rw [← hsk, ← card_sdiff_of_subset hsV]
  symm
  refine card_bij (fun v _ => insert v s) (fun v hv => ?_) (fun v hv w hw h => ?_) fun t ht => ?_
  · rw [mem_sdiff] at hv
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hv.1 hsV, ?_⟩, subset_insert _ _⟩
    rw [card_insert_of_notMem hv.2]
  · rw [mem_sdiff] at hv hw
    have h1 : v ∈ insert w s := h ▸ mem_insert_self v s
    exact (mem_insert.1 h1).resolve_right hv.2
  · rw [mem_filter, mem_powersetCard] at ht
    obtain ⟨v, hv⟩ := card_eq_one.1 (show #(t \ s) = 1 by
      rw [card_sdiff_of_subset ht.2, ht.1.2]; omega)
    have hvt : v ∈ t \ s := hv ▸ mem_singleton_self v
    refine ⟨v, mem_sdiff.2 ⟨ht.1.1 (mem_sdiff.1 hvt).1, (mem_sdiff.1 hvt).2⟩, ?_⟩
    rw [insert_eq, ← hv, sdiff_union_of_subset ht.2]

/-- Each `k`-set has `k` subsets with `k - 1` elements. -/
theorem sum_supersetCount (hA : A ⊆ V.powersetCard (k + 1)) :
    ∑ L ∈ V.powersetCard k, supersetCount A L = (k + 1) * #A := by
  simp only [supersetCount, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  rw [sum_const_nat (m := k + 1), Nat.mul_comm]
  intro s hs
  obtain ⟨hsV, hsk⟩ := mem_powersetCard.1 (hA hs)
  have h : {L ∈ V.powersetCard k | L ⊆ s} = s.powersetCard k := by
    ext L
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsV, h.2⟩, h.1⟩⟩
  rw [h, card_powersetCard, hsk, Nat.choose_succ_self_right]

/-- The pairs of different `(k + 1)`-sets of `A` in a common `(k + 2)`-set are the pairs of
different sets of `A` with `k` common elements. -/
theorem sum_subsetCount_mul_eq (hA : A ⊆ V.powersetCard (k + 1)) :
    ∑ t ∈ V.powersetCard (k + 2), subsetCount A t * (subsetCount A t - 1) =
      ∑ L ∈ V.powersetCard k, supersetCount A L * (supersetCount A L - 1) := by
  have hoff : ∀ B : Finset (Finset α), #B * (#B - 1) = #B.offDiag := fun B => by
    rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  simp only [subsetCount, supersetCount, hoff]
  rw [← card_sigma, ← card_sigma]
  have key : ∀ s ∈ A, ∀ s' ∈ A, s ≠ s' → ∀ t, #t = k + 2 → s ⊆ t → s' ⊆ t →
      #(s ∩ s') = k ∧ s ∪ s' = t := fun s hs s' hs' hne t ht hst hst' => by
    have h1 := (mem_powersetCard.1 (hA hs)).2
    have h2 := (mem_powersetCard.1 (hA hs')).2
    have h3 := card_le_card (union_subset hst hst')
    have h4 := card_union_add_card_inter s s'
    have h5 : k + 1 < #(s ∪ s') := by
      by_contra h
      have h6 := eq_of_subset_of_card_le (subset_union_left (s₁ := s) (s₂ := s')) (by omega)
      have h7 := eq_of_subset_of_card_le (subset_union_right (s₁ := s) (s₂ := s')) (by omega)
      exact hne (h6.trans h7.symm)
    exact ⟨by omega, eq_of_subset_of_card_le (union_subset hst hst') (by omega)⟩
  refine card_bij' (fun x _ => ⟨x.2.1 ∩ x.2.2, x.2⟩) (fun x _ => ⟨x.2.1 ∪ x.2.2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨t, s, s'⟩ h
    simp only [mem_sigma, mem_offDiag, mem_filter, mem_powersetCard] at h ⊢
    obtain ⟨⟨htV, ht⟩, ⟨hs, hst⟩, ⟨hs', hst'⟩, hne⟩ := h
    obtain ⟨h1, h2⟩ := key s hs s' hs' hne t ht hst hst'
    exact ⟨⟨(inter_subset_left.trans hst).trans htV, h1⟩, ⟨hs, inter_subset_left⟩,
      ⟨hs', inter_subset_right⟩, hne⟩
  · rintro ⟨L, s, s'⟩ h
    simp only [mem_sigma, mem_offDiag, mem_filter, mem_powersetCard] at h ⊢
    obtain ⟨⟨-, hL⟩, ⟨hs, hst⟩, ⟨hs', hst'⟩, hne⟩ := h
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 (hA hs)
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 (hA hs')
    have h5 := card_union_add_card_inter s s'
    have h6 := card_le_card (subset_inter hst hst')
    have h7 : #(s ∩ s') ≠ k + 1 := fun h =>
      hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have h8 := card_le_card (inter_subset_left (s₁ := s) (s₂ := s'))
    exact ⟨⟨union_subset h1 h3, by omega⟩, ⟨hs, subset_union_left⟩, ⟨hs', subset_union_right⟩, hne⟩
  · rintro ⟨t, s, s'⟩ h
    simp only [mem_sigma, mem_offDiag, mem_filter, mem_powersetCard] at h ⊢
    obtain ⟨⟨htV, ht⟩, ⟨hs, hst⟩, ⟨hs', hst'⟩, hne⟩ := h
    rw [(key s hs s' hs' hne t ht hst hst').2]
  · rintro ⟨L, s, s'⟩ h
    simp only [mem_sigma, mem_offDiag, mem_filter, mem_powersetCard] at h ⊢
    obtain ⟨⟨-, hL⟩, ⟨hs, hst⟩, ⟨hs', hst'⟩, hne⟩ := h
    have h2 := (mem_powersetCard.1 (hA hs)).2
    have h4 := (mem_powersetCard.1 (hA hs')).2
    have h7 : #(s ∩ s') ≠ k + 1 := fun h =>
      hne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have h8 := card_le_card (inter_subset_left (s₁ := s) (s₂ := s'))
    rw [eq_of_subset_of_card_le (subset_inter hst hst') (by omega)]

theorem cast_mul_sub_one (a : ℕ) : ((a * (a - 1) : ℕ) : ℚ) = (a : ℚ) ^ 2 - a := by
  cases a with
  | zero => simp
  | succ a => push_cast [Nat.add_sub_cancel]; ring

/-- The sum of the squares of the numbers of sets of `A` that contain a `k`-set. -/
theorem sum_supersetCount_sq (hA : A ⊆ V.powersetCard (k + 1)) (hV : k + 1 ≤ #V) :
    ∑ t ∈ V.powersetCard (k + 2), (subsetCount A t : ℚ) * (subsetCount A t - (k + 1)) =
      ∑ L ∈ V.powersetCard k, (supersetCount A L : ℚ) ^ 2 -
        (#V * k - (k + 1) * (k - 1)) * #A := by
  have h1 := congrArg (Nat.cast : ℕ → ℚ) (sum_subsetCount_mul_eq hA)
  have h2 := congrArg (Nat.cast : ℕ → ℚ) (sum_subsetCount hA)
  have h3 := congrArg (Nat.cast : ℕ → ℚ) (sum_supersetCount hA)
  rw [Nat.cast_sum, Nat.cast_sum] at h1
  simp only [cast_mul_sub_one, sum_sub_distrib] at h1
  push_cast [Nat.cast_sub hV] at h2 h3
  rw [h2, h3] at h1
  have h4 : ∑ t ∈ V.powersetCard (k + 2), (subsetCount A t : ℚ) * (subsetCount A t - (k + 1)) =
      ∑ t ∈ V.powersetCard (k + 2), (subsetCount A t : ℚ) ^ 2 -
        (k + 1) * ∑ t ∈ V.powersetCard (k + 2), (subsetCount A t : ℚ) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [h4, h2]
  linear_combination h1

/-- The case distinction for `c (c - (k + 1))`, `0 ≤ c ≤ k + 2`. -/
theorem mul_sub_le_ite {c k : ℕ} (hc : c ≤ k + 2) :
    (c : ℚ) * (c - (k + 1)) ≤ (if c = k + 2 then (k + 2 : ℚ) else 0) ∧
      ((c : ℚ) * (c - (k + 1)) = (if c = k + 2 then (k + 2 : ℚ) else 0) ↔
        c = 0 ∨ c = k + 1 ∨ c = k + 2) := by
  rcases Nat.lt_or_ge c (k + 2) with h | h
  · have h1 : (c : ℚ) ≤ k + 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    rw [ite_eq_right h.ne]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) (by linarith), ?_⟩
    rw [mul_eq_zero, sub_eq_zero, Nat.cast_eq_zero]
    have h2 : (c : ℚ) = k + 1 ↔ c = k + 1 := by exact_mod_cast Iff.rfl
    rw [h2]
    omega
  · obtain rfl : c = k + 2 := le_antisymm hc h
    rw [ite_eq_left rfl]
    push_cast
    refine ⟨by linarith, iff_of_true (by ring) (Or.inr (Or.inr rfl))⟩

/-- **The bound for families of sets.** Let `A` be a family of `(k + 1)`-subsets of `V`, and let `m`
be the number of `(k + 2)`-subsets of `V` all of whose `(k + 1)`-subsets are in `A`. Then
`(k + 1)² |A|² / binom |V| k - (|V| k - (k + 1) (k - 1)) |A| ≤ (k + 2) m`, and there is equality if
and only if every `k`-subset of `V` is in the same number of sets of `A` and no `(k + 2)`-subset
contains `c` sets of `A` with `1 ≤ c ≤ k`. -/
theorem family_bound (hA : A ⊆ V.powersetCard (k + 1)) (hV : k + 1 ≤ #V) :
    ((k + 1 : ℚ) ^ 2 * #A ^ 2 / (#V).choose k - (#V * k - (k + 1) * (k - 1)) * #A ≤
        (k + 2) * #{t ∈ V.powersetCard (k + 2) | t.powersetCard (k + 1) ⊆ A}) ∧
      ((k + 1 : ℚ) ^ 2 * #A ^ 2 / (#V).choose k - (#V * k - (k + 1) * (k - 1)) * #A =
          (k + 2) * #{t ∈ V.powersetCard (k + 2) | t.powersetCard (k + 1) ⊆ A} ↔
        (∀ L ∈ V.powersetCard k, ∀ L' ∈ V.powersetCard k,
          supersetCount A L = supersetCount A L') ∧
        ∀ t ∈ V.powersetCard (k + 2), subsetCount A t = 0 ∨ subsetCount A t = k + 1 ∨
          subsetCount A t = k + 2) := by
  have hAk : ∀ s ∈ A, #s = k + 1 := fun s hs => (mem_powersetCard.1 (hA hs)).2
  have hpos : (0 : ℚ) < (#V).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  -- the inequality for the sets with `k + 2` elements
  have h1 : (k + 2 : ℚ) * #{t ∈ V.powersetCard (k + 2) | t.powersetCard (k + 1) ⊆ A} =
      ∑ t ∈ V.powersetCard (k + 2), if subsetCount A t = k + 2 then (k + 2 : ℚ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    exact filter_congr fun t ht => (subsetCount_eq_iff hAk (mem_powersetCard.1 ht).2).symm
  have h2 : ∀ t ∈ V.powersetCard (k + 2), subsetCount A t ≤ k + 2 := fun t ht =>
    subsetCount_le hAk (mem_powersetCard.1 ht).2
  have h3 := sum_le_sum fun t ht => (mul_sub_le_ite (h2 t ht)).1
  have h3' := sum_eq_sum_iff_of_le fun t ht => (mul_sub_le_ite (h2 t ht)).1
  rw [← h1, sum_supersetCount_sq hA hV] at h3 h3'
  have h4 : (∀ t ∈ V.powersetCard (k + 2), (subsetCount A t : ℚ) * (subsetCount A t - (k + 1)) =
      if subsetCount A t = k + 2 then (k + 2 : ℚ) else 0) ↔
        ∀ t ∈ V.powersetCard (k + 2), subsetCount A t = 0 ∨ subsetCount A t = k + 1 ∨
          subsetCount A t = k + 2 := forall₂_congr fun t ht => (mul_sub_le_ite (h2 t ht)).2
  rw [h4] at h3'
  -- the inequality of Cauchy and Schwarz
  set q : ℚ := (k + 1) * #A / (#V).choose k with hq
  have hsum : ∑ L ∈ V.powersetCard k, (supersetCount A L : ℚ) = (k + 1) * #A := by
    exact_mod_cast sum_supersetCount hA
  have h5 : ∑ L ∈ V.powersetCard k, ((supersetCount A L : ℚ) - q) ^ 2 =
      ∑ L ∈ V.powersetCard k, (supersetCount A L : ℚ) ^ 2 -
        (k + 1 : ℚ) ^ 2 * #A ^ 2 / (#V).choose k := by
    have : ∀ L ∈ V.powersetCard k, ((supersetCount A L : ℚ) - q) ^ 2 =
        (supersetCount A L : ℚ) ^ 2 - 2 * q * supersetCount A L + q ^ 2 := fun L _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const,
      card_powersetCard, nsmul_eq_mul, hq]
    field_simp
    ring
  have h6 : 0 ≤ ∑ L ∈ V.powersetCard k, ((supersetCount A L : ℚ) - q) ^ 2 :=
    sum_nonneg fun L _ => sq_nonneg _
  have h7 : ∑ L ∈ V.powersetCard k, ((supersetCount A L : ℚ) - q) ^ 2 = 0 ↔
      ∀ L ∈ V.powersetCard k, ∀ L' ∈ V.powersetCard k,
        supersetCount A L = supersetCount A L' := by
    rw [sum_eq_zero_iff_of_nonneg fun L _ => sq_nonneg _]
    constructor
    · intro h L hL L' hL'
      have a := pow_eq_zero_iff (two_ne_zero) |>.1 (h L hL)
      have b := pow_eq_zero_iff (two_ne_zero) |>.1 (h L' hL')
      exact_mod_cast (sub_eq_zero.1 a).trans (sub_eq_zero.1 b).symm
    · intro h L hL
      have a : ((#V).choose k : ℚ) * supersetCount A L = (k + 1) * #A := by
        rw [← hsum, sum_congr rfl fun L' hL' => by rw [h L' hL' L hL], sum_const,
          card_powersetCard, nsmul_eq_mul]
      rw [hq, ← a, mul_div_cancel_left₀ _ hpos.ne', sub_self, zero_pow two_ne_zero]
  constructor
  · linarith
  · rw [← h7, ← h3']
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h8, h9⟩
      linarith

end Family

/-! ### Simplicial complexes -/

section Complex

open PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {k : ℕ}

/-- The number `m_k` of missing faces of dimension `k` of `K`: the sets with `k + 1` elements that
are not faces, all of whose nonempty proper subsets are faces. -/
noncomputable def missingFaceCount (K : PreAbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  {σ : Finset ι | K.IsMinimalNonFace σ ∧ σ.card = k + 1}.ncard

/-- The finite set of vertices of a finite complex. -/
noncomputable def vertexFinset (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) :
    Finset ι :=
  (hK.preimage (f := fun v : ι => ({v} : Finset ι)) singleton_injective.injOn).toFinset

theorem mem_vertexFinset (hK : K.faces.Finite) {v : ι} :
    v ∈ vertexFinset K hK ↔ ({v} : Finset ι) ∈ K := by
  rw [vertexFinset, Set.Finite.mem_toFinset]
  rfl

theorem subset_vertexFinset (hK : K.faces.Finite) {σ : Finset ι} (hσ : σ ∈ K) :
    σ ⊆ vertexFinset K hK := fun v hv => (mem_vertexFinset hK).2
  ((K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.2 hv) (singleton_nonempty v))

theorem card_vertexFinset (hK : K.faces.Finite) : #(vertexFinset K hK) = K.faceCount 0 := by
  classical
  rw [faceCount_def, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ singleton_injective]
  congr 1
  ext σ
  simp only [Set.mem_image, mem_coe, mem_vertexFinset, Set.mem_ofPred_eq, zero_add, card_eq_one]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨h ▸ hv, v, h.symm⟩, fun ⟨hσ, v, h⟩ => ⟨v, h ▸ hσ, h.symm⟩⟩

theorem subset_vertexFinset_of_isMinimalNonFace (hK : K.faces.Finite) {σ : Finset ι}
    (hσ : K.IsMinimalNonFace σ) (h2 : 2 ≤ #σ) : σ ⊆ vertexFinset K hK := fun v hv =>
  (mem_vertexFinset hK).2 ((isMinimalNonFace_iff.1 hσ).2.2 (singleton_nonempty v)
    ⟨singleton_subset_iff.2 hv, fun h => by
      have := card_le_card h
      rw [card_singleton] at this
      omega⟩)

open Classical in
/-- The faces of `K` with `k` elements. -/
noncomputable def facesOfCard (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite) (k : ℕ) :
    Finset (Finset ι) :=
  {σ ∈ (vertexFinset K hK).powersetCard k | σ ∈ K}

theorem card_facesOfCard (hK : K.faces.Finite) (k : ℕ) :
    #(facesOfCard K hK (k + 1)) = K.faceCount k := by
  classical
  rw [faceCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext σ
  simp only [facesOfCard, coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_vertexFinset hK h.1, h.2⟩, h.1⟩⟩

theorem finite_setOf_isMinimalNonFace (hK : K.faces.Finite) (k : ℕ) :
    {σ : Finset ι | K.IsMinimalNonFace σ ∧ σ.card = k + 2}.Finite := by
  refine ((vertexFinset K hK).powersetCard (k + 2)).finite_toSet.subset fun σ h => ?_
  exact mem_coe.2 (mem_powersetCard.2
    ⟨subset_vertexFinset_of_isMinimalNonFace hK h.1 (by have := h.2; omega), h.2⟩)

open Classical in
/-- The sets with `k + 2` vertices all of whose subsets with `k + 1` elements are faces are the
faces and the missing faces of dimension `k + 1`. -/
theorem card_filter_powersetCard_subset (hK : K.faces.Finite) (k : ℕ) :
    #{t ∈ (vertexFinset K hK).powersetCard (k + 2) |
      t.powersetCard (k + 1) ⊆ facesOfCard K hK (k + 1)} =
        missingFaceCount K (k + 1) + K.faceCount (k + 1) := by
  have hdown : ∀ t ∈ (vertexFinset K hK).powersetCard (k + 2),
      (t.powersetCard (k + 1) ⊆ facesOfCard K hK (k + 1) ↔
        ∀ s, s.Nonempty → s ⊂ t → s ∈ K) := fun t ht => by
    obtain ⟨htV, ht2⟩ := mem_powersetCard.1 ht
    constructor
    · intro h s hs hst
      have hlt := card_lt_card hst
      obtain ⟨r, hsr, hrt, hr⟩ := exists_subsuperset_card_eq hst.subset
        (show #s ≤ k + 1 by omega) (by omega)
      have := (mem_filter.1 (h (mem_powersetCard.2 ⟨hrt, hr⟩))).2
      exact (K.isRelLowerSet_faces this).2 hsr hs
    · intro h s hs
      obtain ⟨hst, hs1⟩ := mem_powersetCard.1 hs
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨hst.trans htV, hs1⟩, h s ?_ ?_⟩
      · exact card_pos.1 (by omega)
      · exact ⟨hst, fun h => by have := card_le_card h; omega⟩
  have hfin := finite_setOf_isMinimalNonFace hK k
  have hfin' : {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1 + 1}.Finite := hK.subset fun σ h => h.1
  have hdisj : Disjoint {σ : Finset ι | K.IsMinimalNonFace σ ∧ σ.card = k + 1 + 1}
      {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1 + 1} :=
    Set.disjoint_left.2 fun σ h h' => (isMinimalNonFace_iff.1 h.1).2.1 h'.1
  rw [missingFaceCount, faceCount_def, ← Set.ncard_union_eq hdisj hfin hfin',
    ← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [mem_coe, mem_filter, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨ht, h⟩
    have h1 := (hdown t ht).1 h
    obtain ⟨-, ht2⟩ := mem_powersetCard.1 ht
    by_cases htK : t ∈ K
    · exact Or.inr ⟨htK, ht2⟩
    · exact Or.inl ⟨isMinimalNonFace_iff.2 ⟨card_pos.1 (by omega), htK, h1⟩, ht2⟩
  · rintro (⟨h, ht2⟩ | ⟨h, ht2⟩)
    · have ht := mem_powersetCard.2 ⟨subset_vertexFinset_of_isMinimalNonFace hK h (by omega), ht2⟩
      exact ⟨ht, (hdown t ht).2 (isMinimalNonFace_iff.1 h).2.2⟩
    · have ht := mem_powersetCard.2 ⟨subset_vertexFinset hK h, ht2⟩
      exact ⟨ht, (hdown t ht).2 fun s hs hst => (K.isRelLowerSet_faces h).2 hst.subset hs⟩

theorem faceCount_eq_zero_of_le (hK : K.faces.Finite) {j : ℕ} (h : K.faceCount 0 ≤ j) :
    K.faceCount j = 0 :=
  faceCount_eq_zero_of_bound (d := K.faceCount 0)
    (fun _ hσ => card_vertexFinset hK ▸ card_le_card (subset_vertexFinset hK hσ)) h

theorem missingFaceCount_eq_zero_of_le (hK : K.faces.Finite) {j : ℕ} (hj : 1 ≤ j)
    (h : K.faceCount 0 ≤ j) : missingFaceCount K j = 0 := by
  have h0 : {σ : Finset ι | K.IsMinimalNonFace σ ∧ σ.card = j + 1} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun σ hσ => ?_
    have h1 := card_le_card
      (subset_vertexFinset_of_isMinimalNonFace hK hσ.1 (by have := hσ.2; omega))
    rw [card_vertexFinset, hσ.2] at h1
    omega
  rw [missingFaceCount, h0, Set.ncard_empty]

/-- Every vertex of a set is a vertex of `K`. -/
theorem subset_vertexFinset_iff (hK : K.faces.Finite) {s : Finset ι} :
    s ⊆ vertexFinset K hK ↔ ∀ v ∈ s, ({v} : Finset ι) ∈ K :=
  forall₂_congr fun _ _ => mem_vertexFinset hK

open Classical in
/-- The sets with `k + 1` vertices that contain `L` are the faces and the other ones. -/
theorem supersetCount_add_ncard (hK : K.faces.Finite) {L : Finset ι} (hL : L ⊆ vertexFinset K hK)
    (hc : #L = k) : supersetCount (facesOfCard K hK (k + 1)) L +
      {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k + 1 ∧ s ∉ K ∧ L ⊆ s}.ncard =
        K.faceCount 0 - k := by
  have h1 : {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k + 1 ∧ s ∉ K ∧ L ⊆ s} =
      {s ∈ {s ∈ (vertexFinset K hK).powersetCard (k + 1) | L ⊆ s} | s ∉ K} := by
    ext s
    simp only [coe_filter, mem_filter, mem_powersetCard, subset_vertexFinset_iff, Set.mem_ofPred_eq]
    tauto
  have h2 : supersetCount (facesOfCard K hK (k + 1)) L =
      #{s ∈ {s ∈ (vertexFinset K hK).powersetCard (k + 1) | L ⊆ s} | s ∈ K} := by
    rw [supersetCount, facesOfCard, filter_filter, filter_filter]
    exact congrArg card (filter_congr fun s _ => and_comm)
  have h3 := sum_subsetCount (V := vertexFinset K hK) (k := k) (A := {L})
    (singleton_subset_iff.2 (mem_powersetCard.2 ⟨hL, hc⟩))
  have h4 : ∀ t : Finset ι, subsetCount {L} t = if L ⊆ t then 1 else 0 := fun t => by
    rw [subsetCount, filter_singleton]
    split_ifs <;> simp
  simp only [h4, ← card_filter, card_singleton, mul_one] at h3
  rw [h1, h2, Set.ncard_coe_finset, card_filter_add_card_filter_not, h3, card_vertexFinset]

open Classical in
/-- The subsets with `k + 1` elements of a set `t` with `k + 2` vertices are the faces and the
other ones. -/
theorem subsetCount_add_ncard (hK : K.faces.Finite) {t : Finset ι} (ht : t ⊆ vertexFinset K hK)
    (hc : #t = k + 2) : subsetCount (facesOfCard K hK (k + 1)) t +
      {s : Finset ι | s ⊆ t ∧ #s = k + 1 ∧ s ∉ K}.ncard = k + 2 := by
  have h1 : {s : Finset ι | s ⊆ t ∧ #s = k + 1 ∧ s ∉ K} =
      {s ∈ t.powersetCard (k + 1) | s ∉ K} := by
    ext s
    simp only [mem_powersetCard, coe_filter, Set.mem_ofPred_eq, and_assoc]
  have h2 : subsetCount (facesOfCard K hK (k + 1)) t = #{s ∈ t.powersetCard (k + 1) | s ∈ K} := by
    rw [subsetCount, facesOfCard, filter_filter]
    congr 1
    ext s
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1⟩, fun h => ⟨⟨h.1.1.trans ht, h.1.2⟩, h.2, h.1.1⟩⟩
  rw [h1, h2, Set.ncard_coe_finset, card_filter_add_card_filter_not, card_powersetCard, hc]
  exact Nat.choose_succ_self_right (k + 1)

/-- The bound with a common denominator, and the case of equality in terms of the faces. -/
theorem missingFaceCount_aux (hK : K.faces.Finite) (hn : k + 1 ≤ K.faceCount 0) :
    (((k + 1 : ℚ) ^ 2 * K.faceCount k ^ 2 / (K.faceCount 0).choose k -
        (K.faceCount 0 * k - (k + 1) * (k - 1)) * K.faceCount k ≤
      (k + 2) * (missingFaceCount K (k + 1) + K.faceCount (k + 1))) ∧
    ((k + 1 : ℚ) ^ 2 * K.faceCount k ^ 2 / (K.faceCount 0).choose k -
        (K.faceCount 0 * k - (k + 1) * (k - 1)) * K.faceCount k =
      (k + 2) * (missingFaceCount K (k + 1) + K.faceCount (k + 1)) ↔
      (∀ L L' : Finset ι, (∀ v ∈ L, ({v} : Finset ι) ∈ K) → (∀ v ∈ L', ({v} : Finset ι) ∈ K) →
        #L = k → #L' = k →
        {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k + 1 ∧ s ∉ K ∧ L ⊆ s}.ncard =
        {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k + 1 ∧ s ∉ K ∧ L' ⊆ s}.ncard) ∧
      ∀ i, 2 ≤ i → i ≤ k + 1 → ∀ t : Finset ι, (∀ v ∈ t, ({v} : Finset ι) ∈ K) → #t = k + 2 →
        {s : Finset ι | s ⊆ t ∧ #s = k + 1 ∧ s ∉ K}.ncard ≠ i)) := by
  classical
  have h := family_bound (V := vertexFinset K hK) (A := facesOfCard K hK (k + 1)) (k := k)
    (filter_subset _ _) (by rwa [card_vertexFinset])
  rw [card_filter_powersetCard_subset, card_vertexFinset, card_facesOfCard] at h
  push_cast at h
  refine ⟨h.1, h.2.trans (and_congr ?_ ?_)⟩
  · simp only [mem_powersetCard, subset_vertexFinset_iff]
    constructor
    · intro h1 L L' hL hL' hc hc'
      have a := h1 L ⟨hL, hc⟩ L' ⟨hL', hc'⟩
      have b := supersetCount_add_ncard hK ((subset_vertexFinset_iff hK).2 hL) hc
      have b' := supersetCount_add_ncard hK ((subset_vertexFinset_iff hK).2 hL') hc'
      omega
    · intro h1 L hL L' hL'
      have a := h1 L L' hL.1 hL'.1 hL.2 hL'.2
      have b := supersetCount_add_ncard hK ((subset_vertexFinset_iff hK).2 hL.1) hL.2
      have b' := supersetCount_add_ncard hK ((subset_vertexFinset_iff hK).2 hL'.1) hL'.2
      omega
  · simp only [mem_powersetCard, subset_vertexFinset_iff]
    constructor
    · intro h1 i hi hik t ht hc
      have a := h1 t ⟨ht, hc⟩
      have b := subsetCount_add_ncard hK ((subset_vertexFinset_iff hK).2 ht) hc
      omega
    · intro h1 t ht
      have b := subsetCount_add_ncard hK ((subset_vertexFinset_iff hK).2 ht.1) ht.2
      by_contra hne
      exact h1 _ (by omega) (by omega) t ht.1 ht.2 rfl

/-- The right-hand side of the bound for `m_k` in terms of `n = f_0`, `f_{k-1}` and `f_k`. -/
noncomputable def goodmanBound (n k a b : ℕ) : ℚ :=
  (k : ℚ) ^ 2 / ((k + 1) * n.choose (k - 1)) * a ^ 2 -
    ((n : ℚ) * (k - 1) - k * (k - 2)) / (k + 1) * a - b

theorem goodmanBound_succ (n k a b : ℕ) : (k + 2 : ℚ) * (goodmanBound n (k + 1) a b + b) =
    (k + 1 : ℚ) ^ 2 * a ^ 2 / n.choose k - (n * k - (k + 1) * (k - 1)) * a := by
  have h : (k + 2 : ℚ) ≠ 0 := by positivity
  rw [goodmanBound, Nat.add_sub_cancel]
  push_cast
  rcases eq_or_ne (n.choose k : ℚ) 0 with h0 | h0
  · rw [h0]
    simp only [mul_zero, div_zero, zero_mul, zero_sub]
    field_simp
    ring
  · field_simp
    ring

/-- **A lower bound for the number of missing faces** (I. Novik, H. Zheng, arXiv:2505.20699, Theorem
5.3). Let `K` be a finite simplicial complex with `n` vertices, and let `k ≥ 1`. Then
`m_k ≥ k² / ((k + 1) binom n (k - 1)) f_{k-1}² - (n (k - 1) - k (k - 2)) / (k + 1) f_{k-1} - f_k`.
-/
theorem goodmanBound_le_missingFaceCount (hK : K.faces.Finite) (hk : 1 ≤ k) :
    (k : ℚ) ^ 2 / ((k + 1) * (K.faceCount 0).choose (k - 1)) * K.faceCount (k - 1) ^ 2 -
      ((K.faceCount 0 : ℚ) * (k - 1) - k * (k - 2)) / (k + 1) * K.faceCount (k - 1) -
        K.faceCount k ≤ missingFaceCount K k := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.lt_or_ge (K.faceCount 0) (k + 1) with hn | hn
  · rw [Nat.add_sub_cancel, faceCount_eq_zero_of_le hK (Nat.lt_succ_iff.1 hn)]
    have : (0 : ℚ) ≤ missingFaceCount K (k + 1) + K.faceCount (k + 1) := by positivity
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  · have h := (missingFaceCount_aux hK hn).1
    rw [← goodmanBound_succ _ _ _ (K.faceCount (k + 1))] at h
    have := le_of_mul_le_mul_left h (by positivity)
    simp only [goodmanBound, Nat.add_sub_cancel] at this ⊢
    linarith

/-- **The case of equality** in `goodmanBound_le_missingFaceCount`. Let `S` be the set of the sets
of `k` vertices that are not faces. There is equality if and only if every set `L` of `k - 1`
vertices is contained in the same number of sets of `S`, and no set of `k + 1` vertices contains
exactly `i` sets of `S` for some `2 ≤ i ≤ k`. -/
theorem goodmanBound_eq_missingFaceCount_iff (hK : K.faces.Finite) (hk : 1 ≤ k) :
    (k : ℚ) ^ 2 / ((k + 1) * (K.faceCount 0).choose (k - 1)) * K.faceCount (k - 1) ^ 2 -
      ((K.faceCount 0 : ℚ) * (k - 1) - k * (k - 2)) / (k + 1) * K.faceCount (k - 1) -
        K.faceCount k = missingFaceCount K k ↔
    (∀ L L' : Finset ι, (∀ v ∈ L, ({v} : Finset ι) ∈ K) → (∀ v ∈ L', ({v} : Finset ι) ∈ K) →
      #L = k - 1 → #L' = k - 1 →
      {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k ∧ s ∉ K ∧ L ⊆ s}.ncard =
      {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k ∧ s ∉ K ∧ L' ⊆ s}.ncard) ∧
    ∀ i, 2 ≤ i → i ≤ k → ∀ t : Finset ι, (∀ v ∈ t, ({v} : Finset ι) ∈ K) → #t = k + 1 →
      {s : Finset ι | s ⊆ t ∧ #s = k ∧ s ∉ K}.ncard ≠ i := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge (K.faceCount 0) (k + 1) with hn | hn
  · -- there are no sets with `k + 1` vertices
    have hno : ∀ t : Finset ι, (∀ v ∈ t, ({v} : Finset ι) ∈ K) → #t < k + 1 := fun t ht => by
      have := card_le_card ((subset_vertexFinset_iff hK).2 ht)
      rw [card_vertexFinset] at this
      omega
    rw [faceCount_eq_zero_of_le hK (Nat.lt_succ_iff.1 hn), faceCount_eq_zero_of_le hK hn.le,
      missingFaceCount_eq_zero_of_le hK (Nat.succ_le_succ (Nat.zero_le k)) hn.le]
    refine iff_of_true (by simp) ⟨fun L L' _ _ _ _ => ?_, fun i _ _ t ht hc => ?_⟩
    · have : ∀ M : Finset ι,
          {s : Finset ι | (∀ v ∈ s, ({v} : Finset ι) ∈ K) ∧ #s = k + 1 ∧ s ∉ K ∧ M ⊆ s} = ∅ :=
        fun M => Set.eq_empty_iff_forall_notMem.2 fun s hs => (hno s hs.1).ne hs.2.1
      rw [this, this]
    · have := hno t ht
      omega
  · refine Iff.trans ?_ (missingFaceCount_aux hK hn).2
    rw [← goodmanBound_succ _ _ _ (K.faceCount (k + 1)),
      mul_right_inj' (by positivity : (k + 2 : ℚ) ≠ 0), goodmanBound, Nat.add_sub_cancel]
    push_cast
    constructor <;> intro h <;> linarith

end Complex

end TopComb.NearlyNeighborly
