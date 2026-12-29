module

public import TopComb.MatroidHVectors.SmallRank

/-!
# The `h`-vectors of matroids of corank two

* `TopComb.MatroidHVectors.isPureOSequence_dual_of_eRank_eq_two`: if `M` is a finite matroid of rank
  `2`, the `h`-vector of the dual matroid is a pure O-sequence. This is Theorem 3.1 of J. DeLoera,
  Y. Kemper and S. Klee, *h-vectors of small matroid complexes* (arXiv:1106.2576).

## Main proof

Let `s_1, …, s_t` be the numbers of elements of the parallel classes of `M` and `n` their sum. The
order ideal consists of the monomials `x^i y^j` such that `i < s_1 + ⋯ + s_l` and
`j < s_{l+1} + ⋯ + s_t` for some `l`, which are the monomials of the paper. It is described by
`TopComb.MatroidHVectors.staircase`, and its generating function `G` satisfies
`(1 - X)² G = 1 + (t - 1) X^n - ∑ X^(n - s_l)`. The same formula holds for the `h`-polynomial of the
dual matroid: a set is independent in the dual if and only if its complement contains two elements
of different parallel classes.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex Matroid Polynomial

namespace TopComb.MatroidHVectors

/-! ### Staircases -/

/-- The height of the staircase with steps of widths `s_1, …, s_t` at the point `i`: the sum of
the `s_m` with `m > l`, if `s_1 + ⋯ + s_{l-1} ≤ i < s_1 + ⋯ + s_l`. -/
def staircaseHeight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: L, i => if i < s then L.sum else staircaseHeight L (i - s)

theorem staircaseHeight_le_sum (L : List ℕ) (i : ℕ) : staircaseHeight L i ≤ L.sum := by
  induction L generalizing i with
  | nil => simp [staircaseHeight]
  | cons s L ih =>
    rw [staircaseHeight, List.sum_cons]
    split_ifs
    · omega
    · exact (ih _).trans (Nat.le_add_left _ _)

theorem staircaseHeight_antitone (L : List ℕ) : Antitone (staircaseHeight L) := by
  induction L with
  | nil => exact fun _ _ _ => le_rfl
  | cons s L ih =>
    intro i j hij
    rw [staircaseHeight, staircaseHeight]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact staircaseHeight_le_sum L _
    · exact ih (by omega)

/-- The points `(i, j)` below the staircase. -/
def staircase (L : List ℕ) : Finset (ℕ × ℕ) :=
  (range L.sum ×ˢ range L.sum).filter fun p => p.2 < staircaseHeight L p.1

theorem lt_sum_of_lt_staircaseHeight {L : List ℕ} {i j : ℕ} (h : j < staircaseHeight L i) :
    i < L.sum := by
  induction L generalizing i with
  | nil => simp [staircaseHeight] at h
  | cons s L ih =>
    rw [staircaseHeight] at h
    rw [List.sum_cons]
    split_ifs at h with h1
    · omega
    · have := ih h
      omega

theorem mem_staircase {L : List ℕ} {p : ℕ × ℕ} :
    p ∈ staircase L ↔ p.2 < staircaseHeight L p.1 := by
  rw [staircase, mem_filter, and_iff_right_iff_imp, mem_product, mem_range, mem_range]
  exact fun h => ⟨lt_sum_of_lt_staircaseHeight h, h.trans_le (staircaseHeight_le_sum L _)⟩

theorem staircase_cons (s : ℕ) (L : List ℕ) :
    staircase (s :: L) = (range s ×ˢ range L.sum).disjUnion
      ((staircase L).map ((addLeftEmbedding s).prodMap (Function.Embedding.refl ℕ)))
      (disjoint_left.mpr fun p hp hp' => by
        obtain ⟨q, -, rfl⟩ := mem_map.mp hp'
        have := mem_range.mp (mem_product.mp hp).1
        simp at this) := by
  ext ⟨i, j⟩
  rw [mem_staircase, staircaseHeight, mem_disjUnion, mem_product, mem_range, mem_range, mem_map]
  constructor
  · intro h
    split_ifs at h with h1
    · exact .inl ⟨h1, h⟩
    · refine .inr ⟨(i - s, j), mem_staircase.mpr h, ?_⟩
      simp only [Function.Embedding.prodMap, addLeftEmbedding_apply, Function.Embedding.coeFn_mk,
        Prod.map, Function.Embedding.refl_apply]
      rw [Nat.add_sub_cancel' (by omega)]
  · rintro (⟨h1, h2⟩ | ⟨⟨i', j'⟩, h1, h2⟩)
    · rw [ite_eq_left h1]
      exact h2
    · simp only [Function.Embedding.prodMap, addLeftEmbedding_apply, Function.Embedding.coeFn_mk,
        Prod.map, Function.Embedding.refl_apply, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact mem_staircase.mp h1

/-- The generating function of the staircase. -/
theorem one_sub_X_sq_mul_sum_staircase (L : List ℕ) :
    (1 - X) ^ 2 * ∑ p ∈ staircase L, (X : ℤ[X]) ^ (p.1 + p.2) =
      1 + ((L.length : ℤ[X]) - 1) * X ^ L.sum - (L.map fun s => X ^ (L.sum - s)).sum := by
  induction L with
  | nil => simp [staircase]
  | cons s L ih =>
    have h1 : ∑ p ∈ range s ×ˢ range L.sum, (X : ℤ[X]) ^ (p.1 + p.2) =
        (∑ i ∈ range s, X ^ i) * ∑ i ∈ range L.sum, X ^ i := by
      rw [sum_mul_sum, sum_product]
      simp only [pow_add]
    have h2 : (L.map fun t => (X : ℤ[X]) ^ (s + L.sum - t)).sum =
        X ^ s * (L.map fun t => X ^ (L.sum - t)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      have := List.single_le_sum (fun x _ => Nat.zero_le x) t ht
      rw [← pow_add, Nat.add_sub_assoc this]
    have h3 := mul_neg_geom_sum (X : ℤ[X]) s
    have h4 := mul_neg_geom_sum (X : ℤ[X]) L.sum
    rw [staircase_cons, sum_disjUnion, h1, sum_map, List.map_cons, List.sum_cons, List.sum_cons, h2]
    simp only [Function.Embedding.prodMap, addLeftEmbedding_apply, Function.Embedding.coeFn_mk,
      Prod.map, Function.Embedding.refl_apply, add_assoc, pow_add _ s, ← mul_sum]
    rw [Nat.add_sub_cancel_left, List.length_cons]
    push_cast
    linear_combination (X ^ s) * ih + (1 - X) * (∑ i ∈ range L.sum, X ^ i) * h3 + (1 - X ^ s) * h4

/-- The points below a staircase with at least two steps form a pure order ideal. -/
theorem isPureOSequence_staircase {L : List ℕ} (hL : ∀ s ∈ L, 0 < s) (h2 : 2 ≤ L.length) {h : ℕ → ℤ}
    (hh : ∀ k, h k = (∑ p ∈ staircase L, (X : ℤ[X]) ^ (p.1 + p.2)).coeff k) :
    IsPureOSequence h := by
  have hpure : ∀ L : List ℕ, ∀ p ∈ staircase L, ∃ q ∈ staircase L, p ≤ q ∧
      q.1 + q.2 + 2 = L.sum := by
    intro L
    induction L with
    | nil => simp [staircase]
    | cons s L ih =>
      rintro ⟨i, j⟩ hp
      rw [mem_staircase, staircaseHeight] at hp
      dsimp only at hp
      split_ifs at hp with h1
      · refine ⟨(s - 1, L.sum - 1), ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
        · rw [mem_staircase, staircaseHeight, ite_eq_left (by omega)]
          omega
        · rw [List.sum_cons]
          omega
      · obtain ⟨⟨i', j'⟩, h3, ⟨h4, h5⟩, h6⟩ := ih (i - s, j) (mem_staircase.mpr hp)
        dsimp only at h4 h5 h6
        rw [mem_staircase] at h3
        refine ⟨(i' + s, j'), ?_, ⟨by dsimp only; omega, h5⟩, ?_⟩
        · rw [mem_staircase, staircaseHeight, ite_eq_right (by omega), Nat.add_sub_cancel]
          exact h3
        · rw [List.sum_cons]
          dsimp only
          omega
  refine isPureOSequence_of_embedding (ι := Fin 2) (P := ℕ × ℕ) (O := staircase L)
    (Φ := fun p => Finsupp.equivFunOnFinite.symm ![p.1, p.2]) (deg := fun p => p.1 + p.2)
    (e := L.sum - 2) (fun p q => ?_) (fun m p _ => ⟨(m 0, m 1), ?_⟩) (fun p => ?_) ⟨(0, 0), ?_⟩
    (fun p q hqp hp => ?_) (fun p hp => ?_) fun k => ?_
  · constructor
    · exact fun h => ⟨by simpa using h 0, by simpa using h 1⟩
    · intro h i
      fin_cases i
      · simpa using h.1
      · simpa using h.2
  · ext i
    fin_cases i <;> simp
  · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    simp
  · rw [mem_staircase]
    match L, hL, h2 with
    | s :: t :: L, hL, _ =>
      have h3 := hL s (by simp)
      have h4 := hL t (by simp)
      rw [staircaseHeight, ite_eq_left h3, List.sum_cons]
      omega
  · rw [mem_coe, mem_staircase] at hp ⊢
    exact hqp.2.trans_lt (hp.trans_le (staircaseHeight_antitone L hqp.1))
  · obtain ⟨q, hq, hpq, h3⟩ := hpure L p hp
    exact ⟨q, hq, hpq, by omega⟩
  · rw [hh, finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [sum_boole]
    congr 2
    ext p
    simp only [mem_filter, eq_comm]

/-! ### The dual of a matroid of rank two -/

variable {α : Type*} {M : Matroid α} {d : ℕ}

/-- The sum of `X^#A (1 - X)^(#E - #A)` over the sets `A` with `P ⊆ A ⊆ E` is `X^#P`. -/
theorem sum_powerset_filter_subset [DecidableEq α] {P E : Finset α} (h : P ⊆ E) :
    ∑ A ∈ E.powerset with P ⊆ A, (X : ℤ[X]) ^ #A * (1 - X) ^ (#E - #A) = X ^ #P := by
  have h1 := sum_pow_mul_eq_add_pow (X : ℤ[X]) (1 - X) (E \ P)
  rw [add_sub_cancel, one_pow] at h1
  have h2 : (X : ℤ[X]) ^ #P =
      ∑ A ∈ (E \ P).powerset, X ^ #P * (X ^ #A * (1 - X) ^ (#(E \ P) - #A)) := by
    rw [← mul_sum, h1, mul_one]
  rw [h2]
  refine sum_bij' (fun A _ => A \ P) (fun A _ => P ∪ A) (fun A hA => ?_) (fun A hA => ?_)
    (fun A hA => ?_) (fun A hA => ?_) fun A hA => ?_
  · rw [mem_filter, mem_powerset] at hA
    exact mem_powerset.mpr (sdiff_subset_sdiff hA.1 le_rfl)
  · rw [mem_powerset] at hA
    rw [mem_filter, mem_powerset]
    exact ⟨union_subset h (hA.trans sdiff_subset), subset_union_left⟩
  · exact union_sdiff_of_subset (mem_filter.mp hA).2
  · rw [mem_powerset] at hA
    exact union_sdiff_cancel_left (disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hA hx')).2 hx)
  · rw [mem_filter, mem_powerset] at hA
    have h2 := card_sdiff_add_card_eq_card hA.2
    have h3 := card_sdiff_add_card_eq_card h
    have h4 := card_le_card hA.1
    rw [← mul_assoc, ← pow_add, show #P + #(A \ P) = #A by omega,
      show #(E \ P) - #(A \ P) = #E - #A by omega]

/-- For a matroid `M` of rank `2` a set is independent in the dual if and only if it does not
contain all elements outside one parallel class. Here `V` is the set of the elements that are not
loops, and `W` contains an element of every parallel class. -/
theorem indep_dual_iff [DecidableEq α] (hM : M.eRank = 2) {V W A : Finset α} {part : α → Finset α}
    (hV : ∀ x, x ∈ V ↔ M.IsNonloop x) (hVW : ∀ x ∈ V, ∃ w ∈ W, M.closure {w} = M.closure {x})
    (hW : W.Nonempty)
    (hpart : ∀ w x, x ∈ part w ↔ x ∈ V ∧ M.closure {w} = M.closure {x})
    (hA : (A : Set α) ⊆ M.E) : M✶.Indep A ↔ ∀ w ∈ W, ¬ V \ part w ⊆ A := by
  rw [dual_indep_iff_exists hA]
  constructor
  · rintro ⟨B, hB, hAB⟩ w - h
    have h1 := hB.encard_eq_eRank
    rw [hM, Set.encard_eq_two] at h1
    obtain ⟨x, y, hxy, rfl⟩ := h1
    have key : ∀ z ∈ ({x, y} : Set α), M.closure {w} = M.closure {z} := by
      intro z hz
      have hzV := (hV z).mpr (hB.indep.isNonloop_of_mem hz)
      by_contra h2
      exact Set.disjoint_right.mp hAB hz
        (h (mem_sdiff.mpr ⟨hzV, fun h3 => h2 ((hpart w z).mp h3).2⟩))
    exact (indep_pair_iff (hB.indep.isNonloop_of_mem (by simp))
      (hB.indep.isNonloop_of_mem (by simp)) hxy).mp hB.indep
        ((key x (by simp)).symm.trans (key y (by simp)))
  · intro h
    obtain ⟨w₀, hw₀⟩ := hW
    obtain ⟨x, hx, hxA⟩ := not_subset.mp (h w₀ hw₀)
    have hxV := (mem_sdiff.mp hx).1
    obtain ⟨w, hw, hwx⟩ := hVW x hxV
    obtain ⟨y, hy, hyA⟩ := not_subset.mp (h w hw)
    obtain ⟨hyV, hyw⟩ := mem_sdiff.mp hy
    have hne : M.closure {x} ≠ M.closure {y} := fun h1 =>
      hyw ((hpart w y).mpr ⟨hyV, hwx.trans h1⟩)
    have hxy : x ≠ y := fun h1 => hne (by rw [h1])
    have hI := (indep_pair_iff ((hV x).mp hxV) ((hV y).mp hyV) hxy).mpr hne
    refine ⟨{x, y}, hI.isBase_of_eRk_ge (Set.toFinite _) ?_, ?_⟩
    · rw [hI.eRk_eq_encard, hM, Set.encard_pair hxy]
    · rw [Set.disjoint_right]
      rintro z (rfl | rfl)
      · exact hxA
      · exact hyA

/-- **J. DeLoera, Y. Kemper, S. Klee, *h-vectors of small matroid complexes* (arXiv:1106.2576),
Theorem 3.1.** If `M` is a finite matroid of rank `2`, the `h`-vector of the dual matroid is a pure
O-sequence. -/
theorem isPureOSequence_dual_of_eRank_eq_two (M : Matroid α) [M.Finite] (hM : M.eRank = 2)
    (hd : M✶.eRank = d) : IsPureOSequence fun k => (matroidComplex M✶).hNumber d k := by
  classical
  obtain ⟨V, W, hV, hWV, hW, hVW⟩ := exists_representatives M
  have hE := M.ground_finite
  obtain ⟨E, hE⟩ : ∃ E : Finset α, (E : Set α) = M.E := ⟨hE.toFinset, hE.coe_toFinset⟩
  let part : α → Finset α := fun w => {x ∈ V | M.closure {w} = M.closure {x}}
  have hpart : ∀ w x, x ∈ part w ↔ x ∈ V ∧ M.closure {w} = M.closure {x} := fun w x => mem_filter
  have hVE : V ⊆ E := fun x hx => by
    rw [← mem_coe, hE]
    exact ((hV x).mp hx).mem_ground
  have hEd : #E = d + 2 := by
    have h := M.eRank_add_eRank_dual
    rw [hM, hd, ← hE, Set.encard_coe_eq_coe_finsetCard] at h
    have h' : 2 + d = #E := by exact_mod_cast h
    omega
  have hW2 : 2 ≤ #W := by
    obtain ⟨-, -, -, h, -⟩ := rank_le_card (d := 2) hM hV hVW
    exact h
  have hWne : W.Nonempty := card_pos.mp (by omega)
  let L : List ℕ := W.toList.map fun w => #(part w)
  have hLs : L.sum = #V := by
    have h1 : L.sum = ∑ w ∈ W, #(part w) := sum_map_toList W fun w => #(part w)
    rw [h1, ← card_biUnion]
    · congr 1
      ext x
      rw [mem_biUnion]
      constructor
      · rintro ⟨w, -, h⟩
        exact ((hpart w x).mp h).1
      · intro hx
        obtain ⟨w, hw, h⟩ := hVW x hx
        exact ⟨w, hw, (hpart w x).mpr ⟨hx, h⟩⟩
    · intro w hw w' hw' hne
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      exact hne (hW hw hw' (((hpart w x).mp hx).2.trans ((hpart w' x).mp hx').2.symm))
  have hLl : L.length = #W := by simp [L]
  have hLm : (L.map fun s => (X : ℤ[X]) ^ (L.sum - s)).sum = ∑ w ∈ W, X ^ #(V \ part w) := by
    rw [List.map_map, sum_map_toList]
    refine sum_congr rfl fun w _ => ?_
    rw [Function.comp_apply, hLs, card_sdiff_of_subset fun x hx => ((hpart w x).mp hx).1]
  -- the generating function of the dependent sets of the dual
  let g : Finset α → ℤ[X] := fun A => X ^ #A * (1 - X) ^ (#E - #A)
  have hterm : ∀ A ∈ E.powerset, (if M✶.Indep A then g A else 0) =
      g A - ∑ w ∈ W, (if V \ part w ⊆ A then g A else 0) +
        ((#W : ℤ[X]) - 1) * (if V ⊆ A then g A else 0) := by
    intro A hA
    have hA' : (A : Set α) ⊆ M.E := hE ▸ coe_subset.mpr (mem_powerset.mp hA)
    have hiff := indep_dual_iff hM hV hVW hWne hpart hA'
    by_cases hVA : V ⊆ A
    · have h1 : ∀ w ∈ W, (if V \ part w ⊆ A then g A else 0) = g A := fun w _ =>
        ite_eq_left (sdiff_subset.trans hVA)
      have h2 : ¬ M✶.Indep A := fun h => by
        obtain ⟨w, hw⟩ := hWne
        exact hiff.mp h w hw (sdiff_subset.trans hVA)
      rw [ite_eq_right h2, sum_congr rfl h1, ite_eq_left hVA, sum_const, nsmul_eq_mul]
      ring
    · rw [ite_eq_right hVA, mul_zero, add_zero]
      by_cases h : M✶.Indep A
      · rw [ite_eq_left h, sum_eq_zero fun w hw => ite_eq_right (hiff.mp h w hw), sub_zero]
      · rw [ite_eq_right h]
        rw [hiff] at h
        push Not at h
        obtain ⟨w, hw, hwA⟩ := h
        rw [sum_eq_single_of_mem w hw, ite_eq_left hwA, sub_self]
        intro w' hw' hne
        refine ite_eq_right fun h' => hVA fun x hx => ?_
        by_contra hxA
        have h1 : x ∈ part w := by
          by_contra h1
          exact hxA (hwA (mem_sdiff.mpr ⟨hx, h1⟩))
        have h2 : x ∈ part w' := by
          by_contra h2
          exact hxA (h' (mem_sdiff.mpr ⟨hx, h2⟩))
        exact hne (hW hw' hw (((hpart w' x).mp h2).2.trans ((hpart w x).mp h1).2.symm))
  have hpoly : (1 - X) ^ 2 * (matroidComplex M✶).hPolynomial d =
      (1 - X) ^ 2 * ∑ p ∈ staircase L, (X : ℤ[X]) ^ (p.1 + p.2) := by
    rw [one_sub_X_sq_mul_sum_staircase, hLm, hLs, hLl,
      hPolynomial_eq_sum_indepFinset fun I => card_le_of_indep hd, mul_sum]
    have h1 : ∑ A ∈ indepFinset M✶, (1 - X) ^ 2 * ((X : ℤ[X]) ^ #A * (1 - X) ^ (d - #A)) =
        ∑ A ∈ E.powerset, if M✶.Indep A then g A else 0 := by
      rw [← sum_filter]
      refine sum_congr (Finset.ext fun A => ?_) fun A hA => ?_
      · rw [mem_indepFinset, mem_filter, mem_powerset]
        refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        rw [← coe_subset, hE]
        exact h.subset_ground
      · have := card_le_of_indep hd (mem_indepFinset.mp (by
          rw [mem_indepFinset]; exact (mem_filter.mp hA).2))
        simp only [g]
        rw [hEd, show d + 2 - #A = 2 + (d - #A) by omega, pow_add]
        ring
    rw [h1, sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_comm]
    simp only [← sum_filter]
    have h2 := sum_pow_mul_eq_add_pow (X : ℤ[X]) (1 - X) E
    rw [add_sub_cancel, one_pow] at h2
    rw [h2, sum_powerset_filter_subset hVE, sum_congr rfl fun w _ =>
      sum_powerset_filter_subset (sdiff_subset.trans hVE)]
    ring
  have hX : (1 - X : ℤ[X]) ^ 2 ≠ 0 := pow_ne_zero _ fun h => by
    have := congrArg (fun p => p.coeff 0) h
    simp at this
  refine isPureOSequence_staircase (L := L) (fun s hs => ?_) (hLl ▸ hW2) fun k => ?_
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    exact card_pos.mpr ⟨w, (hpart w w).mpr ⟨hWV (mem_toList.mp hw), rfl⟩⟩
  · rw [← mul_left_cancel₀ hX hpoly, coeff_hPolynomial]

end TopComb.MatroidHVectors
