module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import TopComb.TverbergCounts.Counts

/-!
# Averages over matchings

For an oriented matching `M` with `m` pairs on the `n + 1` vertices of `Δ_n` and a set `B` of
vertices, let `X_M(B)` be the number of the pairs of `M` with both vertices in `B`. This file
computes the average of `t ^ X_M(B)` over all matchings with `m` pairs, as in the proof of Theorem
1.9 of arXiv:2610.32086: for a set `B` with `b` elements it is

`binom(n + 1, b)⁻¹ [u ^ b] (1 + u) ^ (n + 1 - 2 m) (1 + 2 u + t u ^ 2) ^ m`.

The set of matchings is invariant under the permutations of the vertices, so the average over the
matchings for a fixed set `B` equals the average over the sets with `b` elements for a fixed
matching. The generating function of the latter is a product over the pairs and the vertices that
are not covered.

* `TopComb.TverbergCounts.sum_powerset_pow_pairsWithin`: the generating function for one matching;
* `TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin`: the average over the matchings;
* `TopComb.TverbergCounts.choose_mul_sum_pow_pairsWithin_le`: the upper bound for the average for
  sets with at least `b` elements, `0 ≤ t ≤ 1`;
* `TopComb.TverbergCounts.card_add_card_le_pairsWithin`: the lower bound for `X_M(B)` behind Lemma
  4.5;
* `TopComb.TverbergCounts.coeff_pairPolynomial_le`: the comparison of the average with one power of
  `t`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Pointwise

namespace TopComb.TverbergCounts

variable {n m b : ℕ} {M : Finset (Fin (n + 1) × Fin (n + 1))} {B : Finset (Fin (n + 1))}

/-- The number of the pairs of `M` whose vertices both lie in `B`. -/
def pairsWithin (M : Finset (Fin (n + 1) × Fin (n + 1))) (B : Finset (Fin (n + 1))) : ℕ :=
  #{e ∈ M | e.1 ∈ B ∧ e.2 ∈ B}

/-- `X_M(J)` is the number of pairs in the set of vertices with labels in blocks. -/
theorem blockPairs_eq_pairsWithin {p α k s : ℕ} (J : Fin (n + 1) → Label p α k s) :
    blockPairs M J = pairsWithin M {v | (J v).isLeft} := by
  simp [blockPairs, pairsWithin]

theorem pairsWithin_mono {A : Finset (Fin (n + 1))} (h : A ⊆ B) :
    pairsWithin M A ≤ pairsWithin M B :=
  card_le_card (monotone_filter_right _ fun _ _ he => ⟨h he.1, h he.2⟩)

theorem IsOrientedMatching.subset {M' : Finset (Fin (n + 1) × Fin (n + 1))}
    (hM : IsOrientedMatching M) (h : M' ⊆ M) : IsOrientedMatching M' :=
  ⟨fun e he => hM.ne e (h he), fun e he e' he' => hM.eq_of_mem e (h he) e' (h he')⟩

/-- The number of the pairs of a matching with a vertex outside `B` is at most the number of the
vertices outside `B`. -/
theorem card_add_card_le_pairsWithin (hM : IsOrientedMatching M) (B : Finset (Fin (n + 1))) :
    #M + #B ≤ pairsWithin M B + (n + 1) := by
  have h : #{e ∈ M | ¬(e.1 ∈ B ∧ e.2 ∈ B)} ≤ #Bᶜ := by
    refine card_le_card_of_injOn (fun e => if e.1 ∈ B then e.2 else e.1) (fun e he => ?_) ?_
    · have := (mem_filter.1 (mem_coe.1 he)).2
      simp only [coe_compl, Set.mem_compl_iff, mem_coe]
      split_ifs with h1
      · exact fun h2 => this ⟨h1, h2⟩
      · exact h1
    · intro e he e' he' h
      refine hM.eq_of_mem e (mem_filter.1 (mem_coe.1 he)).1 e' (mem_filter.1 (mem_coe.1 he')).1
        (if e.1 ∈ B then e.2 else e.1) ?_ ?_
      · split_ifs <;> simp
      · simp only at h
        rw [h]
        split_ifs <;> simp
  have h1 := card_filter_add_card_filter_not (s := M) fun e => e.1 ∈ B ∧ e.2 ∈ B
  have h2 := card_add_card_compl B
  rw [Fintype.card_fin] at h2
  rw [pairsWithin]
  omega

/-! ### The generating function -/

section Semiring

variable {R : Type*} [CommSemiring R]

private theorem sum_powerset_pow_pairsWithin_aux (t u : R) (hM : IsOrientedMatching M) :
    ∀ W : Finset (Fin (n + 1)), (∀ e ∈ M, e.1 ∈ W ∧ e.2 ∈ W) →
      2 * #M ≤ #W ∧ ∑ B ∈ W.powerset, t ^ pairsWithin M B * u ^ #B =
        (1 + u) ^ (#W - 2 * #M) * (1 + 2 * u + t * u ^ 2) ^ #M := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    intro W _
    refine ⟨by simp, ?_⟩
    have := (Finset.prod_one_add (f := fun _ => u) W).symm
    simpa [pairsWithin] using this
  | @insert e M he ih =>
    intro W hW
    have hM' := hM.subset (subset_insert e M)
    have hne := hM.ne e (mem_insert_self _ _)
    have h1 := (hW e (mem_insert_self _ _)).1
    have h2 := (hW e (mem_insert_self _ _)).2
    set W' := (W.erase e.1).erase e.2 with hW'
    have hav (e') (he' : e' ∈ M) (v) (hv : v = e.1 ∨ v = e.2) : v ≠ e'.1 ∧ v ≠ e'.2 := by
      by_contra hcon
      have : v = e'.1 ∨ v = e'.2 := by tauto
      exact he (hM.eq_of_mem e (mem_insert_self _ _) e' (mem_insert_of_mem he') v hv this ▸ he')
    obtain ⟨hc, ih⟩ := ih hM' W' fun e' he' => by
      have a := hav e' he' e.1 (.inl rfl)
      have b := hav e' he' e.2 (.inr rfl)
      have c := hW e' (mem_insert_of_mem he')
      simp [hW', c.1, c.2, a.1.symm, a.2.symm, b.1.symm, b.2.symm]
    have h2' : e.2 ∈ W.erase e.1 := mem_erase.2 ⟨hne.symm, h2⟩
    have hWc : #W = #W' + 2 := by
      have := card_erase_add_one h1
      have := card_erase_add_one h2'
      rw [← hW'] at this
      omega
    have hWe : W = insert e.1 (insert e.2 W') := by rw [hW', insert_erase h2', insert_erase h1]
    have n2 : e.2 ∉ W' := by simp [hW']
    have n1 : e.1 ∉ insert e.2 W' := by simp [hW', hne]
    rw [card_insert_of_notMem he]
    refine ⟨by omega, ?_⟩
    have key (B : Finset (Fin (n + 1))) (hB : B ⊆ W') (S : Finset (Fin (n + 1)))
        (hS : S ⊆ {e.1, e.2}) :
        pairsWithin (insert e M) (S ∪ B) =
          pairsWithin M B + if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0 := by
      have hB1 : e.1 ∉ B := fun h => n1 (mem_insert_of_mem (hB h))
      have hB2 : e.2 ∉ B := fun h => n2 (hB h)
      have hM1 : {e' ∈ M | e'.1 ∈ S ∪ B ∧ e'.2 ∈ S ∪ B} = {e' ∈ M | e'.1 ∈ B ∧ e'.2 ∈ B} := by
        refine filter_congr fun e' he' => ?_
        have a := hav e' he' e.1 (.inl rfl)
        have b := hav e' he' e.2 (.inr rfl)
        have s1 : e'.1 ∉ S := fun h => by
          rcases mem_insert.1 (hS h) with h | h
          · exact a.1 h.symm
          · exact b.1 (mem_singleton.1 h).symm
        have s2 : e'.2 ∉ S := fun h => by
          rcases mem_insert.1 (hS h) with h | h
          · exact a.2 h.symm
          · exact b.2 (mem_singleton.1 h).symm
        simp [s1, s2]
      rw [pairsWithin, filter_insert, hM1]
      simp only [mem_union, hB1, hB2, or_false]
      split_ifs
      · rw [card_insert_of_notMem fun h => he (mem_filter.1 h).1, pairsWithin]
      · rw [pairsWithin, add_zero]
    rw [show #W - 2 * (#M + 1) = #W' - 2 * #M by omega, hWe, sum_powerset_insert n1,
      sum_powerset_insert n2, sum_powerset_insert n2, pow_succ (1 + 2 * u + t * u ^ 2),
      ← mul_assoc, ← ih, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun B hB => ?_
    have hB' := mem_powerset.1 hB
    have hB1 : e.1 ∉ B := fun h => n1 (mem_insert_of_mem (hB' h))
    have hB2 : e.2 ∉ B := fun h => n2 (hB' h)
    have k0 := key B hB' ∅ (by simp)
    have k1 := key B hB' {e.1} (by simp)
    have k2 := key B hB' {e.2} (by simp)
    have k3 := key B hB' {e.1, e.2} subset_rfl
    simp only [empty_union, notMem_empty, false_and, ite_false, add_zero] at k0
    simp only [singleton_union, mem_singleton, hne.symm, and_false, ite_false, add_zero] at k1
    simp only [singleton_union, mem_singleton, hne, false_and, ite_false, add_zero] at k2
    simp only [mem_insert, mem_singleton, true_or, or_true, and_self, ite_true, insert_union,
      singleton_union] at k3
    rw [k0, k1, k2, k3, card_insert_of_notMem hB1, card_insert_of_notMem hB2,
      card_insert_of_notMem (by simp [hne, hB1]), card_insert_of_notMem hB2]
    ring

/-- The number of the vertices covered by a matching is at most `n + 1`. -/
theorem IsOrientedMatching.two_mul_card_le (hM : IsOrientedMatching M) : 2 * #M ≤ n + 1 := by
  simpa using (sum_powerset_pow_pairsWithin_aux (1 : ℕ) 1 hM univ (by simp)).1

/-- The generating function of the sets of vertices according to their number of elements and the
number of the pairs that they contain. -/
theorem sum_powerset_pow_pairsWithin (t u : R) (hM : IsOrientedMatching M) :
    ∑ B : Finset (Fin (n + 1)), t ^ pairsWithin M B * u ^ #B =
      (1 + u) ^ (n + 1 - 2 * #M) * (1 + 2 * u + t * u ^ 2) ^ #M := by
  simpa using (sum_powerset_pow_pairsWithin_aux t u hM univ (by simp)).2

end Semiring

/-- The polynomial `(1 + u) ^ (n - 2 m) (1 + 2 u + t u ^ 2) ^ m` in the variable `u`. -/
def pairPolynomial (n m : ℕ) (t : ℝ) : ℝ[X] :=
  (1 + Polynomial.X) ^ (n - 2 * m) * (1 + 2 * Polynomial.X + C t * Polynomial.X ^ 2) ^ m

/-- The coefficient of `u ^ b` is the sum of `t ^ X_M(B)` over the sets `B` with `b` elements. -/
theorem coeff_pairPolynomial (t : ℝ) (hM : IsOrientedMatching M) (b : ℕ) :
    (pairPolynomial (n + 1) #M t).coeff b =
      ∑ B ∈ powersetCard b (univ : Finset (Fin (n + 1))), t ^ pairsWithin M B := by
  rw [pairPolynomial, ← sum_powerset_pow_pairsWithin (C t) Polynomial.X hM, finsetSum_coeff,
    powersetCard_eq_filter, sum_filter, powerset_univ]
  refine sum_congr rfl fun B _ => ?_
  rw [← C_pow, coeff_C_mul_X_pow]
  simp only [eq_comm]

/-! ### Permutations of the vertices -/

/-- The image of a set of pairs under a permutation of the vertices. -/
def mapPairs (σ : Equiv.Perm (Fin (n + 1))) (M : Finset (Fin (n + 1) × Fin (n + 1))) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  M.map (σ.prodCongr σ).toEmbedding

theorem mem_mapPairs {σ : Equiv.Perm (Fin (n + 1))} {e : Fin (n + 1) × Fin (n + 1)} :
    e ∈ mapPairs σ M ↔ (σ.symm e.1, σ.symm e.2) ∈ M := by
  rw [mapPairs, mem_map_equiv]
  rfl

@[simp] theorem card_mapPairs (σ : Equiv.Perm (Fin (n + 1))) : #(mapPairs σ M) = #M :=
  card_map _

theorem IsOrientedMatching.mapPairs (hM : IsOrientedMatching M) (σ : Equiv.Perm (Fin (n + 1))) :
    IsOrientedMatching (mapPairs σ M) := by
  refine ⟨fun e he h => hM.ne _ (mem_mapPairs.1 he) (by simp [h]), fun e he e' he' v h h' => ?_⟩
  have := hM.eq_of_mem _ (mem_mapPairs.1 he) _ (mem_mapPairs.1 he') (σ.symm v)
    (by simpa using h) (by simpa using h')
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2

theorem pairsWithin_mapPairs (σ : Equiv.Perm (Fin (n + 1))) (B : Finset (Fin (n + 1))) :
    pairsWithin (mapPairs σ M) (B.map σ.toEmbedding) = pairsWithin M B := by
  rw [pairsWithin, mapPairs, filter_map, card_map, pairsWithin]
  congr 1
  ext e
  simp [Prod.map]

/-- The set of the oriented matchings with `m` pairs on the vertices of `Δ_n`. -/
def orientedMatchings (n m : ℕ) : Finset (Finset (Fin (n + 1) × Fin (n + 1))) :=
  open Classical in {M | IsOrientedMatching M ∧ #M = m}

@[simp] theorem mem_orientedMatchings :
    M ∈ orientedMatchings n m ↔ IsOrientedMatching M ∧ #M = m := by
  simp [orientedMatchings]

/-- There are matchings with `m` pairs if `2 m ≤ n + 1`. -/
theorem orientedMatchings_nonempty (h : 2 * m ≤ n + 1) : (orientedMatchings n m).Nonempty := by
  let g (i : Fin m) : Fin (n + 1) × Fin (n + 1) := (⟨2 * i, by omega⟩, ⟨2 * i + 1, by omega⟩)
  have hg : Function.Injective g := fun i j hij => by
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at hij
    omega
  refine ⟨univ.map ⟨g, hg⟩, mem_orientedMatchings.2 ⟨⟨?_, ?_⟩, by simp⟩⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    simp [g]
  · intro x hx y hy v h h'
    obtain ⟨i, -, rfl⟩ := mem_map.1 hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hy
    simp only [g, Function.Embedding.coeFn_mk, Fin.ext_iff] at h h'
    rw [show i = j by omega]

/-- The sum over the matchings depends only on the number of elements of the set. -/
theorem sum_pow_pairsWithin_eq_of_card_eq (t : ℝ) {A : Finset (Fin (n + 1))} (h : #A = #B) :
    ∑ M ∈ orientedMatchings n m, t ^ pairsWithin M A =
      ∑ M ∈ orientedMatchings n m, t ^ pairsWithin M B := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (n + 1)), A.map σ.toEmbedding = B := by
    obtain ⟨σ, hσ⟩ := (Set.powersetCard.isPretransitive (α := Fin (n + 1)) (n := #B)).exists_smul_eq
      ⟨A, h⟩ ⟨B, rfl⟩
    refine ⟨σ, ?_⟩
    rw [← show σ • A = B from congrArg Subtype.val hσ]
    ext v
    rw [mem_map_equiv, Finset.mem_smul_finset]
    exact ⟨fun h => ⟨_, h, σ.apply_symm_apply v⟩, fun ⟨w, hw, h⟩ => by simpa [← h] using hw⟩
  refine sum_nbij' (mapPairs σ) (mapPairs σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    obtain ⟨h1, h2⟩ := mem_orientedMatchings.1 hM
    exact mem_orientedMatchings.2 ⟨h1.mapPairs σ, by rw [card_mapPairs, h2]⟩
  · intro M hM
    obtain ⟨h1, h2⟩ := mem_orientedMatchings.1 hM
    exact mem_orientedMatchings.2 ⟨h1.mapPairs _, by rw [card_mapPairs, h2]⟩
  · intro M _
    ext e
    simp [mem_mapPairs]
  · intro M _
    ext e
    simp [mem_mapPairs]
  · intro M _
    rw [← hσ, pairsWithin_mapPairs]

/-- **The average over the matchings** (proof of Theorem 1.9 of arXiv:2610.32086): for a set `B`
with `b` elements the average of `t ^ X_M(B)` over the oriented matchings `M` with `m` pairs is
`binom(n + 1, b)⁻¹` times the coefficient of `u ^ b` in `(1 + u) ^ (n + 1 - 2 m) (1 + 2 u + t u ^ 2)
^ m`. -/
theorem choose_mul_sum_pow_pairsWithin (t : ℝ) (B : Finset (Fin (n + 1))) :
    ((n + 1).choose #B : ℝ) * ∑ M ∈ orientedMatchings n m, t ^ pairsWithin M B =
      #(orientedMatchings n m) * (pairPolynomial (n + 1) m t).coeff #B := by
  have h1 : ((n + 1).choose #B : ℝ) * ∑ M ∈ orientedMatchings n m, t ^ pairsWithin M B =
      ∑ A ∈ powersetCard #B (univ : Finset (Fin (n + 1))),
        ∑ M ∈ orientedMatchings n m, t ^ pairsWithin M A := by
    rw [sum_congr rfl fun A hA => sum_pow_pairsWithin_eq_of_card_eq t (mem_powersetCard.1 hA).2,
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun M hM => ?_
  obtain ⟨hM', rfl⟩ := mem_orientedMatchings.1 hM
  rw [coeff_pairPolynomial t hM']

/-- The average does not increase when the set `B` is enlarged. -/
theorem choose_mul_sum_pow_pairsWithin_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hB : b ≤ #B) :
    ((n + 1).choose b : ℝ) * ∑ M ∈ orientedMatchings n m, t ^ pairsWithin M B ≤
      #(orientedMatchings n m) * (pairPolynomial (n + 1) m t).coeff b := by
  obtain ⟨A, hA, rfl⟩ := exists_subset_card_eq hB
  rw [← choose_mul_sum_pow_pairsWithin]
  gcongr ?_ * ∑ M ∈ _, ?_ with M
  exact pow_le_pow_of_le_one h0 h1 (pairsWithin_mono hA)

/-- The coefficients are at most the binomial coefficient times a power of `t`, by the lower bound
for the number of pairs in a set with `b` elements. -/
theorem coeff_pairPolynomial_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hm : 2 * m ≤ n + 1) (b : ℕ) :
    (pairPolynomial (n + 1) m t).coeff b ≤ (n + 1).choose b * t ^ (m + b - (n + 1)) := by
  obtain ⟨M, hM⟩ := orientedMatchings_nonempty hm
  obtain ⟨hM', rfl⟩ := mem_orientedMatchings.1 hM
  rw [coeff_pairPolynomial t hM']
  refine (sum_le_card_nsmul _ _ (t ^ (#M + b - (n + 1))) fun B hB => ?_).trans_eq ?_
  · have := card_add_card_le_pairsWithin hM' B
    rw [(mem_powersetCard.1 hB).2] at this
    exact pow_le_pow_of_le_one h0 h1 (by omega)
  · rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem coeff_pairPolynomial_pos {t : ℝ} (h0 : 0 < t) (hm : 2 * m ≤ n + 1) (hb : b ≤ n + 1) :
    0 < (pairPolynomial (n + 1) m t).coeff b := by
  obtain ⟨M, hM⟩ := orientedMatchings_nonempty hm
  obtain ⟨hM', rfl⟩ := mem_orientedMatchings.1 hM
  rw [coeff_pairPolynomial t hM']
  exact sum_pos (fun B _ => by positivity) (powersetCard_nonempty.2 (by simpa using hb))

/-- The coefficient of `u ^ b` of a polynomial with nonnegative coefficients is at most its value at
`u > 0` divided by `u ^ b`. -/
theorem coeff_pairPolynomial_mul_pow_le {t u : ℝ} (h0 : 0 ≤ t) (hu : 0 ≤ u) (hm : 2 * m ≤ n + 1)
    (b : ℕ) : (pairPolynomial (n + 1) m t).coeff b * u ^ b ≤
      (1 + u) ^ (n + 1 - 2 * m) * (1 + 2 * u + t * u ^ 2) ^ m := by
  obtain ⟨M, hM⟩ := orientedMatchings_nonempty hm
  obtain ⟨hM', rfl⟩ := mem_orientedMatchings.1 hM
  rw [coeff_pairPolynomial t hM', ← sum_powerset_pow_pairsWithin t u hM', sum_mul]
  rw [sum_congr rfl fun B hB => by rw [← (mem_powersetCard.1 hB).2]]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

end TopComb.TverbergCounts
