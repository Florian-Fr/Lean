module

public import TopComb.ColorfulHelly.HammingBalls
public import TopComb.HammingBalls.DiametricVolume

/-!
# Pairs of points in Hamming spaces and the Helly number of Hamming balls

Let `a_1, …, a_m` and `b_1, …, b_m` be points of `X^n` such that the Hamming distance of `a_i` and
`b_i` is greater than `t` for all `i`, and the distance of `a_i` and `b_j` is at most `t` for all
`i ≠ j`. N. Alon, Z. Jin and B. Sudakov showed that `m ≤ 2^{t + 1}`, for all `n` and `X`. It
follows that every finite family of Hamming balls of radius `t` contains at most `2^{t + 1}` balls
with the same intersection.

## Main results

* `TopComb.HammingBalls.sum_diametricVolume_div_le_one`: the sharper inequality
  `∑ V(t + s_i, s_i) / 2^{t + s_i} ≤ 1` for the distances `t + s_i` of `a_i` and `b_i`;
* `TopComb.HammingBalls.sum_diametricVolume_div_le_one_bool`: for `X = {0, 1}` the same inequality
  if the sum of the distances of `a_i`, `b_j` and of `a_j`, `b_i` is at most `2 t` for `i ≠ j`;
* `TopComb.HammingBalls.isGreatest_pairSizes`,
  `TopComb.HammingBalls.isGreatest_symmetricPairSizes`: the largest values of `m` under these two
  conditions are `2^{t + 1}`;
* `TopComb.HammingBalls.exists_card_le_iInter_eq`: at most `2^{t + 1}` balls of a finite family have
  the same intersection as all balls of the family;
* `TopComb.HammingBalls.hellyNumber_hammingBalls`: the Helly number of the Hamming balls of radius
  `t` in `X^n` is `2^{t + 1}` for `n > t` and `|X| ≥ 2`.

## Implementation notes

For the first inequality let `D i` be the set of the coordinates in which `a i` and `b i` differ.
For all sets `E` of coordinates that contain few elements of `D i` the products of the factors
`x k - b i k`, `k ∈ E`, and `x k - a i k`, `k ∈ D i \ E`, are linearly independent, because their
values at suitable points form a triangular matrix. They lie in the space of the multilinear
polynomials, which has dimension `2^n`. For `X = {0, 1}` the points `x` that differ from `a i` in
few coordinates in `D i` form pairwise disjoint sets.

## References

* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset Module TopComb.ColorfulHelly

namespace TopComb.HammingBalls

variable {X ι : Type*} [DecidableEq X] {m n t s : ℕ}

/-! ### The inequality for general sets -/

/-- The number of light sets for all pairs together is at most `2^n`. -/
private theorem sum_card_lightSets_le [Fintype ι] {a b : ι → Fin n → X} {s : ι → ℕ}
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t) {D : ι → Finset (Fin n)}
    (hD : ∀ i k, k ∈ D i ↔ a i k ≠ b i k) (hDs : ∀ i, #(D i) = t + s i) {e : ι → Fin n}
    (he : ∀ i, e i ∈ D i) (hmax : ∀ i, ∀ k ∈ D i, k ≤ e i) :
    ∑ i, #(lightSets (D i) (e i) (s i)) ≤ 2 ^ n := by
  let G (i : ι) : Finset (Finset (Fin n)) := lightSets (D i) (e i) (s i)
  -- the elements of `X` and one more element as variables of a field of rational functions
  let K := FractionRing (MvPolynomial (Option X) ℚ)
  let u : Option X → K := fun o => algebraMap (MvPolynomial (Option X) ℚ) K (MvPolynomial.X o)
  have hu : Function.Injective u :=
    (IsFractionRing.injective _ K).comp (MvPolynomial.X_injective (σ := Option X) (R := ℚ))
  let α (p : Σ i, G i) (k : Fin n) : K := if k ∈ p.2.1 ∨ k ∈ D p.1 then 1 else 0
  let β (p : Σ i, G i) (k : Fin n) : K := if k ∈ p.2.1 then -u (some (b p.1 k)) else
    if k ∈ D p.1 then -u (some (a p.1 k)) else 1
  let f (p : Σ i, G i) (x : Fin n → Option X) : K := ∏ k, (α p k * u (x k) + β p k)
  let y (p : Σ i, G i) (k : Fin n) : Option X :=
    if k ∈ p.2.1 then (if k ∈ D p.1 then some (a p.1 k) else none) else some (b p.1 k)
  have hf (p x) : f p x ≠ 0 ↔ (∀ k ∈ p.2.1, x k ≠ some (b p.1 k)) ∧
      ∀ k ∉ p.2.1, k ∈ D p.1 → x k ≠ some (a p.1 k) := by
    simp only [f, α, β, prod_ne_zero_iff, mem_univ, forall_const, ← forall_and]
    refine forall_congr' fun k => ?_
    split_ifs <;> simp_all [← sub_eq_add_neg, sub_ne_zero, hu.eq_iff]
  let φ (E : Finset (Fin n)) : ℕ ×ₗ (Colex (Finset (Fin n)))ᵒᵈ :=
    toLex (#E, OrderDual.toDual (toColex E))
  -- values at points that agree with a point `c` of a ball outside a set `E` of coordinates
  have key (p) (E) (c : Fin n → X) (x) (hc : hammingDist (a p.1) c ≤ t)
      (hx : ∀ k ∉ E, x k = some (c k)) (h : f p x ≠ 0) : φ p.2.1 < φ E := by
    obtain ⟨j, F, hF⟩ := p
    obtain ⟨h1, h2⟩ := (hf _ _).1 h
    dsimp only at h1 h2 hc ⊢
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    let M : Finset (Fin n) := {k | a j k ≠ c k}
    have hM : #M ≤ t := hc
    have h3 : (D j \ F) ∪ (F \ D j) ⊆ M ∪ E := fun k hk => by
      refine mem_union.2 (or_iff_not_imp_right.2 fun hkE => mem_filter.2 ⟨mem_univ _, ?_⟩)
      rcases mem_union.1 hk with hk | hk <;> obtain ⟨hk1, hk2⟩ := mem_sdiff.1 hk
      · simpa [hx k hkE, eq_comm] using h2 k hk2 hk1
      · have h4 : a j k = b j k := by simpa [hD] using hk2
        simpa [hx k hkE, h4, eq_comm] using h1 k hk1
    have h4 := card_le_card h3
    have h4' := card_union_le M E
    have h5 := card_sdiff_add_card_inter (D j) F
    have h6 := card_sdiff_add_card_inter F (D j)
    rw [inter_comm] at h5
    have h7 := card_union_of_disjoint (disjoint_sdiff_sdiff (x := D j) (y := F))
    have h8 := mem_lightSets.1 hF
    have h9 := hDs j
    rcases (show #F ≤ #E by omega).lt_or_eq with hlt | heq
    · exact .inl hlt
    obtain ⟨-, heF⟩ := h8.resolve_left (by omega)
    have hEG : E ⊆ (D j \ F) ∪ (F \ D j) :=
      eq_of_subset_of_card_le h3 (by omega) ▸ subset_union_right
    refine .inr ⟨heq, OrderDual.toDual_lt_toDual.2
      (Colex.toColex_lt_toColex_iff_exists_forall_lt.2 ⟨e j, heF, fun hE => ?_, fun k hk hF => ?_⟩)⟩
    · simpa [heF, he j] using hEG hE
    · exact (hmax j k (by simpa [hF] using hEG hk)).lt_of_ne fun h => hF ((id h : k = e j) ▸ heF)
  -- the products are linearly independent
  have hli : LinearIndependent K f := by
    refine linearIndependent_of_triangular (y := y) (fun p => φ p.2.1)
      (fun p => (hf p _).2 ⟨fun k hk => ?_, fun k hk hkD => ?_⟩) ?_
    · by_cases hkD : k ∈ D p.1
      · simpa [y, hk, hkD] using (hD _ _).1 hkD
      · simp [y, hk, hkD]
    · simpa [y, hk, eq_comm] using (hD _ _).1 hkD
    rintro ⟨j, F, hF⟩ ⟨i, E, hE⟩ h
    rcases eq_or_ne j i with rfl | hij
    · have hFE : F ⊆ E := fun k hk =>
        by_contra fun hkE => ((hf _ _).1 h).1 k hk (by simp [y, hkE])
      rcases hFE.eq_or_ssubset with rfl | hlt
      · exact .inl rfl
      · exact .inr (Prod.Lex.toLex_lt_toLex.2 (.inl (card_lt_card hlt)))
    · exact .inr (key _ E (b i) _ (hab j i hij) (fun k hk => by simp [y, hk]) h)
  -- they lie in the space of the multilinear polynomials
  let W := Submodule.span K (Set.range fun (S : Finset (Fin n)) (x : Fin n → Option X) =>
    ∏ k ∈ S, u (x k))
  have : FiniteDimensional K W := .span_of_finite K (Set.finite_range _)
  have hW (p) : f p ∈ W := by
    have h1 : f p = ∑ S : Finset (Fin n), ((∏ k ∈ S, α p k) * ∏ k ∈ univ \ S, β p k) •
        fun x : Fin n → Option X => ∏ k ∈ S, u (x k) := by
      ext x
      rw [Finset.sum_apply, show f p x = _ from prod_add _ _ _, powerset_univ]
      exact sum_congr rfl fun S _ => by
        rw [prod_mul_distrib, Pi.smul_apply, smul_eq_mul, mul_right_comm]
    rw [h1]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  have h2 : LinearIndependent K fun p => (⟨f p, hW p⟩ : W) := .of_comp W.subtype hli
  have h1 : Fintype.card (Σ i, G i) ≤ 2 ^ n :=
    h2.fintype_card_le_finrank.trans ((finrank_range_le_card _).trans (by simp))
  rw [Fintype.card_sigma] at h1
  exact le_of_eq_of_le (sum_congr rfl fun i _ => (Fintype.card_coe (G i)).symm) h1

/-- The inequality for the volumes follows from the count of the light sets. -/
private theorem sum_div_le_one [Fintype ι] {s : ι → ℕ} (hs : ∀ i, 1 ≤ s i)
    {D : ι → Finset (Fin n)} (hDs : ∀ i, #(D i) = t + s i) {e : ι → Fin n} (he : ∀ i, e i ∈ D i)
    (h : ∑ i, #(lightSets (D i) (e i) (s i)) ≤ 2 ^ n) :
    ∑ i, (diametricVolume (t + s i) (s i) : ℚ) / 2 ^ (t + s i) ≤ 1 := by
  have h1 : ∀ i, (diametricVolume (t + s i) (s i) : ℚ) / 2 ^ (t + s i) =
      (#(lightSets (D i) (e i) (s i)) : ℚ) / 2 ^ n := fun i => by
    have h2 : t + s i ≤ n := by
      rw [← hDs i]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [card_lightSets (he i) (hs i), hDs, Fintype.card_fin, div_eq_div_iff (by positivity)
      (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h2]
  rw [sum_congr rfl fun i _ => h1 i, ← sum_div, div_le_one (by positivity)]
  exact_mod_cast h

/-- The coordinates in which two points differ, and the largest of them. -/
private theorem exists_differing_coordinates {a b : ι → Fin n → X} {s : ι → ℕ}
    (hs : ∀ i, 1 ≤ s i) (h : ∀ i, hammingDist (a i) (b i) = t + s i) :
    ∃ (D : ι → Finset (Fin n)) (e : ι → Fin n), (∀ i k, k ∈ D i ↔ a i k ≠ b i k) ∧
      (∀ i, #(D i) = t + s i) ∧ (∀ i, e i ∈ D i) ∧ ∀ i, ∀ k ∈ D i, k ≤ e i := by
  let D (i : ι) : Finset (Fin n) := {k | a i k ≠ b i k}
  have hD : ∀ i, #(D i) = t + s i := h
  choose e he hmax using fun i => exists_max_image (D i) id
    (card_pos.1 (by have := hD i; have := hs i; omega))
  exact ⟨D, e, fun i k => by simp [D], hD, he, hmax⟩

/-- **Theorem 2.3 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. Let `a_i` and `b_i` be points of `X^n` such that `a_i` and
`b_i` have the Hamming distance `t + s_i` with `s_i ≥ 1`, and `a_i` and `b_j` have distance at most
`t` for `i ≠ j`. Then `∑ V(t + s_i, s_i) / 2^{t + s_i} ≤ 1`. -/
theorem sum_diametricVolume_div_le_one [Fintype ι] {a b : ι → Fin n → X} {s : ι → ℕ}
    (hs : ∀ i, 1 ≤ s i) (h : ∀ i, hammingDist (a i) (b i) = t + s i)
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t) :
    ∑ i, (diametricVolume (t + s i) (s i) : ℚ) / 2 ^ (t + s i) ≤ 1 := by
  obtain ⟨D, e, hD, hDs, he, hmax⟩ := exists_differing_coordinates hs h
  exact sum_div_le_one hs hDs he (sum_card_lightSets_le hab hD hDs he hmax)

/-! ### The inequality for binary strings -/

/-- **Theorem 3.1 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. Let `a_i` and `b_i` be binary strings of length `n` such that
`a_i` and `b_i` have the Hamming distance `t + s_i` with `s_i ≥ 1`, and the sum of the distances of
`a_i`, `b_j` and of `a_j`, `b_i` is at most `2 t` for `i ≠ j`. Then
`∑ V(t + s_i, s_i) / 2^{t + s_i} ≤ 1`. -/
theorem sum_diametricVolume_div_le_one_bool [Fintype ι] {a b : ι → Fin n → Bool} {s : ι → ℕ}
    (hs : ∀ i, 1 ≤ s i) (h : ∀ i, hammingDist (a i) (b i) = t + s i)
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) + hammingDist (a j) (b i) ≤ 2 * t) :
    ∑ i, (diametricVolume (t + s i) (s i) : ℚ) / 2 ^ (t + s i) ≤ 1 := by
  classical
  obtain ⟨D, e, hD, hDs, he, hmax⟩ := exists_differing_coordinates hs h
  refine sum_div_le_one hs hDs he ?_
  -- the coordinates in which a point differs from `a i`
  let E (i : ι) (x : Fin n → Bool) : Finset (Fin n) := {k | x k ≠ a i k}
  have hE : ∀ i k x, k ∈ E i x ↔ x k ≠ a i k := fun i k x => by simp [E]
  let A (i : ι) : Finset (Fin n → Bool) := {x | E i x ∈ lightSets (D i) (e i) (s i)}
  have hA : ∀ i, #(lightSets (D i) (e i) (s i)) ≤ #(A i) := fun i => by
    refine card_le_card_of_injOn (fun F k => xor (a i k) (decide (k ∈ F))) (fun F hF => ?_)
      fun F _ F' _ hFF => ?_
    · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      convert mem_coe.1 hF using 1
      ext k
      by_cases hk : k ∈ F <;> simp [hE, hk]
    · ext k
      have := congrFun hFF k
      by_cases hk : k ∈ F <;> by_cases hk' : k ∈ F' <;> simp_all
  have hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    refine disjoint_left.2 fun x hxi hxj => ?_
    have h1 := mem_lightSets.1 (mem_filter.1 hxi).2
    have h2 := mem_lightSets.1 (mem_filter.1 hxj).2
    -- the inequality in each coordinate
    have h3 : ∀ k, (if k ∈ D i then 1 else 0) + (if k ∈ D j then 1 else 0) ≤
        (if a i k ≠ b j k then 1 else 0) + (if a j k ≠ b i k then 1 else 0) +
          2 * (if k ∈ E i x ∩ D i then 1 else 0) + 2 * (if k ∈ E j x ∩ D j then 1 else 0) := by
      intro k
      simp only [mem_inter, hE, hD]
      cases a i k <;> cases b i k <;> cases a j k <;> cases b j k <;> cases x k <;> decide
    have h4 : ∀ k, k ∈ E i x ∩ D i → (k ∉ D j ∨ k ∈ E j x) →
        (if k ∈ D i then 1 else 0) + (if k ∈ D j then 1 else 0) <
        (if a i k ≠ b j k then 1 else 0) + (if a j k ≠ b i k then 1 else 0) +
          2 * (if k ∈ E i x ∩ D i then 1 else 0) + 2 * (if k ∈ E j x ∩ D j then 1 else 0) := by
      intro k
      simp only [mem_inter, hE, hD]
      cases a i k <;> cases b i k <;> cases a j k <;> cases b j k <;> cases x k <;> decide
    have h4' : ∀ k, k ∈ E j x ∩ D j → (k ∉ D i ∨ k ∈ E i x) →
        (if k ∈ D i then 1 else 0) + (if k ∈ D j then 1 else 0) <
        (if a i k ≠ b j k then 1 else 0) + (if a j k ≠ b i k then 1 else 0) +
          2 * (if k ∈ E i x ∩ D i then 1 else 0) + 2 * (if k ∈ E j x ∩ D j then 1 else 0) := by
      intro k
      simp only [mem_inter, hE, hD]
      cases a i k <;> cases b i k <;> cases a j k <;> cases b j k <;> cases x k <;> decide
    have h5 : ∀ F : Finset (Fin n), ∑ k, (if k ∈ F then 1 else 0) = #F := fun F => by simp
    have h6 : ∀ c d : Fin n → Bool, ∑ k, (if c k ≠ d k then 1 else 0) = hammingDist c d :=
      fun c d => by rw [hammingDist, card_filter]
    have h7 : ∑ k, ((if a i k ≠ b j k then 1 else 0) + (if a j k ≠ b i k then 1 else 0) +
          2 * (if k ∈ E i x ∩ D i then 1 else 0) + 2 * (if k ∈ E j x ∩ D j then 1 else 0)) =
        hammingDist (a i) (b j) + hammingDist (a j) (b i) + 2 * #(E i x ∩ D i) +
          2 * #(E j x ∩ D j) := by
      simp only [sum_add_distrib, ← mul_sum, h5, h6]
    have h8 : ∑ k, ((if k ∈ D i then 1 else 0) + (if k ∈ D j then 1 else 0)) =
        #(D i) + #(D j) := by
      simp only [sum_add_distrib, h5]
    have h9 := sum_le_sum (s := univ) fun k _ => h3 k
    have h10 : ∀ k, ¬ _ < _ := fun k hk =>
      absurd (sum_lt_sum (s := univ) (fun k _ => h3 k) ⟨k, mem_univ k, hk⟩) (by
        rw [h7, h8]
        have := hab i j hij; have := hDs i; have := hDs j
        omega)
    rw [h7, h8] at h9
    have h11 := hab i j hij; have h12 := hDs i; have h13 := hDs j
    have h14 := (h1.resolve_left (by omega)).2
    have h15 := (h2.resolve_left (by omega)).2
    -- the largest elements of both sets are common elements, hence equal
    have h16 : e i ∈ D j ∧ e i ∉ E j x := by
      have := mt (h4 (e i) (mem_inter.2 ⟨h14, he i⟩)) (h10 (e i))
      tauto
    have h17 : e j ∈ D i ∧ e j ∉ E i x := by
      have := mt (h4' (e j) (mem_inter.2 ⟨h15, he j⟩)) (h10 (e j))
      tauto
    exact h16.2 (le_antisymm (hmax i _ h17.1) (hmax j _ h16.1) ▸ h15)
  calc ∑ i, #(lightSets (D i) (e i) (s i)) ≤ ∑ i, #(A i) := sum_le_sum fun i _ => hA i
    _ = #(univ.biUnion A) := (card_biUnion fun i _ j _ hij => hdisj i j hij).symm
    _ ≤ 2 ^ n := (card_le_univ _).trans_eq (by simp)

/-! ### The largest numbers of pairs -/

/-- The numbers `m` for which there are `n > t` and points `a_1, …, a_m, b_1, …, b_m` in `X^n` such
that `a_i` and `b_i` have distance at least `t + s`, and `a_i` and `b_j` have distance at most `t`
for `i ≠ j`. The maximum of this set is the number `f(t, s; X)`, and `f(t; X) = f(t, 1; X)`. -/
def pairSizes (X : Type*) [DecidableEq X] (t s : ℕ) : Set ℕ :=
  {m | ∃ n, t < n ∧ ∃ a b : Fin m → Fin n → X, (∀ i, t + s ≤ hammingDist (a i) (b i)) ∧
    ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t}

/-- The numbers `m` for which there are `n > t` and points `a_1, …, a_m, b_1, …, b_m` in `X^n` such
that `a_i` and `b_i` have distance at least `t + s`, and the sum of the distances of `a_i`, `b_j`
and of `a_j`, `b_i` is at most `2 t` for `i ≠ j`. The maximum of this set is the number
`f'(t, s; X)`, and `f'(t; X) = f'(t, 1; X)`. -/
def symmetricPairSizes (X : Type*) [DecidableEq X] (t s : ℕ) : Set ℕ :=
  {m | ∃ n, t < n ∧ ∃ a b : Fin m → Fin n → X, (∀ i, t + s ≤ hammingDist (a i) (b i)) ∧
    ∀ i j, i ≠ j → hammingDist (a i) (b j) + hammingDist (a j) (b i) ≤ 2 * t}

theorem pairSizes_subset_symmetricPairSizes (X : Type*) [DecidableEq X] (t s : ℕ) :
    pairSizes X t s ⊆ symmetricPairSizes X t s := by
  rintro m ⟨n, hn, a, b, h, hab⟩
  exact ⟨n, hn, a, b, h, fun i j hij => by
    have := hab i j hij; have := hab j i hij.symm; omega⟩

private theorem card_mul_diametricVolume_le [Fintype ι] {r : ι → ℕ} (hs : 1 ≤ s)
    (hr : ∀ i, s ≤ r i)
    (h : ∑ i, (diametricVolume (t + r i) (r i) : ℚ) / 2 ^ (t + r i) ≤ 1) :
    Fintype.card ι * diametricVolume (t + s) s ≤ 2 ^ (t + s) := by
  have h1 : ∀ i, (diametricVolume (t + s) s : ℚ) / 2 ^ (t + s) ≤
      (diametricVolume (t + r i) (r i) : ℚ) / 2 ^ (t + r i) := by
    intro i
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hr i)
    have h2 := two_pow_mul_diametricVolume_le hs (Nat.le_add_left s t) j
    rw [show t + s + j = t + r i by omega, ← hj] at h2
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      show (2 : ℚ) ^ (t + r i) = 2 ^ j * 2 ^ (t + s) by rw [← pow_add]; congr 1; omega]
    calc (diametricVolume (t + s) s : ℚ) * (2 ^ j * 2 ^ (t + s)) =
        ((2 ^ j * diametricVolume (t + s) s : ℕ) : ℚ) * 2 ^ (t + s) := by push_cast; ring
      _ ≤ _ := by gcongr
  have h2 := (sum_le_sum fun i (_ : i ∈ univ) => h1 i).trans h
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_one (by positivity)] at h2
  exact_mod_cast h2

/-- **The bound `f(t, s; X) ≤ 2^{t + s} / V(t + s, s)`** of arXiv:2405.10275, Theorem 2.3, for a
finite index set. -/
theorem card_mul_diametricVolume_le_of_pairs [Fintype ι] (hs : 1 ≤ s) {a b : ι → Fin n → X}
    (h : ∀ i, t + s ≤ hammingDist (a i) (b i))
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t) :
    Fintype.card ι * diametricVolume (t + s) s ≤ 2 ^ (t + s) :=
  card_mul_diametricVolume_le (r := fun i => hammingDist (a i) (b i) - t) hs
    (fun i => by have := h i; omega)
    (sum_diametricVolume_div_le_one (fun i => by have := h i; omega)
      (fun i => by have := h i; omega) hab)

/-- **The bound `f'(t, s; {0, 1}) ≤ 2^{t + s} / V(t + s, s)`** of arXiv:2405.10275, Theorem 3.1, for
a finite index set. -/
theorem card_mul_diametricVolume_le_of_pairs_bool [Fintype ι] (hs : 1 ≤ s)
    {a b : ι → Fin n → Bool} (h : ∀ i, t + s ≤ hammingDist (a i) (b i))
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) + hammingDist (a j) (b i) ≤ 2 * t) :
    Fintype.card ι * diametricVolume (t + s) s ≤ 2 ^ (t + s) :=
  card_mul_diametricVolume_le (r := fun i => hammingDist (a i) (b i) - t) hs
    (fun i => by have := h i; omega)
    (sum_diametricVolume_div_le_one_bool (fun i => by have := h i; omega)
      (fun i => by have := h i; omega) hab)

/-- The upper bound in Theorem 1.5 of arXiv:2405.10275 for a finite index set. -/
theorem card_le_two_pow_of_pairs [Fintype ι] {a b : ι → Fin n → X}
    (h : ∀ i, t + 1 ≤ hammingDist (a i) (b i))
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) ≤ t) : Fintype.card ι ≤ 2 ^ (t + 1) := by
  simpa [diametricVolume_one] using card_mul_diametricVolume_le_of_pairs le_rfl h hab

/-- The upper bound in Theorem 1.6 of arXiv:2405.10275 for a finite index set. -/
theorem card_le_two_pow_of_pairs_bool [Fintype ι] {a b : ι → Fin n → Bool}
    (h : ∀ i, t + 1 ≤ hammingDist (a i) (b i))
    (hab : ∀ i j, i ≠ j → hammingDist (a i) (b j) + hammingDist (a j) (b i) ≤ 2 * t) :
    Fintype.card ι ≤ 2 ^ (t + 1) := by
  simpa [diametricVolume_one] using card_mul_diametricVolume_le_of_pairs_bool le_rfl h hab

/-- **The bound `f(t, s; X) ≤ 2^{t + s} / V(t + s, s)`** of arXiv:2405.10275, Theorem 2.3. -/
theorem mul_diametricVolume_le_of_mem_pairSizes (hs : 1 ≤ s) (hm : m ∈ pairSizes X t s) :
    m * diametricVolume (t + s) s ≤ 2 ^ (t + s) := by
  obtain ⟨n, -, a, b, h, hab⟩ := hm
  simpa using card_mul_diametricVolume_le_of_pairs hs h hab

/-- **The bound `f'(t, s; {0, 1}) ≤ 2^{t + s} / V(t + s, s)`** of arXiv:2405.10275, Theorem 3.1. -/
theorem mul_diametricVolume_le_of_mem_symmetricPairSizes (hs : 1 ≤ s)
    (hm : m ∈ symmetricPairSizes Bool t s) :
    m * diametricVolume (t + s) s ≤ 2 ^ (t + s) := by
  obtain ⟨n, -, a, b, h, hab⟩ := hm
  simpa using card_mul_diametricVolume_le_of_pairs_bool hs h hab

/-- A binary code of length `t + s` and distance `s` gives pairs of points: the partner of a word
is the opposite word. Hence `f(t, s; {0, 1}) ≥ A(t + s, s)` for the largest size `A(t + s, s)` of
such a code, as in Section 3 of arXiv:2405.10275. -/
theorem card_mem_pairSizes_of_code (hs : 1 ≤ s) (C : Finset (Fin (t + s) → Bool))
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → s ≤ hammingDist c c') : #C ∈ pairSizes Bool t s := by
  have h : ∀ c c' : Fin (t + s) → Bool,
      hammingDist c (fun k => !c' k) + hammingDist c c' = t + s := by
    intro c c'
    rw [hammingDist, hammingDist, ← card_union_of_disjoint]
    · convert card_univ (α := Fin (t + s)) using 2
      · ext k
        cases hc : c k <;> cases hc' : c' k <;> simp [hc, hc']
      · simp
    · refine disjoint_filter.2 fun k _ h1 h2 => ?_
      cases hc : c k <;> cases hc' : c' k <;> simp_all
  let e := C.equivFin.symm
  refine ⟨t + s, by omega, fun i => e i, fun i k => !(e i).1 k, fun i => ?_, fun i j hij => ?_⟩
  · have := h (e i) (e i)
    rw [hammingDist_self] at this
    dsimp only
    omega
  · have h1 := h (e i) (e j)
    have h2 := hC _ (e i).2 _ (e j).2 fun h => hij (e.injective (Subtype.ext h))
    dsimp only
    omega

theorem two_pow_mem_pairSizes (X : Type*) [DecidableEq X] [Nontrivial X] (t : ℕ) :
    2 ^ (t + 1) ∈ pairSizes X t 1 := by
  obtain ⟨p, A, hA, hp⟩ := hasComatching_hammingBalls (X := X) (Nat.lt_succ_self t)
  choose a ha using hA
  simp only [ha, Set.mem_ofPred_eq] at hp
  exact ⟨t + 1, by omega, a, p, fun i => not_le.1 fun h => (hp i i).1 h rfl,
    fun i j hij => (hp j i).2 hij.symm⟩

/-- **Theorem 1.5 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275: `f(t; X) = 2^{t + 1}` for every `t ≥ 0` and every set `X` with
at least two elements. That is, `2^{t + 1}` is the largest number `m` for which there are `n > t`
and points `a_1, …, a_m, b_1, …, b_m` in `X^n` such that the distance of `a_i` and `b_i` is at least
`t + 1` for all `i`, and the distance of `a_i` and `b_j` is at most `t` for `i ≠ j`. -/
theorem isGreatest_pairSizes (X : Type*) [DecidableEq X] [Nontrivial X] (t : ℕ) :
    IsGreatest (pairSizes X t 1) (2 ^ (t + 1)) :=
  ⟨two_pow_mem_pairSizes X t, fun m hm => by
    obtain ⟨n, -, a, b, h, hab⟩ := hm
    simpa using card_le_two_pow_of_pairs h hab⟩

/-- **Theorem 1.6 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275: `f'(t; {0, 1}) = 2^{t + 1}` for every `t ≥ 0`. That is,
`2^{t + 1}` is the largest number `m` for which there are `n > t` and binary strings
`a_1, …, a_m, b_1, …, b_m` of length `n` such that the distance of `a_i` and `b_i` is at least
`t + 1` for all `i`, and the sum of the distances of `a_i`, `b_j` and of `a_j`, `b_i` is at most
`2 t` for `i ≠ j`. -/
theorem isGreatest_symmetricPairSizes (t : ℕ) :
    IsGreatest (symmetricPairSizes Bool t 1) (2 ^ (t + 1)) :=
  ⟨pairSizes_subset_symmetricPairSizes _ _ _ (two_pow_mem_pairSizes Bool t), fun m hm => by
    obtain ⟨n, -, a, b, h, hab⟩ := hm
    simpa using card_le_two_pow_of_pairs_bool h hab⟩

/-- **Proposition 1.4 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275: `f(t; X) ≤ C(2 t + 2, t + 1)`. The bound `2^{t + 1}` of
`isGreatest_pairSizes` is smaller for `t ≥ 1`. -/
theorem le_choose_of_mem_pairSizes (hm : m ∈ pairSizes X t 1) :
    m ≤ (2 * t + 2).choose (t + 1) := by
  have h1 : ∀ k : ℕ, 2 ^ k ≤ k.centralBinom := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_of_mul_le_mul_left ?_ k.succ_pos
      rw [Nat.succ_mul_centralBinom_succ, pow_succ]
      nlinarith
  obtain ⟨n, -, a, b, h, hab⟩ := hm
  have h2 := (card_le_two_pow_of_pairs h hab).trans (h1 (t + 1))
  rwa [Fintype.card_fin, Nat.centralBinom_eq_two_mul_choose, mul_add, mul_one] at h2

/-! ### Intersections of Hamming balls -/

/-- **Theorem 1.2 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. Every finite family of Hamming balls of radius `t` in `X^n`
contains at most `2^{t + 1}` balls whose intersection is the intersection of all balls of the
family. -/
theorem exists_card_le_iInter_eq [Fintype ι] (a : ι → Fin n → X) (t : ℕ) :
    ∃ I : Finset ι, #I ≤ 2 ^ (t + 1) ∧
      ⋂ i ∈ I, {x | hammingDist (a i) x ≤ t} = ⋂ i, {x | hammingDist (a i) x ≤ t} := by
  classical
  let B (i : ι) : Set (Fin n → X) := {x | hammingDist (a i) x ≤ t}
  obtain ⟨I, hI, hmin⟩ := exists_min_image
    ({I : Finset ι | ⋂ i ∈ I, B i = ⋂ i, B i} : Finset (Finset ι)) card
    ⟨univ, mem_filter.2 ⟨mem_univ _, by simp⟩⟩
  have hI := (mem_filter.1 hI).2
  refine ⟨I, ?_, hI⟩
  -- by minimality every ball in `I` misses a point of the intersection of the other balls in `I`
  have hb : ∀ j : I, ∃ x, (∀ i : I, i ≠ j → hammingDist (a i) x ≤ t) ∧
      ¬ hammingDist (a j) x ≤ t := by
    intro j
    by_contra! hcon
    have h1 : ⋂ i ∈ I.erase j, B i = ⋂ i, B i := by
      rw [← hI]
      refine Set.Subset.antisymm (fun x hx => ?_)
        (Set.biInter_subset_biInter_left fun i hi => mem_of_mem_erase hi)
      have h2 : ∀ i : I, i ≠ j → hammingDist (a i) x ≤ t := fun i hij =>
        Set.mem_iInter₂.1 hx i (mem_erase.2 ⟨fun h => hij (Subtype.ext h), i.2⟩)
      refine Set.mem_iInter₂.2 fun i hi => ?_
      by_cases hij : (⟨i, hi⟩ : I) = j
      · subst hij
        exact hcon x h2
      · exact h2 ⟨i, hi⟩ hij
    have h2 := hmin _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    have h3 := card_erase_lt_of_mem j.2
    omega
  choose b hb hbj using hb
  simpa using card_le_two_pow_of_pairs (a := fun i : I => a i) (b := b)
    (fun j => not_le.1 (hbj j)) fun i j hij => hb j i hij

/-- **Theorem 1.1 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. For `n > t ≥ 0` and every set `X` with at least two elements,
the Helly number of the family of the Hamming balls of radius `t` in `X^n` is `2^{t + 1}`. -/
theorem hellyNumber_hammingBalls (X : Type*) [DecidableEq X] [Nontrivial X] (ht : t < n) :
    hellyNumber (hammingBalls X n t) = (2 ^ (t + 1) : ℕ) :=
  (helly_numbers_hammingBalls ht).2.2.2

end TopComb.HammingBalls
