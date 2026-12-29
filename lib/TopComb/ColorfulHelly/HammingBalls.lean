module

public import Mathlib.Combinatorics.Colex
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Localization.FractionRing
public import TopComb.ColorfulHelly.LinearFamilies

/-!
# Colorful Helly numbers of Hamming balls

For `t < n` and `|X| ≥ 2` the colorful Helly number of the Hamming balls of radius `t` in `X ^ n` is
`2 ^ (t + 1)`.

Let `a i` and `b i` be the centers and points of a comatching of size `m`, and `D i` the set of the
coordinates in which they differ. For every `i` the proof considers at least `2 ^ (n - t - 1)`
products of factors `x k - b i k`, `k ∈ E`, and `x k - a i k`, `k ∈ D i \ E`. They are linearly
independent, because their values at suitable points form a triangular matrix, and lie in the space
of the multilinear polynomials, which has dimension `2 ^ n`. If the balls have a common point, then
the products vanish at this point and lie in a proper subspace.

* `lt_two_pow_of_hammingDist_le`: the resulting bound `m < 2 ^ (t + 1)`.
* `helly_numbers_hammingBalls`: `τ = η = h = 2 ^ (t + 1)` and `τ' = 2 ^ (t + 1) - 1`.

## References

* C. Pohoata, K. Yang, S. Zhang, *Colorful Helly via induced matchings*, arXiv:2501.17149.
* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset Module TopComb.AbstractConvexity

namespace TopComb.ColorfulHelly

variable {X : Type*} [DecidableEq X] {m n t : ℕ}

/-- The Hamming balls of radius `t` in `X ^ n`. -/
def hammingBalls (X : Type*) [DecidableEq X] (n t : ℕ) : Set (Set (Fin n → X)) :=
  {A | ∃ a, A = {x | hammingDist a x ≤ t}}

/-- For a set `D` of coordinates and `e ∈ D` at least half of the sets `E` in a cube of dimension
`n - t` satisfy `2 |E ∩ D| + t < |D|`, or equality and `e ∈ E`. -/
private theorem two_pow_le_two_mul_card {D : Finset (Fin n)} {e : Fin n} (he : e ∈ D)
    (hD : t < #D) : 2 ^ (n - t) ≤ 2 * #{E : Finset (Fin n) |
      2 * #(E ∩ D) + t < #D ∨ 2 * #(E ∩ D) + t = #D ∧ e ∈ E} := by
  set G : Finset (Finset (Fin n)) :=
    {E | 2 * #(E ∩ D) + t < #D ∨ 2 * #(E ∩ D) + t = #D ∧ e ∈ E}
  obtain ⟨S, heS, hSD, hS⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 he)
    (n := #D - t) (by rw [card_singleton]; omega) (Nat.sub_le _ _)
  rw [singleton_subset_iff] at heS
  have hT : #(univ \ (D \ S)) = n - t := by
    rw [card_univ_sdiff, card_sdiff_of_subset hSD, hS, Fintype.card_fin]
    omega
  rw [← hT, ← card_powerset, two_mul]
  suffices h : (univ \ (D \ S)).powerset ⊆ G ∪ G.image (symmDiff S) from
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  intro E hE
  have hE' (k) (hk : k ∈ E) (hkD : k ∈ D) : k ∈ S := by grind [mem_powerset.1 hE hk]
  refine mem_union.2 (or_iff_not_imp_left.2 fun hEG => mem_image.2 ⟨symmDiff S E, ?_, by simp⟩)
  have h1 : (symmDiff S E) ∩ D = S \ (E ∩ D) := by ext k; grind [mem_symmDiff]
  have h2 : #(S \ (E ∩ D)) + #(E ∩ D) = #S := card_sdiff_add_card_eq_card fun k hk =>
    hE' k (mem_inter.1 hk).1 (mem_inter.1 hk).2
  simp only [G, mem_filter_univ, not_or, not_and, not_lt] at hEG
  simp only [G, mem_filter_univ, h1, mem_symmDiff]
  rcases hEG.1.eq_or_lt with h | h
  · exact .inr ⟨by omega, .inl ⟨heS, hEG.2 h.symm⟩⟩
  · exact .inl (by omega)

/-- **Hamming balls with a common point** (Section 3 of arXiv:2501.17149, after Theorem 2.3 of
arXiv:2405.10275). If `dist (a i) (b j) ≤ t` holds if and only if `i ≠ j`, for `i, j < m`, and the
balls of radius `t` with centers `a i` have a common point, then `m < 2 ^ (t + 1)`. -/
theorem lt_two_pow_of_hammingDist_le {a b : Fin m → Fin n → X} {z : Fin n → X}
    (hab : ∀ i j, hammingDist (a i) (b j) ≤ t ↔ i ≠ j) (hz : ∀ i, hammingDist (a i) z ≤ t) :
    m < 2 ^ (t + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · positivity
  let D (i : Fin m) : Finset (Fin n) := {k | a i k ≠ b i k}
  have hD (i) : t < #(D i) := not_le.1 fun h => (hab i i).1 h rfl
  choose e he hmax using fun i => exists_max_image (D i) id (card_pos.1 (pos_of_gt (hD i)))
  let G (i : Fin m) : Finset (Finset (Fin n)) :=
    {E | 2 * #(E ∩ D i) + t < #(D i) ∨ 2 * #(E ∩ D i) + t = #(D i) ∧ e i ∈ E}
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
  -- values at points that agree with a point `c` of the ball outside a set `E` of coordinates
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
      · have h4 : a j k = b j k := by simpa [D] using hk2
        simpa [hx k hkE, h4, eq_comm] using h1 k hk1
    have h4 := card_le_card h3
    have h4' := card_union_le M E
    have h5 := card_sdiff_add_card_inter (D j) F
    have h6 := card_sdiff_add_card_inter F (D j)
    rw [inter_comm] at h5
    have h7 := card_union_of_disjoint (disjoint_sdiff_sdiff (x := D j) (y := F))
    have h8 := (mem_filter.1 hF).2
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
      · simpa [y, hk, hkD] using (mem_filter.1 hkD).2
      · simp [y, hk, hkD]
    · simpa [y, hk, eq_comm] using (mem_filter.1 hkD).2
    rintro ⟨j, F, hF⟩ ⟨i, E, hE⟩ h
    rcases eq_or_ne j i with rfl | hij
    · have hFE : F ⊆ E := fun k hk =>
        by_contra fun hkE => ((hf _ _).1 h).1 k hk (by simp [y, hkE])
      rcases hFE.eq_or_ssubset with rfl | hlt
      · exact .inl rfl
      · exact .inr (Prod.Lex.toLex_lt_toLex.2 (.inl (card_lt_card hlt)))
    · exact .inr (key _ E (b i) _ ((hab j i).2 hij) (fun k hk => by simp [y, hk]) h)
  -- they lie in the space of the multilinear polynomials that vanish at `z`
  let W := Submodule.span K (Set.range fun (S : Finset (Fin n)) (x : Fin n → Option X) =>
    ∏ k ∈ S, u (x k))
  have : FiniteDimensional K W := .span_of_finite K (Set.finite_range _)
  let W' := LinearMap.ker ((LinearMap.proj fun k => some (z k)).comp W.subtype)
  have hW (p) : f p ∈ W := by
    have h1 : f p = ∑ S : Finset (Fin n), ((∏ k ∈ S, α p k) * ∏ k ∈ univ \ S, β p k) •
        fun x : Fin n → Option X => ∏ k ∈ S, u (x k) := by
      ext x
      rw [Finset.sum_apply, show f p x = _ from prod_add _ _ _, powerset_univ]
      exact sum_congr rfl fun S _ => by
        rw [prod_mul_distrib, Pi.smul_apply, smul_eq_mul, mul_right_comm]
    rw [h1]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)
  have hW' (p) : (⟨f p, hW p⟩ : W) ∈ W' := by
    refine LinearMap.mem_ker.2 (by_contra fun h => ?_)
    obtain h1 | ⟨h1, h2⟩ := Prod.Lex.toLex_lt_toLex.1 (key p ∅ z _ (hz _) (fun _ _ => rfl) h)
    exacts [Nat.not_lt_zero _ h1, h2.ne (by rw [card_eq_zero.1 h1])]
  have h1 : Fintype.card (Σ i, G i) < 2 ^ n := by
    have h2 : LinearIndependent K fun p => (⟨⟨f p, hW p⟩, hW' p⟩ : W') :=
      .of_comp (W.subtype.comp W'.subtype) hli
    have h3 : W' ≠ ⊤ := fun h => by
      have h4 : (⟨_, Submodule.subset_span ⟨∅, rfl⟩⟩ : W) ∈ W' := h ▸ Submodule.mem_top
      simpa using LinearMap.mem_ker.1 h4
    refine h2.fintype_card_le_finrank.trans_lt ((Submodule.finrank_lt h3).trans_le
      ((finrank_range_le_card _).trans (by simp)))
  rw [Fintype.card_sigma] at h1
  have h2 : m * 2 ^ (n - t) ≤ 2 * ∑ i, Fintype.card (G i) := by
    rw [mul_sum]
    refine le_trans (by simp) (card_nsmul_le_sum univ _ (2 ^ (n - t)) fun i _ => ?_)
    exact Fintype.card_coe (G i) ▸ two_pow_le_two_mul_card (he i) (hD i)
  have h3 : t < n := ((hD ⟨0, hm⟩).trans_le (card_le_univ _)).trans_eq (Fintype.card_fin n)
  have h4 : 2 ^ (t + 1) * 2 ^ (n - t) = 2 * 2 ^ n := by
    rw [← pow_add, ← pow_succ', show t + 1 + (n - t) = n + 1 by omega]
  exact lt_of_mul_lt_mul_right (h4 ▸ (by omega : m * 2 ^ (n - t) < 2 * 2 ^ n)) (Nat.zero_le _)

/-- For `t < n` and `|X| ≥ 2` there is a comatching of `2 ^ (t + 1)` Hamming balls: the centers are
the vertices of a cube of dimension `t + 1`, and the points are the opposite vertices. -/
theorem hasComatching_hammingBalls [Nontrivial X] (ht : t < n) :
    HasComatching (hammingBalls X n t) (2 ^ (t + 1)) := by
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  let c : (Fin (t + 1) → Bool) → Fin n → X := fun v k =>
    if h : (k : ℕ) < t + 1 then cond (v ⟨k, h⟩) x₀ x₁ else x₀
  have hc (v w) : hammingDist (c v) (c w) = hammingDist v w := by
    refine (congrArg card (Finset.ext fun k => ?_)).trans (card_map (Fin.castLEEmb ht))
    by_cases hk : (k : ℕ) < t + 1
    · obtain ⟨k, rfl⟩ : ∃ k', Fin.castLEEmb ht k' = k := ⟨⟨k, hk⟩, rfl⟩
      rw [mem_map' (Fin.castLEEmb ht), mem_filter_univ, mem_filter_univ]
      simp only [c, Fin.castLEEmb_apply, Fin.val_castLE, dite_eq_left k.2, Fin.eta]
      cases v k <;> cases w k <;> simp [hx, hx.symm]
    · have h (v) : c v k = x₀ := dite_eq_right hk
      simpa [h, Fin.ext_iff] using fun (k' : Fin (t + 1)) _ => (k'.2.trans_le (not_lt.1 hk)).ne
  let v : Fin (2 ^ (t + 1)) ≃ (Fin (t + 1) → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => c fun k => !v i k, fun i => _, fun i => ⟨c (v i), rfl⟩, fun i j => ?_⟩
  refine Iff.trans (b := hammingDist (v j) (fun k => !v i k) ≤ t) (by rw [← hc]; rfl) ?_
  rw [hammingDist, ← Nat.lt_succ_iff, ← v.injective.ne_iff, Ne, funext_iff]
  simpa [Finset.ext_iff, eq_comm] using card_lt_iff_ne_univ {k | v j k ≠ !v i k}

/-- **Colorful Helly for Hamming balls**, upper bounds for all `n` and `X` (Section 3 of
arXiv:2501.17149): `τ' ≤ 2 ^ (t + 1) - 1` and `η ≤ 2 ^ (t + 1)`. -/
theorem helly_numbers_hammingBalls_le (X : Type*) [DecidableEq X] (n t : ℕ) :
    comatchingNumberWithInter (hammingBalls X n t) ≤ (2 ^ (t + 1) - 1 : ℕ) ∧
      colorfulHellyNumber (hammingBalls X n t) ≤ (2 ^ (t + 1) : ℕ) := by
  have h1 : 2 ^ (t + 1) - 1 + 1 = 2 ^ (t + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  refine (fun h2 => ⟨h2, h1 ▸ colorfulHellyNumber_le_of_comatchingNumberWithInter_le h2⟩)
    (comatchingNumberWithInter_le_iff.2 ?_)
  rintro ⟨p, A, hA, hp, z, hz⟩
  choose a ha using hA
  simp only [ha, Set.mem_iInter, Set.mem_ofPred_eq] at hp hz
  exact (lt_two_pow_of_hammingDist_le (fun i j => (hp j i).trans ne_comm) hz).ne h1

/-- **Colorful Helly for Hamming balls** (Section 3 of arXiv:2501.17149). For `t < n` and `|X| ≥ 2`
the Hamming balls of radius `t` in `X ^ n` satisfy `τ = η = h = 2 ^ (t + 1)` and
`τ' = 2 ^ (t + 1) - 1`. The value of `h` is due to N. Alon, Z. Jin and B. Sudakov. -/
theorem helly_numbers_hammingBalls [Nontrivial X] (ht : t < n) :
    comatchingNumber (hammingBalls X n t) = (2 ^ (t + 1) : ℕ) ∧
      comatchingNumberWithInter (hammingBalls X n t) = (2 ^ (t + 1) - 1 : ℕ) ∧
      colorfulHellyNumber (hammingBalls X n t) = (2 ^ (t + 1) : ℕ) ∧
      hellyNumber (hammingBalls X n t) = (2 ^ (t + 1) : ℕ) := by
  have h1 : 2 ^ (t + 1) - 1 + 1 = 2 ^ (t + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have h2 := helly_numbers_eq_of_hasComatching (helly_numbers_hammingBalls_le X n t).1
    (h1.symm ▸ hasComatching_hammingBalls ht)
  rwa [h1] at h2

end TopComb.ColorfulHelly
