module

public import Mathlib.LinearAlgebra.Lagrange
public import TopComb.Index.AlternatingColors
public import TopComb.Index.SchrijverBoxComplex
public import TopComb.Index.SimonyiTardos
public import TopComb.Kneser.MultipleKneser

@[expose] public section

/-!
# The coindex of the box complex of a Kneser graph and the alternation number

For a family `F` of nonempty subsets of a linearly ordered set with `n` elements the box complex
`B₀(KG(F))` of the Kneser graph has coindex at least `n - alt(F) - 1`, where `alt(F)` is the largest
number of elements of a pair of alternating sets that contain no member of `F`
(`TopComb.BoxComplex.coindexGE_kneserGraph_of_orderAlternation`). With the zig-zag theorem of
Simonyi and Tardos this gives the theorem of M. Alishahi and H. Hajiabolhassan that every proper
coloring of `KG(F)` with ordered colors has a complete bipartite subgraph with `n - alt(F)` colors
that alternate between the two sides (`TopComb.exists_alternating_colors_kneserGraph`), and if
`χ(KG(F)) = n - alt(F)` is even, the circular chromatic number of `KG(F)` is equal to the chromatic
number (`TopComb.circularChromaticNumber_kneserGraph_eq`). This holds for the multiple Kneser graphs
of even chromatic number (`TopComb.circularChromaticNumber_multipleKSets_eq`).

For the map from the sphere give the element in place `i` the value `(-1)ⁱ p(i)` at a polynomial `p`
of degree at most `e` with coefficient vector in `Sᵉ`. The signs of these `n` values have an
alternating subsequence with at least `n - e` members (`TopComb.exists_alternating_signs`): the
places can be divided, up to one place that is counted twice, into an alternating subsequence of the
values `(-1)ⁱ p(i)` and a sequence on which the signs of `p(i)` alternate in the weak sense, and by
Lagrange interpolation such a sequence has at most `e + 1` members
(`TopComb.card_le_of_weakly_alternating`).

## References

* M. Alishahi, H. Hajiabolhassan, *On the chromatic number of general Kneser hypergraphs*,
  J. Combin. Theory Ser. B 115 (2015), 186–209, arXiv:1302.5394, Section 6.
-/

noncomputable section

open Finset Polynomial

namespace TopComb

/-! ### Alternating signs -/

private theorem mul_neg_of_mul_pos_of_mul_neg {a b c : ℝ} (h1 : 0 < a * b) (h2 : b * c < 0) :
    a * c < 0 := by
  by_contra! h
  nlinarith [mul_nonneg h (mul_self_nonneg b), mul_neg_of_pos_of_neg h1 h2]

private theorem neg_one_pow_mul_prod_sub_pos (T : Finset ℕ) (t : ℕ) :
    0 < (-1 : ℝ) ^ ((T.erase t).filter (t < ·)).card * ∏ j ∈ T.erase t, ((t : ℝ) - j) := by
  have h1 : (-1 : ℝ) ^ ((T.erase t).filter (t < ·)).card =
      ∏ j ∈ T.erase t, if t < j then (-1 : ℝ) else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [h1, ← prod_mul_distrib]
  refine prod_pos fun j hj => ?_
  split_ifs with h
  · have : (t : ℝ) < j := Nat.cast_lt.2 h
    linarith
  · have : (j : ℝ) < t := Nat.cast_lt.2 (lt_of_le_of_ne (not_lt.1 h) (mem_erase.1 hj).1)
    linarith

/-- If the values of a nonzero polynomial `P` at the points of `T` alternate in sign, where a value
`0` counts with either sign, `T` has at most `deg P + 1` elements. -/
theorem card_le_of_weakly_alternating {P : ℝ[X]} (hP : P ≠ 0) {T : Finset ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (h : ∀ t ∈ T, 0 ≤ δ * (-1) ^ (T.filter (· < t)).card * P.eval (t : ℝ)) :
    T.card ≤ P.natDegree + 1 := by
  by_contra! hlt
  have hcoeff : P.coeff (T.card - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hinj : Set.InjOn (fun t : ℕ => (t : ℝ)) T := Nat.cast_injective.injOn
  rw [Lagrange.coeff_eq_sum hinj ((natDegree_lt_iff_degree_lt hP).1 (by omega))] at hcoeff
  have hterm : ∀ t ∈ T, δ * (-1) ^ (T.card - 1) *
      (P.eval (t : ℝ) / ∏ j ∈ T.erase t, ((t : ℝ) - j)) =
        (δ * (-1) ^ (T.filter (· < t)).card * P.eval (t : ℝ)) /
          ((-1) ^ ((T.erase t).filter (t < ·)).card * ∏ j ∈ T.erase t, ((t : ℝ) - j)) := by
    intro t ht
    have h1 : (T.filter (· < t)).card + ((T.erase t).filter (t < ·)).card = T.card - 1 := by
      rw [← card_erase_of_mem ht, ← card_union_of_disjoint
        (disjoint_left.2 fun x hx hx' => lt_asymm (mem_filter.1 hx).2 (mem_filter.1 hx').2)]
      congr 1
      ext x
      simp only [mem_union, mem_filter, mem_erase]
      grind
    have h2 := (neg_one_pow_mul_prod_sub_pos T t).ne'
    have h3 := right_ne_zero_of_mul h2
    have h4 : ((-1 : ℝ) ^ ((T.erase t).filter (t < ·)).card) *
        (-1) ^ ((T.erase t).filter (t < ·)).card = 1 := by
      rw [← mul_pow]
      simp
    rw [← h1, pow_add, ← mul_div_assoc, div_eq_div_iff h3 h2]
    linear_combination (δ * (-1) ^ (T.filter (· < t)).card * P.eval (t : ℝ) *
      ∏ j ∈ T.erase t, ((t : ℝ) - j)) * h4
  have hsum : ∑ t ∈ T, (δ * (-1) ^ (T.filter (· < t)).card * P.eval (t : ℝ)) /
      ((-1) ^ ((T.erase t).filter (t < ·)).card * ∏ j ∈ T.erase t, ((t : ℝ) - j)) = 0 := by
    rw [← sum_congr rfl hterm, ← mul_sum, hcoeff, mul_zero]
  have hzero := (sum_eq_zero_iff_of_nonneg fun t ht =>
    div_nonneg (h t ht) (neg_one_pow_mul_prod_sub_pos T t).le).1 hsum
  refine hP (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (T.map Nat.castEmbedding)
    (fun x hx => ?_) (by rw [card_map]; omega))
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
  have h1 := hzero t ht
  rw [div_eq_zero_iff, or_iff_left (neg_one_pow_mul_prod_sub_pos T t).ne', mul_eq_zero,
    or_iff_right (mul_ne_zero hδ (pow_ne_zero _ (by norm_num)))] at h1
  exact h1

/-- The first `n` places of a real sequence `s` that is not zero there are divided, with one place
counted twice, into a set `S` on which the signs of `s` alternate and a set `T` on which the signs
of `(-1)ⁱ sᵢ` alternate in the weak sense. The sign `ε` is the sign of `s` at the last element of
`S`. -/
private theorem exists_sign_partition (s : ℕ → ℝ) (n : ℕ) : (∀ i < n, s i = 0) ∨
    ∃ (S T : Finset ℕ) (ε δ : ℝ), ε * ε = 1 ∧ δ ≠ 0 ∧ (∀ a ∈ S, a < n) ∧ (∀ a ∈ T, a < n) ∧
      (∀ a ∈ S, s a ≠ 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → 0 < s a * s b → ∃ x ∈ S, a < x ∧ x < b ∧ s a * s x < 0) ∧
      (∀ a ∈ S, s a * ε < 0 → ∃ x ∈ S, a < x ∧ 0 < s x * ε) ∧
      (∀ t ∈ T, 0 ≤ δ * (-1) ^ (T.filter (· < t)).card * ((-1) ^ t * s t)) ∧
      δ * (-1) ^ T.card * ((-1) ^ n * ε) = 1 ∧ S.card + T.card = n + 1 := by
  induction n with
  | zero => exact Or.inl fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have hsq (k : ℕ) : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    rcases ih with h0 | ⟨S, T, ε, δ, hε, hδ, hSn, hTn, hS0, hSS, hSε, hT, hnext, hcard⟩
    · by_cases hn : s n = 0
      · exact Or.inl fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h0 i) fun h => h ▸ hn
      · right
        -- the first place at which `s` is not zero
        obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < s n * ε := by
          rcases lt_or_gt_of_ne hn with h | h
          · exact ⟨-1, by norm_num, by linarith⟩
          · exact ⟨1, by norm_num, by linarith⟩
        refine ⟨{n}, range (n + 1), ε, ε, hε, fun h => by simp [h] at hε, by simp, by simp,
          by simpa using hn, ?_, ?_, fun t ht => ?_, ?_, by simp; omega⟩
        · intro a ha b hb hab
          rw [mem_singleton] at ha hb
          omega
        · intro a ha hlt
          rw [mem_singleton.1 ha] at hlt
          exact absurd hpos hlt.not_gt
        · have h1 : (range (n + 1)).filter (· < t) = range t := by
            ext x
            simp only [mem_filter, mem_range] at ht ⊢
            omega
          rw [h1, card_range, show ε * (-1) ^ t * ((-1) ^ t * s t) =
            (-1) ^ t * (-1) ^ t * (s t * ε) by ring, hsq, one_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 ht) with h | h
          · rw [h0 t h, zero_mul]
          · exact h ▸ hpos.le
        · rw [card_range]
          linear_combination ε * ε * hsq (n + 1) + hε
    · right
      by_cases hn : s n * ε < 0
      · -- the place `n` continues the alternating sequence
        have hnS : n ∉ S := fun h => lt_irrefl _ (hSn n h)
        refine ⟨insert n S, T, -ε, δ, by linarith, hδ, ?_, fun t ht => (hTn t ht).trans
          (Nat.lt_succ_self n), ?_, ?_, ?_, hT, ?_, ?_⟩
        · intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact Nat.lt_succ_self _
          · exact (hSn a ha).trans (Nat.lt_succ_self n)
        · intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact fun h => by simp [h] at hn
          · exact hS0 a ha
        · intro a ha b hb hab hpos
          rcases mem_insert.1 ha with rfl | ha'
          · rcases mem_insert.1 hb with rfl | hb'
            · exact absurd hab (lt_irrefl _)
            · exact absurd hab (hSn b hb').not_gt
          rcases mem_insert.1 hb with rfl | hb'
          · obtain ⟨x, hx, hax, hxε⟩ := hSε a ha' (mul_neg_of_mul_pos_of_mul_neg hpos hn)
            refine ⟨x, mem_insert_of_mem hx, hax, hSn x hx, ?_⟩
            have h1 := mul_neg_of_mul_pos_of_mul_neg hpos hn
            rw [mul_comm] at h1
            rw [mul_comm]
            exact mul_neg_of_mul_pos_of_mul_neg hxε h1
          · obtain ⟨x, hx, h1⟩ := hSS a ha' b hb' hab hpos
            exact ⟨x, mem_insert_of_mem hx, h1⟩
        · intro a ha hlt
          rcases mem_insert.1 ha with rfl | ha
          · linarith
          · exact ⟨n, mem_insert_self n S, hSn a ha, by linarith⟩
        · linear_combination hnext
        · rw [card_insert_of_notMem hnS]
          omega
      · -- the place `n` continues the weakly alternating sequence
        have hnT : n ∉ T := fun h => lt_irrefl _ (hTn n h)
        have h1 : δ * (-1) ^ T.card * (-1) ^ n = ε := by
          linear_combination ε * hnext - δ * (-1) ^ T.card * (-1) ^ n * hε
        refine ⟨S, insert n T, ε, δ, hε, hδ, fun a ha => (hSn a ha).trans (Nat.lt_succ_self n), ?_,
          hS0, hSS, hSε, ?_, ?_, ?_⟩
        · intro a ha
          rcases mem_insert.1 ha with rfl | ha
          · exact Nat.lt_succ_self _
          · exact (hTn a ha).trans (Nat.lt_succ_self n)
        · intro t ht
          rcases mem_insert.1 ht with rfl | ht
          · have h2 : (insert t T).filter (· < t) = T := by
              ext x
              simp only [mem_filter, mem_insert]
              exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, hTn x h⟩⟩
            rw [h2, ← mul_assoc, h1, mul_comm]
            exact not_lt.1 hn
          · have h2 : (insert n T).filter (· < t) = T.filter (· < t) := by
              ext x
              have := hTn t ht
              simp only [mem_filter, mem_insert]
              exact ⟨fun h => ⟨h.1.resolve_left (by omega), h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
            rw [h2]
            exact hT t ht
        · rw [card_insert_of_notMem hnT, pow_succ, pow_succ]
          linear_combination hnext
        · rw [card_insert_of_notMem hnT]
          omega

/-- **Alternating signs of polynomials.** For a nonzero real polynomial `P` the signs of the numbers
`(-1)ⁱ P(i)` for `i < n` have an alternating subsequence with at least `n - deg P` members. -/
theorem exists_alternating_signs {P : ℝ[X]} (hP : P ≠ 0) (n : ℕ) :
    ∃ S : Finset ℕ, (∀ a ∈ S, a < n) ∧ (∀ a ∈ S, (-1) ^ a * P.eval (a : ℝ) ≠ 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b →
        0 < ((-1) ^ a * P.eval (a : ℝ)) * ((-1) ^ b * P.eval (b : ℝ)) → ∃ x ∈ S, a < x ∧ x < b ∧
          ((-1) ^ a * P.eval (a : ℝ)) * ((-1) ^ x * P.eval (x : ℝ)) < 0) ∧
      n ≤ S.card + P.natDegree := by
  rcases exists_sign_partition (fun a => (-1) ^ a * P.eval (a : ℝ)) n with
    h | ⟨S, T, ε, δ, -, hδ, hSn, -, hS0, hSS, -, hT, -, hcard⟩
  · refine ⟨∅, by simp, by simp, by simp, ?_⟩
    rw [card_empty, zero_add]
    by_contra! hlt
    refine hP (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P ((range n).map Nat.castEmbedding)
      (fun x hx => ?_) (by rwa [card_map, card_range]))
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
    exact (mul_eq_zero.1 (h t (mem_range.1 ht))).resolve_left (pow_ne_zero _ (by norm_num))
  · refine ⟨S, hSn, hS0, hSS, ?_⟩
    have := card_le_of_weakly_alternating hP hδ fun t ht => by
      have h1 := hT t ht
      rwa [← mul_assoc ((-1 : ℝ) ^ t), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h1
    omega

/-! ### The coindex -/

variable {α : Type*} [Fintype α]

open Examples

/-- **The coindex of a Kneser graph and the alternation number**: for a family `F` of nonempty
subsets of an ordered set with `n` elements, `coind B₀(KG(F)) ≥ n - alt(F) - 1`. -/
theorem BoxComplex.coindexGE_kneserGraph_of_orderAlternation [LinearOrder α] {F : Set (Finset α)}
    [Fintype F] (hF : ∅ ∉ F) {e : ℕ} (he : e + 1 ≤ Fintype.card α - orderAlternation 2 0 F) :
    CoindexGE (involution (kneserGraph F)) e := by
  classical
  let q : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  let i (a : α) : ℕ := (q.symm a).val
  have hi {a b : α} : i a < i b ↔ a < b := q.symm.lt_iff_lt
  let P (x : Sphere e) : ℝ[X] := ∑ k : Fin (e + 1), Polynomial.C (x.val k) * Polynomial.X ^ (k : ℕ)
  have heval (x : Sphere e) (t : ℝ) : (P x).eval t = ∑ k, x.val k * t ^ (k : ℕ) := by
    simp [P, eval_finsetSum]
  have hdeg (x : Sphere e) : (P x).natDegree ≤ e := natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.isLt)
  have hP0 (x : Sphere e) : P x ≠ 0 := by
    intro h
    have h1 (j : Fin (e + 1)) : x.val j = 0 := by
      have h2 : (P x).coeff j = x.val j := by
        rw [finsetSum_coeff, Fintype.sum_eq_single j]
        · simp
        · intro k hk
          rw [coeff_C_mul_X_pow]
          split_ifs with h
          · exact absurd (Fin.ext h.symm) hk
          · rfl
      rw [← h2, h, coeff_zero]
    have h2 : x.val = 0 := by ext k; exact h1 k
    simpa [h2] using x.property
  -- the values of the elements
  let v (a : α) (x : Sphere e) : ℝ := (-1) ^ i a * (P x).eval (i a : ℝ)
  have hvc (a) : Continuous (v a) := by
    simp only [v, heval]
    fun_prop
  have hvn (a x) : v a (-x) = -v a x := by
    simp only [v, heval]
    rw [← mul_neg, ← sum_neg_distrib]
    simp
  let w (σ : F) (x : Sphere e) : ℝ := ∏ a ∈ σ.val, max (v a x) 0
  have hw {σ : F} {x} : w σ x ≠ 0 ↔ ∀ a ∈ σ.val, 0 < v a x := by
    refine ⟨fun h a ha => ?_, fun h => (prod_pos fun a ha => lt_max_of_lt_left (h a ha)).ne'⟩
    by_contra! hle
    exact h (prod_eq_zero ha (max_eq_right hle))
  refine coindexGE_of_weights w
    (fun σ => continuous_finsetProd _ fun a _ => (hvc a).max continuous_const)
    (fun σ x => prod_nonneg fun _ _ => le_max_right _ _) (fun σ τ x h1 h2 => ?_) fun x => ?_
  · rw [hw] at h1 h2
    have hdisj : Disjoint σ.val τ.val := disjoint_left.2 fun a ha hb => by
      have := h1 a ha
      have := h2 a hb
      rw [hvn] at this
      linarith
    refine ⟨?_, hdisj⟩
    rintro rfl
    have h0 : σ.val = ∅ := disjoint_self.1 hdisj
    exact hF (h0 ▸ σ.property)
  · obtain ⟨S, hSn, hS0, hSS, hScard⟩ := exists_alternating_signs (hP0 x) (Fintype.card α)
    -- the elements of the alternating subsequence with positive and with negative value
    let ε : Fin 2 → ℝ := ![1, -1]
    let A : Fin 2 → Finset α := fun j => univ.filter fun a => i a ∈ S ∧ 0 < ε j * v a x
    have hv0 {a} (ha : i a ∈ S) : v a x ≠ 0 := hS0 _ ha
    have hsplit {a} (ha : i a ∈ S) : a ∈ A 0 ∨ a ∈ A 1 := by
      rcases lt_or_gt_of_ne (hv0 ha) with h | h
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, ha, by simpa [ε] using h⟩)
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, ha, by simpa [ε] using h⟩)
    have hsign {j a b} (ha : a ∈ A j) (hb : b ∈ A j) : 0 < v a x * v b x := by
      have h1 := (mem_filter.1 ha).2.2
      have h2 := (mem_filter.1 hb).2.2
      fin_cases j
      · simp only [ε, Fin.zero_eta, Matrix.cons_val_zero, one_mul] at h1 h2
        exact mul_pos h1 h2
      · simp only [ε, Fin.mk_one, Matrix.cons_val_one] at h1 h2
        exact mul_pos_of_neg_of_neg (by simpa using h1) (by simpa using h2)
    have hdisj : Disjoint (A 0) (A 1) := disjoint_left.2 fun a ha hb => by
      have h1 := (mem_filter.1 ha).2.2
      have h2 := (mem_filter.1 hb).2.2
      simp only [ε, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      linarith
    have hA : IsAlternatingTuple A := by
      refine ⟨fun j l hjl => ?_, fun j a ha b hb hab => ?_⟩
      · fin_cases j <;> fin_cases l
        · exact absurd rfl hjl
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl hjl
      · obtain ⟨y, hy, h1, h2, h3⟩ := hSS (i a) (mem_filter.1 ha).2.1 (i b) (mem_filter.1 hb).2.1
          (hi.2 hab) (hsign ha hb)
        let z : α := q ⟨y, hSn y hy⟩
        have hz : i z = y := by simp [i, z]
        have hzS : i z ∈ S := hz ▸ hy
        have h3' : v a x * v z x < 0 := by simpa only [v, hz] using h3
        have hzA : ∀ l, z ∈ A l → l ≠ j := fun l hl hlj =>
          absurd (hsign ha (hlj ▸ hl)) h3'.not_gt
        rw [← hz] at h1 h2
        rcases hsplit hzS with h | h
        · exact ⟨0, hzA 0 h, z, h, hi.1 h1, hi.1 h2⟩
        · exact ⟨1, hzA 1 h, z, h, hi.1 h1, hi.1 h2⟩
    have hcard : S.card ≤ ∑ j, (A j).card := by
      rw [Fin.sum_univ_two, ← card_union_of_disjoint hdisj]
      refine (card_le_card (t := (A 0 ∪ A 1).image i) fun y hy => ?_).trans card_image_le
      have hz : i (q ⟨y, hSn y hy⟩) = y := by simp [i]
      exact mem_image.2 ⟨_, mem_union.2 (hsplit (hz.symm ▸ hy)), hz⟩
    have hmem : ∃ j, ∃ σ ∈ F, σ ⊆ A j := by
      by_contra! hcon
      have h1 := sum_card_le_orderAlternation hA
        ((familyColorable_zero_iff_avoids two_pos).2 hcon)
      have := hdeg x
      omega
    obtain ⟨j, σ, hσ, hσA⟩ := hmem
    refine ⟨⟨σ, hσ⟩, ?_⟩
    fin_cases j
    · refine Or.inl (hw.2 fun a ha => ?_)
      simpa [ε] using (mem_filter.1 (hσA ha)).2.2
    · refine Or.inr (hw.2 fun a ha => ?_)
      rw [hvn]
      simpa [ε] using (mem_filter.1 (hσA ha)).2.2

/-! ### Colorful subgraphs and circular colorings -/

section Applications

variable {F : Set (Finset α)}

/-- **The colorful theorem of Alishahi and Hajiabolhassan**: every proper coloring of `KG(F)` with
ordered colors has, for `t ≤ n - alt(F)`, a complete bipartite subgraph on `t` vertices of different
colors that alternate between the two sides in the order of the colors. The alternation number is
the least one over all orders of the ground set. -/
theorem exists_alternating_colors_kneserGraph {C : Type*} [LinearOrder C] (hF : ∅ ∉ F) {t : ℕ}
    (ht : t ≤ Fintype.card α - alternationNumber 2 0 F) (c : (kneserGraph F).Coloring C) :
    ∃ u : Fin t → F, StrictMono (fun k => c (u k)) ∧
      ∀ k l : Fin t, Even k.val → ¬ Even l.val → (kneserGraph F).Adj (u k) (u l) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rcases t with _ | t
  · exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun k => Fin.elim0 k⟩
  · obtain ⟨_, h⟩ := exists_linearOrder_orderAlternation_le 2 0 F
    exact exists_alternating_colors_of_coindexGE
      (BoxComplex.coindexGE_kneserGraph_of_orderAlternation hF (by omega)) c

/-- If the chromatic number of `KG(F)` is `n - alt(F)` for the least alternation number over all
orders and is even, the circular chromatic number is equal to it. -/
theorem circularChromaticNumber_kneserGraph_eq (hF : ∅ ∉ F) {m : ℕ} (hm : 1 ≤ m)
    (hχ : (kneserGraph F).Colorable (2 * m))
    (halt : 2 * m ≤ Fintype.card α - alternationNumber 2 0 F) :
    circularChromaticNumber (kneserGraph F) = 2 * m := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨_, h⟩ := exists_linearOrder_orderAlternation_le 2 0 F
  refine le_antisymm ?_ (le_circularChromaticNumber_of_coindexGE
    (BoxComplex.coindexGE_kneserGraph_of_orderAlternation hF (by omega)))
  exact_mod_cast circularChromaticNumber_le_of_colorable hχ (by omega)

/-- The circular chromatic number of a multiple Kneser graph with even chromatic number is equal to
the chromatic number. -/
theorem circularChromaticNumber_multipleKSets_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {col : α → ι} {s : ι → ℕ} {k m : ℕ} (hk : 1 ≤ k)
    (hχ : (kneserGraph (multipleKSets col s k)).chromaticNumber = (2 * m : ℕ)) (hm : 1 ≤ m) :
    circularChromaticNumber (kneserGraph (multipleKSets col s k)) = 2 * m := by
  have hF : ∅ ∉ multipleKSets col s k := empty_notMem_multipleKSets hk
  refine circularChromaticNumber_kneserGraph_eq hF hm
    (SimpleGraph.chromaticNumber_le_iff_colorable.1 hχ.le) ?_
  have h1 : 2 * m ≤ Fintype.card α - multipleKneserBound 2 col s k + 1 := by
    obtain ⟨J, hJ, hM⟩ := exists_eq_multipleKneserBound 2 col s k
    rw [chromaticNumber_kneserGraph_eq_familyChromatic hF, Nat.cast_inj] at hχ
    rw [← hχ, Nat.add_comm]
    exact familyChromatic_le (familyColorable_multipleKSets le_rfl hk hJ (by rw [← hM]; omega))
  obtain ⟨_, hord⟩ := exists_linearOrder_forall_fiber col
  have h2 := orderAlternation_two_multipleKSets_lt (s := s) hk hord
  have h3 := alternationNumber_le_orderAlternation 2 0 (multipleKSets col s k)
  omega

end Applications

end TopComb
