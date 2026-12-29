module

public import TopComb.TensorRank.SliceRank
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sunflower-free sets of words

Let `β` be an alphabet with `D` letters. A *sunflower* of `k` words in `βⁿ` consists of `k`
different words such that in every coordinate their letters are all equal or pairwise different. By
a theorem of E. Naslund and W. F. Sawin, a set of words in `(ℤ/D)ⁿ`, with `D ≥ 3`, without a
sunflower of three words has at most `c_Dⁿ` elements, where `c_D = 3 ((D - 1) / 2)^{2/3}`.

* `TopComb.WordSunflowerFree k A`: the set `A` of words contains no sunflower of `k` words;
* `TopComb.wordSunflowerFree_three_iff`: for `k = 3` this means that for any three different words
  in `A` there is a coordinate in which exactly two of the letters are equal;
* `TopComb.WordSunflowerFree.piFinset`: products of sets without a sunflower of three words;
* `TopComb.card_le_of_wordSunflowerFree_three`: the theorem of Naslund and Sawin, for a finite
  abelian group as alphabet;
* `TopComb.card_le_of_wordSunflowerFree_zmod`: the theorem for the alphabet `ℤ/D`.

## Implementation notes

For letters `a₀, a₁, a₂` the number `[a₀ = a₁] + [a₁ = a₂] + [a₀ = a₂] - 1` vanishes if and only if
exactly two of the letters are equal. The product of these numbers over all coordinates is a
diagonal function on a sunflower-free set. Written in terms of characters of the group, it is a sum
of products in which at most `2 n` characters are nontrivial, so that one of the three words occurs
with at most `2 n / 3` nontrivial characters.

## References

* E. Naslund, W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017) e15,
  arXiv:1606.09575.
* N. Alon, A. Shpilka, C. Umans, *On sunflowers and matrix multiplication*, Comput. Complexity 22
  (2013), 219–243.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### Sunflowers of words -/

section Words

variable {ι κ β : Type*} {k : ℕ}

/-- A set `A` of words is `k`-*sunflower-free* if for any `k` different words in `A` there is a
coordinate in which the letters are neither all equal nor pairwise different. -/
def WordSunflowerFree (k : ℕ) (A : Finset (ι → β)) : Prop :=
  ∀ x : Fin k → ι → β, Function.Injective x → (∀ i, x i ∈ A) →
    ∃ j, ¬ (∀ i i', x i j = x i' j) ∧ ¬ Function.Injective fun i => x i j

/-- Three letters are neither all equal nor pairwise different if and only if exactly two of them
are equal. -/
theorem not_forall_eq_and_not_injective_iff (a : Fin 3 → β) :
    (¬ (∀ i i', a i = a i') ∧ ¬ Function.Injective a) ↔
      (a 0 = a 1 ∧ a 0 ≠ a 2) ∨ (a 0 = a 2 ∧ a 0 ≠ a 1) ∨ (a 1 = a 2 ∧ a 0 ≠ a 1) := by
  have h4 : (∀ i i', a i = a i') ↔ a 0 = a 1 ∧ a 0 = a 2 := by
    refine ⟨fun h => ⟨h _ _, h _ _⟩, fun h => ?_⟩
    have : ∀ i, a i = a 0 := by
      intro i
      fin_cases i
      exacts [rfl, h.1.symm, h.2.symm]
    exact fun i i' => (this i).trans (this i').symm
  have h5 : Function.Injective a ↔ a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2 := by
    refine ⟨fun h => ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩, fun h i i' hi => ?_⟩
    have := h.1.symm; have := h.2.1.symm; have := h.2.2.symm
    fin_cases i <;> fin_cases i' <;> simp_all
  rw [h4, h5]
  by_cases h1 : a 0 = a 1 <;> by_cases h2 : a 0 = a 2 <;> by_cases h3 : a 1 = a 2 <;> simp_all

/-- A set of words contains no sunflower of three words if and only if any three different words
have a coordinate in which exactly two of the three letters are equal. -/
theorem wordSunflowerFree_three_iff {A : Finset (ι → β)} :
    WordSunflowerFree 3 A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
      ∃ j, (x j = y j ∧ x j ≠ z j) ∨ (x j = z j ∧ x j ≠ y j) ∨ (y j = z j ∧ x j ≠ y j) := by
  constructor
  · intro h x hx y hy z hz hxy hxz hyz
    obtain ⟨j, hj⟩ := h ![x, y, z] (by
      intro i i'
      fin_cases i <;> fin_cases i' <;> simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]) (by
      intro i
      fin_cases i <;> simp [hx, hy, hz])
    exact ⟨j, (not_forall_eq_and_not_injective_iff _).1 hj⟩
  · intro h x hx hA
    obtain ⟨j, hj⟩ := h _ (hA 0) _ (hA 1) _ (hA 2) (hx.ne (by decide)) (hx.ne (by decide))
      (hx.ne (by decide))
    exact ⟨j, (not_forall_eq_and_not_injective_iff _).2 hj⟩

/-- In a set without a sunflower of three words, any three words that are not all equal have a
coordinate in which exactly two of the letters are equal. -/
theorem WordSunflowerFree.exists_of_ne {A : Finset (ι → β)} (h : WordSunflowerFree 3 A)
    {x : Fin 3 → ι → β} (hA : ∀ i, x i ∈ A) (hx : ¬ ∀ i i', x i = x i') :
    ∃ j, ¬ (∀ i i', x i j = x i' j) ∧ ¬ Function.Injective fun i => x i j := by
  by_cases hinj : Function.Injective x
  · exact h x hinj hA
  rcases (not_forall_eq_and_not_injective_iff x).1 ⟨hx, hinj⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h2
    refine ⟨j, (not_forall_eq_and_not_injective_iff _).2 ?_⟩
    have := congrFun h1 j
    tauto

/-- **Products.** If `A` contains no sunflower of three words, the same holds for the set of the
words of length `κ × ι` that are composed of `|κ|` words in `A`. -/
theorem WordSunflowerFree.piFinset [Fintype κ] [DecidableEq κ] {A : Finset (ι → β)}
    (h : WordSunflowerFree 3 A) : WordSunflowerFree 3
      ((Fintype.piFinset fun _ : κ => A).map (Equiv.curry κ ι β).symm.toEmbedding) := by
  intro x hx hA
  have hA' : ∀ i t, (fun j => x i (t, j)) ∈ A := by
    intro i t
    obtain ⟨y, hy, hyx⟩ := mem_map.1 (hA i)
    rw [← hyx]
    exact Fintype.mem_piFinset.1 hy t
  have h01 : x 0 ≠ x 1 := hx.ne (by decide)
  obtain ⟨⟨t, j⟩, hj⟩ := Function.ne_iff.1 h01
  obtain ⟨j', hj'⟩ := h.exists_of_ne (x := fun i j => x i (t, j)) (fun i => hA' i t)
    fun h' => hj (congrFun (h' 0 1) j)
  exact ⟨(t, j'), hj'⟩

end Words

/-! ### The theorem of Naslund and Sawin -/

section Characters

variable {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- The characters in the expansion of `[a₀ = a₁] + [a₁ = a₂] + [a₂ = a₀] - 1`: the index `none`
belongs to the constant, and the index `(i, χ)` to the product `χ (aᵢ₊₁) * χ⁻¹ (aᵢ₊₂)`. -/
private noncomputable def pairChar (o : Option (Fin 3 × AddChar G ℂ)) (i : Fin 3) : AddChar G ℂ :=
  o.elim 1 fun p => if i = p.1 + 1 then p.2 else if i = p.1 + 2 then p.2⁻¹ else 1

private theorem letters_eq_sum (a : Fin 3 → G) :
    ((if a 1 = a 2 then 1 else 0) + (if a 2 = a 0 then 1 else 0) +
      (if a 0 = a 1 then 1 else 0) - 1 : ℂ) =
    ∑ o : Option (Fin 3 × AddChar G ℂ), (o.elim (-1) fun _ => (Fintype.card G : ℂ)⁻¹) *
      ∏ i, pairChar o i (a i) := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ b c : G, (if b = c then (1 : ℂ) else 0) =
      ∑ χ : AddChar G ℂ, (Fintype.card G : ℂ)⁻¹ * (χ b * χ⁻¹ c) := by
    intro b c
    rw [← mul_sum]
    have : ∀ χ : AddChar G ℂ, χ b * χ⁻¹ c = χ (b - c) := fun χ => by
      rw [AddChar.inv_apply, sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp only [this, AddChar.sum_apply_eq_ite, sub_eq_zero]
    split_ifs <;> simp [hG]
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, key, key, key]
  have h0 : ∏ i, pairChar (none : Option (Fin 3 × AddChar G ℂ)) i (a i) = 1 := by simp [pairChar]
  have h1 : ∀ χ : AddChar G ℂ, ∏ i, pairChar (some (0, χ)) i (a i) = χ (a 1) * χ⁻¹ (a 2) := by
    intro χ
    simp [Fin.prod_univ_three, pairChar]
  have h2 : ∀ χ : AddChar G ℂ, ∏ i, pairChar (some (1, χ)) i (a i) = χ (a 2) * χ⁻¹ (a 0) := by
    intro χ
    simp [Fin.prod_univ_three, pairChar, mul_comm]
  have h3 : ∀ χ : AddChar G ℂ, ∏ i, pairChar (some (2, χ)) i (a i) = χ (a 0) * χ⁻¹ (a 1) := by
    intro χ
    simp [Fin.prod_univ_three, pairChar]
  simp only [h0, h1, h2, h3, Option.elim_none, Option.elim_some]
  ring

omit [Fintype G] [DecidableEq G] in
private theorem card_pairChar_le [DecidableEq (AddChar G ℂ)]
    (o : Option (Fin 3 × AddChar G ℂ)) : #{i | pairChar o i ≠ 1} ≤ 2 := by
  rcases o with _ | ⟨i, χ⟩
  · simp [pairChar]
  · have : ({i' | pairChar (some (i, χ)) i' ≠ 1} : Finset (Fin 3)) ⊆ univ.erase i := by
      intro i' hi'
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl
      refine (mem_filter.1 hi').2 ?_
      fin_cases i' <;> simp [pairChar]
    exact (card_le_card this).trans (by simp)

variable [Fintype ι] [DecidableEq ι]

/-- For `D ≥ 3` letters, the number of `n`-tuples of characters with at most `2 n / 3` nontrivial
entries is at most `(3 ((D - 1) / 2)^{2/3})ⁿ`. -/
theorem card_filter_ne_one_le {C : Type*} [Fintype C] [DecidableEq C] (o : C)
    (hD : 3 ≤ Fintype.card C) :
    (#{ψ : ι → C | 3 * #{j | ψ j ≠ o} ≤ 2 * Fintype.card ι} : ℝ) ≤
      (3 * ((Fintype.card C - 1 : ℝ) / 2) ^ (2 / 3 : ℝ)) ^ Fintype.card ι := by
  set n := Fintype.card ι with hn
  set t : ℝ := (Fintype.card C - 1 : ℝ) / 2 with ht
  have hD' : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast hD
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  have ht0 : 0 < t := by linarith
  have h1 : ∀ ψ : ι → C, 3 * #{j | ψ j ≠ o} ≤ 2 * n →
      1 ≤ (t ^ (2 / 3 : ℝ)) ^ n * ∏ j, if ψ j ≠ o then t⁻¹ else 1 := by
    intro ψ hψ
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← Real.rpow_mul_natCast ht0.le,
      inv_pow, ← div_eq_mul_inv, ← Real.rpow_natCast t #{j | ψ j ≠ o}, ← Real.rpow_sub ht0]
    refine Real.one_le_rpow ht1 ?_
    have : (3 * #{j | ψ j ≠ o} : ℝ) ≤ 2 * n := by exact_mod_cast hψ
    linarith
  have h2 : ∑ c : C, (if c ≠ o then t⁻¹ else 1) = 3 := by
    rw [← add_sum_erase univ _ (mem_univ o),
      sum_congr rfl fun c hc => ite_eq_left (ne_of_mem_erase hc), sum_const,
      card_erase_of_mem (mem_univ o), card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega)]
    have : (Fintype.card C : ℝ) - 1 = 2 * t := by rw [ht]; ring
    simp only [ne_eq, not_true_eq_false, ite_false, Nat.cast_one, this]
    field_simp
    norm_num
  calc (#{ψ : ι → C | 3 * #{j | ψ j ≠ o} ≤ 2 * n} : ℝ)
      = ∑ ψ : ι → C with 3 * #{j | ψ j ≠ o} ≤ 2 * n, (1 : ℝ) := by simp
    _ ≤ ∑ ψ : ι → C with 3 * #{j | ψ j ≠ o} ≤ 2 * n,
        (t ^ (2 / 3 : ℝ)) ^ n * ∏ j, (if ψ j ≠ o then t⁻¹ else 1) :=
      sum_le_sum fun ψ hψ => h1 ψ (mem_filter.1 hψ).2
    _ ≤ ∑ ψ : ι → C, (t ^ (2 / 3 : ℝ)) ^ n * ∏ j, (if ψ j ≠ o then t⁻¹ else 1) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ψ _ _ => ?_
      refine mul_nonneg (by positivity) (prod_nonneg fun j _ => ?_)
      split_ifs <;> positivity
    _ = (3 * t ^ (2 / 3 : ℝ)) ^ n := by
      rw [← mul_sum, ← Fintype.piFinset_univ,
        ← prod_univ_sum (fun _ : ι => (univ : Finset C)) fun _ c => if c ≠ o then t⁻¹ else 1,
        prod_congr rfl fun j _ => h2, prod_const, card_univ, mul_pow, mul_comm]

/-- The bound of Naslund and Sawin with a factor `3`, which comes from the three variables of the
function whose slice rank is estimated. -/
theorem card_le_three_mul_of_wordSunflowerFree {A : Finset (ι → G)} (h : WordSunflowerFree 3 A)
    (hD : 3 ≤ Fintype.card G) :
    (#A : ℝ) ≤ 3 * (3 * ((Fintype.card G - 1 : ℝ) / 2) ^ (2 / 3 : ℝ)) ^ Fintype.card ι := by
  classical
  let F : (Fin 3 → G) → ℂ := fun a => (if a 1 = a 2 then 1 else 0) +
    (if a 2 = a 0 then 1 else 0) + (if a 0 = a 1 then 1 else 0) - 1
  have hrank := SliceRank.hasSliceRankLE_of_expansion (ι := Fin 3) (X := fun _ => ι → G) (K := ℂ)
    (univ : Finset (ι → Option (Fin 3 × AddChar G ℂ)))
    (T := fun x => ∏ j, F fun i => x i j)
    (fun s => ∏ j, (s j).elim (-1) fun _ => (Fintype.card G : ℂ)⁻¹)
    (fun i s j => pairChar (s j) i)
    (fun _ (ψ : ι → AddChar G ℂ) a => ∏ j, ψ j (a j))
    (fun _ => {ψ | 3 * #{j | ψ j ≠ 1} ≤ 2 * Fintype.card ι}) ?_ ?_
  · have h1 := hrank.comp fun (_ : Fin 3) (a : A) => (a : ι → G)
    have hle := SliceRank.card_le_of_hasSliceRankLE (A := A) (fun x => ?_) h1
    · rw [Fintype.card_coe, Fin.sum_const, smul_eq_mul] at hle
      have h3 := card_filter_ne_one_le (ι := ι) (1 : AddChar G ℂ) (by rwa [AddChar.card_eq])
      rw [AddChar.card_eq] at h3
      calc (#A : ℝ) ≤ 3 * (#{ψ : ι → AddChar G ℂ |
            3 * #{j | ψ j ≠ 1} ≤ 2 * Fintype.card ι} : ℝ) := by exact_mod_cast hle
        _ ≤ _ := by gcongr
    · have hF : ∀ a : Fin 3 → G, F a = 0 ↔
          ¬ (∀ i i', a i = a i') ∧ ¬ Function.Injective a := by
        intro a
        rw [not_forall_eq_and_not_injective_iff]
        by_cases h1 : a 0 = a 1 <;> by_cases h2 : a 0 = a 2 <;> by_cases h3 : a 1 = a 2 <;>
          simp_all [F, eq_comm]
        norm_num
      rw [ne_eq, prod_eq_zero_iff]
      constructor
      · intro h0
        by_contra hne
        obtain ⟨j, hj⟩ := h.exists_of_ne (x := fun i => (x i : ι → G)) (fun i => (x i).2)
          fun h' => hne fun i i' => Subtype.ext (h' i i')
        exact h0 ⟨j, mem_univ _, (hF _).2 hj⟩
      · rintro hx ⟨j, -, hj⟩
        exact ((hF fun i => (x i : ι → G) j).1 hj).1 fun i i' =>
          congrArg (fun a : A => (a : ι → G) j) (hx i i')
  · intro x
    simp only [F, letters_eq_sum]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_mul_distrib, prod_comm (s := univ (α := ι))]
  · intro s _
    by_contra! hcon
    have h2 : ∑ i : Fin 3, #{j | pairChar (s j) i ≠ 1} ≤ 2 * Fintype.card ι := by
      simp only [card_filter]
      rw [sum_comm]
      refine (sum_le_card_nsmul univ _ 2 fun j _ => ?_).trans (by simp [mul_comm])
      rw [← card_filter]
      exact card_pairChar_le (s j)
    simp only [mem_filter, mem_univ, true_and, not_le] at hcon
    have := hcon 0; have := hcon 1; have := hcon 2
    rw [Fin.sum_univ_three] at h2
    omega

omit [DecidableEq G] [DecidableEq ι] in
/-- **Theorem 5 of Naslund and Sawin for a finite abelian group** as alphabet: if `G` has `D ≥ 3`
elements, then a subset of `Gⁿ` without a sunflower of three words has at most `c_Dⁿ` elements,
where `c_D = (3 / 2^{2/3}) (D - 1)^{2/3}`. -/
theorem card_le_of_wordSunflowerFree_three {A : Finset (ι → G)} (h : WordSunflowerFree 3 A)
    (hD : 3 ≤ Fintype.card G) :
    (#A : ℝ) ≤ (3 / 2 ^ (2 / 3 : ℝ) * (Fintype.card G - 1 : ℝ) ^ (2 / 3 : ℝ)) ^ Fintype.card ι := by
  classical
  have hD' : (3 : ℝ) ≤ Fintype.card G := by exact_mod_cast hD
  have hc : (3 / 2 ^ (2 / 3 : ℝ) * (Fintype.card G - 1 : ℝ) ^ (2 / 3 : ℝ) : ℝ) =
      3 * ((Fintype.card G - 1 : ℝ) / 2) ^ (2 / 3 : ℝ) := by
    rw [Real.div_rpow (by linarith) two_pos.le]
    ring
  rw [hc]
  set c : ℝ := 3 * ((Fintype.card G - 1 : ℝ) / 2) ^ (2 / 3 : ℝ) with hc'
  have hc0 : 0 < c := by
    have : 0 < (Fintype.card G - 1 : ℝ) / 2 := by linarith
    positivity
  have hpow : ∀ k : ℕ, (#A : ℝ) ^ k ≤ 3 * (c ^ Fintype.card ι) ^ k := by
    intro k
    have h1 := card_le_three_mul_of_wordSunflowerFree (h.piFinset (κ := Fin k)) hD
    rw [card_map, Fintype.card_piFinset_const, Fintype.card_prod, Fintype.card_fin, mul_comm k,
      pow_mul, Nat.cast_pow] at h1
    exact h1
  by_contra! hlt
  have hcn : 0 < c ^ Fintype.card ι := by positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 3 ((one_lt_div hcn).2 hlt)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  exact absurd (hpow k) (not_le.2 hk)

end Characters

/-- **Theorem 5 of Naslund and Sawin** (*Upper bounds for sunflower-free sets*, arXiv:1606.09575).
Let `D ≥ 3` and let `A` be a subset of `(ℤ/D)ⁿ` without a sunflower of three words. Then
`|A| ≤ c_Dⁿ` with `c_D = (3 / 2^{2/3}) (D - 1)^{2/3}`. -/
theorem card_le_of_wordSunflowerFree_zmod {D n : ℕ} (hD : 3 ≤ D)
    {A : Finset (Fin n → ZMod D)} (h : WordSunflowerFree 3 A) :
    (#A : ℝ) ≤ (3 / 2 ^ (2 / 3 : ℝ) * (D - 1 : ℝ) ^ (2 / 3 : ℝ)) ^ n := by
  have : NeZero D := ⟨by omega⟩
  simpa [ZMod.card] using card_le_of_wordSunflowerFree_three h (by simpa [ZMod.card] using hD)

end TopComb
