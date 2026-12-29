module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Sym.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pairs of sequences of sets

For sequences `A` and `B` of `n` finite sets let `dist(A, B)` be the number of the positions `k`
with `A_k ∩ B_k = ∅`. Let `f(n, t, a, b; X)` be the largest `m` for which there are sequences
`A_1, …, A_m` of `n` subsets of `X` with at most `a` elements and sequences `B_1, …, B_m` of `n`
subsets of `X` with at most `b` elements such that `dist(A_i, B_j) ≥ t + 1` if and only if `i = j`.
For `a = b = 1` these are pairs of points in the Hamming space `X^n`.

* `TopComb.HammingBalls.card_le_choose_pow`: the case `n = t + 1` of the upper bound, a theorem of
  N. Alon;
* `TopComb.HammingBalls.isGreatest_setPairSizes_succ`: `f(t + 1, t, a, b; X) = C(a + b, b)^{t + 1}`;
* `TopComb.HammingBalls.exists_isGreatest_setPairSizes`: for `n > t` and `|X| ≥ a + b`,
  `C(n, t + 1) (C(a + b, b) - 2)^{t + 1} ≤ f(n, t, a, b; X) ≤ C(n, t + 1) C(a + b, b)^{t + 1}`.

## References

* N. Alon, *An extremal problem for sets with applications to graph theory*, Journal of
  Combinatorial Theory, Series A 40 (1985), 82–89.
* N. Alon, Z. Jin, B. Sudakov, *The Helly number of Hamming balls and related problems*,
  arXiv:2405.10275.
-/

@[expose] public section

open Finset

namespace TopComb.HammingBalls

variable {X ι τ : Type*} {a b n t : ℕ}

/-! ### The case of `t + 1` positions -/

section Multipart

/-- A set with at most `b` elements is listed by a sequence of `b` numbers, filled with `-1`. -/
private theorem exists_padding (g : X → ℕ) {B : Finset X} (hB : #B ≤ b) :
    ∃ β : Fin b → ℚ, (∀ x ∈ B, ∃ l, β l = g x) ∧ ∀ l, β l = -1 ∨ ∃ x ∈ B, β l = g x := by
  refine ⟨fun l => if h : (l : ℕ) < #B then (g (B.equivFin.symm ⟨l, h⟩) : ℚ) else -1,
    fun x hx => ⟨⟨B.equivFin ⟨x, hx⟩, (B.equivFin ⟨x, hx⟩).2.trans_le hB⟩, by simp⟩, fun l => ?_⟩
  by_cases h : (l : ℕ) < #B
  · exact .inr ⟨_, (B.equivFin.symm ⟨l, h⟩).2, by simp [h]⟩
  · exact .inl (by simp [h])

/-- **N. Alon's theorem on sequences of sets.** Let `A_i` and `B_i` be families of sets with at most
`a` and at most `b` elements that are indexed by `τ`. If all sets `A_{i, k} ∩ B_{j, k}` are empty if
and only if `i = j`, then there are at most `C(a + b, b)^{|τ|}` indices `i`. -/
theorem card_le_choose_pow [Fintype ι] [Fintype τ] (A B : ι → τ → Finset X)
    (hA : ∀ i k, #(A i k) ≤ a) (hB : ∀ i k, #(B i k) ≤ b)
    (h : ∀ i j, (∀ k, Disjoint (A i k) (B j k)) ↔ i = j) :
    Fintype.card ι ≤ (a + b).choose b ^ Fintype.card τ := by
  classical
  -- the elements are natural numbers
  let U : Finset X := univ.biUnion fun i => univ.biUnion fun k => A i k ∪ B i k
  have hU : ∀ i k, ∀ x, x ∈ A i k ∨ x ∈ B i k → x ∈ U := fun i k x hx =>
    mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨k, mem_univ _, mem_union.2 hx⟩⟩
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 U.countable_toSet
  choose β hβ hβ' using fun i k => exists_padding (b := b) g (hB i k)
  let q (j : ι) (k : τ) : Polynomial ℚ := ∏ x ∈ A j k, (Polynomial.X - Polynomial.C (g x : ℚ))
  let F (i j : ι) : ℚ := ∏ k, ∏ l, (q j k).eval (β i k l)
  have hF : ∀ i j, F i j ≠ 0 ↔ j = i := by
    intro i j
    rw [← h j i]
    simp only [F, q, prod_ne_zero_iff, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_ne_zero, mem_univ, true_imp_iff, disjoint_left]
    refine forall_congr' fun k => ⟨fun h1 x hx hx' => ?_, fun h1 l x hx hl => ?_⟩
    · obtain ⟨l, hl⟩ := hβ i k x hx'
      exact h1 l x hx hl
    · rcases hβ' i k l with h2 | ⟨y, hy, h2⟩
      · rw [h2] at hl
        have : (0 : ℚ) ≤ g x := Nat.cast_nonneg _
        linarith
      · rw [h2] at hl
        have h3 := hg (hU i k y (.inr hy)) (hU j k x (.inl hx)) (by exact_mod_cast hl)
        exact h1 hx (h3 ▸ hy)
  -- the functions `F i` are combinations of products of monomials in the coefficients
  let M (σ : τ → Sym (Fin (a + 1)) b) (j : ι) : ℚ :=
    ∏ k, ((σ k : Multiset (Fin (a + 1))).map fun s : Fin (a + 1) => (q j k).coeff s).prod
  have hM : ∀ i, F i ∈ Submodule.span ℚ (Set.range M) := by
    intro i
    have h1 : F i = ∑ p : τ × Fin b → Fin (a + 1), (∏ s, β i s.1 s.2 ^ (p s : ℕ)) •
        M fun k => ⟨univ.val.map fun l => p (k, l), by simp⟩ := by
      funext j
      have h2 : ∀ k l, (q j k).eval (β i k l) =
          ∑ s : Fin (a + 1), (q j k).coeff s * β i k l ^ (s : ℕ) := by
        intro k l
        rw [Polynomial.eval_eq_sum_range' (n := a + 1), sum_range]
        refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
        exact (sum_le_card_nsmul _ _ 1 fun x _ => (Polynomial.natDegree_X_sub_C _).le).trans
          (by simpa using hA j k)
      simp only [F, h2]
      rw [← Fintype.prod_prod_type' fun k l =>
        ∑ s : Fin (a + 1), (q j k).coeff s * β i k l ^ (s : ℕ),
        Fintype.prod_sum, Finset.sum_apply]
      refine sum_congr rfl fun p _ => ?_
      rw [prod_mul_distrib, mul_comm, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [Fintype.prod_prod_type]
      refine prod_congr rfl fun k _ => ?_
      simp [List.prod_ofFn]
    rw [h1]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hind : LinearIndependent ℚ F := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h1 := congrFun hc i
    rw [Finset.sum_apply, sum_eq_single i (fun j _ hj => ?_) (by simp)] at h1
    · exact (mul_eq_zero.1 h1).resolve_right ((hF i i).2 rfl)
    · have : F j i = 0 := by
        by_contra h2
        exact hj ((hF j i).1 h2).symm
      simp [this]
  have h1 : LinearIndependent ℚ fun i => (⟨F i, hM i⟩ : Submodule.span ℚ (Set.range M)) :=
    LinearIndependent.of_comp (Submodule.subtype _) hind
  refine h1.fintype_card_le_finrank.trans ((finrank_range_le_card M).trans (le_of_eq ?_))
  rw [Fintype.card_fun, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 2
  omega

end Multipart

/-! ### Pairs of sequences of sets -/

section Sequences

/-- The number of the positions in which two sequences of sets have disjoint members. -/
noncomputable def setDist (A B : Fin n → Finset X) : ℕ :=
  open scoped Classical in #{k | Disjoint (A k) (B k)}

/-- The numbers `m` for which there are `m` pairs of sequences `A_i` and `B_i` of `n` subsets of `X`
with at most `a` and at most `b` elements such that `A_i` and `B_j` have at least `t + 1` disjoint
members if and only if `i = j`. The number `f(n, t, a, b; X)` is the largest element of this set. -/
def setPairSizes (X : Type*) (n t a b : ℕ) : Set ℕ :=
  {m | ∃ A B : Fin m → Fin n → Finset X, (∀ i k, #(A i k) ≤ a) ∧ (∀ i k, #(B i k) ≤ b) ∧
    ∀ i j, t + 1 ≤ setDist (A i) (B j) ↔ i = j}

/-- For sequences of sets with one element the number of disjoint members is the Hamming
distance. -/
theorem setDist_singleton [DecidableEq X] (x y : Fin n → X) :
    setDist (fun k => {x k}) (fun k => {y k}) = hammingDist x y := by
  simp [setDist, hammingDist]

theorem card_mem_setPairSizes [Fintype ι] {A B : ι → Fin n → Finset X} (hA : ∀ i k, #(A i k) ≤ a)
    (hB : ∀ i k, #(B i k) ≤ b) (h : ∀ i j, t + 1 ≤ setDist (A i) (B j) ↔ i = j) :
    Fintype.card ι ∈ setPairSizes X n t a b :=
  let e := (Fintype.equivFin ι).symm
  ⟨fun i => A (e i), fun i => B (e i), fun i => hA (e i), fun i => hB (e i), fun i j =>
    (h (e i) (e j)).trans e.injective.eq_iff⟩

/-- The upper bound in **Proposition 4.8 of N. Alon, Z. Jin and B. Sudakov**, arXiv:2405.10275. -/
theorem le_choose_mul_choose_pow_of_mem_setPairSizes {m : ℕ} (hm : m ∈ setPairSizes X n t a b) :
    m ≤ n.choose (t + 1) * (a + b).choose b ^ (t + 1) := by
  classical
  obtain ⟨A, B, hA, hB, h⟩ := hm
  have h1 : ∀ i, ∃ T : Finset (Fin n), #T = t + 1 ∧ ∀ k ∈ T, Disjoint (A i k) (B i k) := by
    intro i
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq ((h i i).2 rfl)
    exact ⟨T, hTc, fun k hk => (mem_filter.1 (hT hk)).2⟩
  choose T hT hTd using h1
  have h2 : ∀ S ∈ powersetCard (t + 1) (univ : Finset (Fin n)),
      #{i | T i = S} ≤ (a + b).choose b ^ (t + 1) := by
    intro S hS
    have h3 := card_le_choose_pow (ι := {i // T i = S}) (τ := S) (a := a) (b := b)
      (fun i k => A i k) (fun i k => B i k) (fun i k => hA i k) (fun i k => hB i k) fun i j => by
        refine ⟨fun h3 => Subtype.ext ((h i j).1 ?_), ?_⟩
        · rw [← (mem_powersetCard.1 hS).2]
          exact card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, h3 ⟨k, hk⟩⟩
        · rintro rfl k
          exact hTd i k (i.2.symm ▸ k.2)
    rwa [Fintype.card_subtype, Fintype.card_coe, (mem_powersetCard.1 hS).2] at h3
  have h3 := card_eq_sum_card_fiberwise (f := T) (s := (univ : Finset (Fin m)))
    (t := powersetCard (t + 1) univ) fun i _ =>
      mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, hT i⟩)
  rw [card_univ, Fintype.card_fin] at h3
  rw [h3]
  refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem exists_finset (hX : ((a + b : ℕ) : ℕ∞) ≤ ENat.card X) :
    ∃ S : Finset X, #S = a + b := by
  classical
  rcases finite_or_infinite X with hX' | hX'
  · have := Fintype.ofFinite X
    rw [ENat.card_eq_coe_fintype_card] at hX
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := a + b)
      (by rw [card_univ]; exact_mod_cast hX)
    exact ⟨S, hS⟩
  · exact Infinite.exists_subset_card_eq X (a + b)

/-- Two `a`-element subsets `P` and `Q` of a set `S` with `a + b` elements are equal if and only if
`P` does not meet `S \ Q`. -/
private theorem disjoint_sdiff_iff_eq [DecidableEq X] {S P Q : Finset X} (hP : P ∈ powersetCard a S)
    (hQ : Q ∈ powersetCard a S) : Disjoint P (S \ Q) ↔ P = Q := by
  have hP := mem_powersetCard.1 hP
  have hQ := mem_powersetCard.1 hQ
  refine ⟨fun h => eq_of_subset_of_card_le (fun x hx => ?_) (hQ.2.trans hP.2.symm).le, ?_⟩
  · by_contra hxQ
    exact disjoint_left.1 h hx (mem_sdiff.2 ⟨hP.1 hx, hxQ⟩)
  · rintro rfl
    exact disjoint_sdiff

/-- The lower bound in **Proposition 4.8 of N. Alon, Z. Jin and B. Sudakov**, arXiv:2405.10275. -/
theorem exists_mem_setPairSizes (hX : ((a + b : ℕ) : ℕ∞) ≤ ENat.card X) :
    ∃ m ∈ setPairSizes X n t a b, n.choose (t + 1) * ((a + b).choose b - 2) ^ (t + 1) ≤ m := by
  classical
  obtain ⟨S, hS⟩ := exists_finset hX
  have hP : #(powersetCard a S) = (a + b).choose b := by
    rw [card_powersetCard, hS, Nat.choose_symm_add]
  rcases Nat.lt_or_ge 1 ((a + b).choose b) with h1 | h1
  swap
  · refine ⟨0, ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    rw [Nat.sub_eq_zero_of_le (by omega), zero_pow (by omega), mul_zero]
  obtain ⟨P₁, hP₁, P₂, hP₂, h12⟩ := one_lt_card.1 (hP ▸ h1 : 1 < #(powersetCard a S))
  let R : Finset (Finset X) := ((powersetCard a S).erase P₁).erase P₂
  have hR : #R = (a + b).choose b - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨h12.symm, hP₂⟩), card_erase_of_mem hP₁, hP]
    omega
  have hRS : ∀ P ∈ R, P ∈ powersetCard a S := fun P h => mem_of_mem_erase (mem_of_mem_erase h)
  -- the first sequence contains `P₁` and the second the complement of `P₂` in the other positions
  let 𝒢 : Finset (Fin n → Option R) := {g | #{k | g k ≠ none} = t + 1}
  let A (g : 𝒢) (k : Fin n) : Finset X := (g.1 k).elim P₁ fun P => P
  let Q (g : 𝒢) (k : Fin n) : Finset X := (g.1 k).elim P₂ fun P => P
  have hA : ∀ g k, A g k ∈ powersetCard a S := by
    intro g k
    simp only [A]
    rcases g.1 k with _ | P
    · exact hP₁
    · exact hRS P P.2
  have hQ : ∀ g k, Q g k ∈ powersetCard a S := by
    intro g k
    simp only [Q]
    rcases g.1 k with _ | P
    · exact hP₂
    · exact hRS P P.2
  have hAQ : ∀ g g' k, A g k = Q g' k ↔ g.1 k = g'.1 k ∧ g.1 k ≠ none := by
    intro g g' k
    simp only [A, Q]
    rcases g.1 k with _ | P <;> rcases g'.1 k with _ | P'
    · simpa using h12
    · simpa using fun h => (mem_erase.1 (mem_of_mem_erase P'.2)).1 h.symm
    · simpa using (mem_erase.1 P.2).1
    · exact ⟨fun h => ⟨congrArg some (Subtype.ext h), Option.some_ne_none _⟩,
        fun h => congrArg Subtype.val (Option.some.inj h.1)⟩
  have hdist : ∀ g g', setDist (A g) (fun k => S \ Q g' k) =
      #{k | g.1 k = g'.1 k ∧ g.1 k ≠ none} := by
    intro g g'
    refine congrArg card (filter_congr fun k _ => ?_)
    rw [disjoint_sdiff_iff_eq (hA g k) (hQ g' k), hAQ]
  have hg : ∀ g : 𝒢, #{k | g.1 k ≠ none} = t + 1 := fun g => (mem_filter.1 g.2).2
  refine ⟨Fintype.card 𝒢, card_mem_setPairSizes (A := A) (B := fun g k => S \ Q g k)
    (fun g k => (mem_powersetCard.1 (hA g k)).2.le) (fun g k => ?_) fun g g' => ?_, ?_⟩
  · have h2 := mem_powersetCard.1 (hQ g k)
    rw [card_sdiff_of_subset h2.1]
    omega
  · rw [hdist]
    refine ⟨fun h2 => Subtype.ext (funext fun k => ?_), ?_⟩
    · have h3 : ({k | g.1 k = g'.1 k ∧ g.1 k ≠ none} : Finset (Fin n)) =
          ({k | g.1 k ≠ none} : Finset (Fin n)) :=
        eq_of_subset_of_card_le (monotone_filter_right _ fun k _ hk => hk.2) ((hg g).le.trans h2)
      have h4 : ({k | g.1 k = g'.1 k ∧ g.1 k ≠ none} : Finset (Fin n)) =
          ({k | g'.1 k ≠ none} : Finset (Fin n)) :=
        eq_of_subset_of_card_le (monotone_filter_right _ fun k _ hk => hk.1 ▸ hk.2)
          ((hg g').le.trans h2)
      by_cases hk : g.1 k = none
      · by_contra hne
        have h5 : k ∈ ({k | g'.1 k ≠ none} : Finset (Fin n)) :=
          mem_filter.2 ⟨mem_univ _, fun h => hne (hk.trans h.symm)⟩
        rw [← h4] at h5
        exact (mem_filter.1 h5).2.2 hk
      · have h5 : k ∈ ({k | g.1 k ≠ none} : Finset (Fin n)) := mem_filter.2 ⟨mem_univ _, hk⟩
        rw [← h3] at h5
        exact (mem_filter.1 h5).2.1
    · rintro rfl
      simpa using (hg g).ge
  · -- the number of sequences
    let V (T : Finset (Fin n)) : Finset (Fin n → Option R) :=
      Fintype.piFinset fun k => if k ∈ T then univ.erase none else {none}
    have hV : ∀ T, ∀ g ∈ V T, ({k | g k ≠ none} : Finset (Fin n)) = T := by
      intro T g hg
      ext k
      have h2 := Fintype.mem_piFinset.1 hg k
      by_cases hk : k ∈ T
      · rw [ite_eq_left hk] at h2
        simpa [hk] using h2
      · rw [ite_eq_right hk] at h2
        simpa [hk] using h2
    have h2 : #((powersetCard (t + 1) univ).sigma V) = n.choose (t + 1) * #R ^ (t + 1) := by
      rw [card_sigma, sum_const_nat (m := #R ^ (t + 1)), card_powersetCard, card_univ,
        Fintype.card_fin]
      intro T hT
      have h3 : ∀ k, #(if k ∈ T then (univ : Finset (Option R)).erase none else {none}) =
          if k ∈ T then #R else 1 := fun k => by split_ifs <;> simp
      simp only [V, Fintype.card_piFinset, h3]
      rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter,
        (mem_powersetCard.1 hT).2]
    rw [Fintype.card_coe, ← hR, ← h2]
    refine card_le_card_of_injOn (fun s => s.2) (fun s hs => ?_) fun s hs s' hs' h3 => ?_
    · have h3 := mem_sigma.1 (mem_coe.1 hs)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [hV _ _ h3.2, (mem_powersetCard.1 h3.1).2]
    · have h4 := hV _ _ (mem_sigma.1 (mem_coe.1 hs)).2
      have h5 := hV _ _ (mem_sigma.1 (mem_coe.1 hs')).2
      obtain ⟨T, g⟩ := s
      obtain ⟨T', g'⟩ := s'
      obtain rfl : g = g' := h3
      obtain rfl : T = T' := h4.symm.trans h5
      rfl

/-- **Proposition 4.8 of N. Alon, Z. Jin and B. Sudakov**, *The Helly number of Hamming balls and
related problems*, arXiv:2405.10275. For `|X| ≥ a + b` the number `f(n, t, a, b; X)` is at least
`C(n, t + 1) (C(a + b, b) - 2)^{t + 1}` and at most `C(n, t + 1) C(a + b, b)^{t + 1}`. -/
theorem exists_isGreatest_setPairSizes (n t : ℕ) (hX : ((a + b : ℕ) : ℕ∞) ≤ ENat.card X) :
    ∃ f, IsGreatest (setPairSizes X n t a b) f ∧
      n.choose (t + 1) * ((a + b).choose b - 2) ^ (t + 1) ≤ f ∧
        f ≤ n.choose (t + 1) * (a + b).choose b ^ (t + 1) := by
  obtain ⟨m, hm, hm'⟩ := exists_mem_setPairSizes (n := n) (t := t) hX
  have hbdd : BddAbove (setPairSizes X n t a b) :=
    ⟨_, fun _ h => le_choose_mul_choose_pow_of_mem_setPairSizes h⟩
  have h1 := Nat.sSup_mem ⟨m, hm⟩ hbdd
  exact ⟨_, ⟨h1, fun _ h => le_csSup hbdd h⟩, hm'.trans (le_csSup hbdd hm),
    le_choose_mul_choose_pow_of_mem_setPairSizes h1⟩

/-- The value `f(t + 1, t, a, b; X) = C(a + b, b)^{t + 1}` for `|X| ≥ a + b`, a theorem of
N. Alon. -/
theorem isGreatest_setPairSizes_succ (t : ℕ) (hX : ((a + b : ℕ) : ℕ∞) ≤ ENat.card X) :
    IsGreatest (setPairSizes X (t + 1) t a b) ((a + b).choose b ^ (t + 1)) := by
  classical
  refine ⟨?_, fun m hm => by simpa using le_choose_mul_choose_pow_of_mem_setPairSizes hm⟩
  obtain ⟨S, hS⟩ := exists_finset hX
  have h1 := card_mem_setPairSizes (ι := Fin (t + 1) → powersetCard a S) (n := t + 1) (t := t)
    (a := a) (b := b) (A := fun g k => (g k).1) (B := fun g k => S \ (g k).1)
    (fun g k => (mem_powersetCard.1 (g k).2).2.le) (fun g k => by
      have h2 := mem_powersetCard.1 (g k).2
      rw [card_sdiff_of_subset h2.1]
      omega) fun g g' => by
      have h2 : setDist (fun k => (g k).1) (fun k => S \ (g' k).1) = #{k | g k = g' k} :=
        congrArg card (filter_congr fun k _ => by
          rw [disjoint_sdiff_iff_eq (g k).2 (g' k).2, Subtype.ext_iff])
      rw [h2]
      constructor
      · intro h3
        have h4 : ({k | g k = g' k} : Finset (Fin (t + 1))) = univ :=
          eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using h3))
        refine funext fun k => ?_
        have h5 := mem_univ k
        rw [← h4] at h5
        exact (mem_filter.1 h5).2
      · rintro rfl
        simp
  rwa [Fintype.card_fun, Fintype.card_coe, card_powersetCard, hS, Fintype.card_fin,
    Nat.choose_symm_add] at h1

end Sequences

end TopComb.HammingBalls
