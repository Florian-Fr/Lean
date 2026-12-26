module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The skew version of Bollobás's theorem on set pairs

Let `A i` and `B i`, for `i` in a finite linearly ordered set of `m` indices, be finite sets with
`|A i| = a` and `|B i| ≤ b`. If `A i` and `B i` are disjoint for every `i`, and `A i` and `B j` have
a common element for all `i < j`, then `m ≤ C(a + b, a)` (`TopComb.Leray.card_le_choose_of_skew`).
For the symmetric condition, for all `i ≠ j`, this is due to B. Bollobás; the skew version is due to
P. Frankl and to G. Kalai.

The proof assigns to `B j` a product of `b` linear forms in `a + 1` variables, the values of a
polynomial of degree `a` at points that represent the elements of `B j`, and to `A i` the polynomial
with roots at the elements of `A i`. The conditions show that the products are linearly independent,
and they lie in the space of homogeneous polynomials of degree `b` in `a + 1` variables, which has
dimension `C(a + b, a)`.

## References

* B. Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. 16 (1965), 447–452.
* P. Frankl, *An extremal problem for two families of sets*, European J. Combin. 3 (1982), 125–127.
* G. Kalai, *Intersection patterns of convex sets*, Israel J. Math. 48 (1984), 161–174.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Leray

/-- Products of `b` linear forms in `N` variables that are triangular with respect to evaluation at
given points are linearly independent; so there are at most as many of them as monomials of degree
`b` in `N` variables. -/
theorem card_le_choose_of_linearForms {K : Type*} [Field K] {I : Type*} [Fintype I] [LinearOrder I]
    {N b : ℕ} (c : I → Fin b → Fin N → K) (y : I → Fin N → K)
    (h1 : ∀ i k, ∑ l, c i k l * y i l ≠ 0) (h2 : ∀ i j, i < j → ∃ k, ∑ l, c j k l * y i l = 0) :
    Fintype.card I ≤ (N + b - 1).choose b := by
  classical
  let g : I → (Fin N → K) → K := fun j x => ∏ k, ∑ l, c j k l * x l
  let mon : Sym (Fin N) b → (Fin N → K) → K := fun s x => (s.1.map x).prod
  -- the products lie in the span of the monomials
  have hspan : ∀ j, g j ∈ Submodule.span K (Set.range mon) := by
    intro j
    have h3 : g j = ∑ φ : Fin b → Fin N, (∏ k, c j k (φ k)) •
        mon ⟨univ.val.map φ, by simp⟩ := by
      funext x
      simp only [g, mon, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Multiset.map_map]
      rfl
    rw [h3]
    exact Submodule.sum_mem _ fun φ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  -- they are linearly independent
  have hli : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    by_contra hne
    push Not at hne
    obtain ⟨i, hi, hmin⟩ := (univ.filter fun i => w i ≠ 0).exists_minimal
      (let ⟨i, hi⟩ := hne; ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩)
    have h3 := congrFun hw (y i)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact (mem_filter.1 hi).2 h4
      · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h4
        exact h1 i k hk
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have : w j = 0 := by
          by_contra hwj
          exact absurd (hmin (mem_filter.2 ⟨mem_univ j, hwj⟩) hlt.le) (not_le.2 hlt)
        rw [Pi.smul_apply, this, zero_smul]
      · obtain ⟨k, hk⟩ := h2 i j hgt
        have : g j (y i) = 0 := Finset.prod_eq_zero (mem_univ k) hk
        rw [Pi.smul_apply, this, smul_zero]
    · exact fun h => absurd (mem_univ i) h
  have hfin : FiniteDimensional K (Submodule.span K (Set.range mon)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range mon)
  calc Fintype.card I = Module.finrank K (Submodule.span K (Set.range g)) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank K (Submodule.span K (Set.range mon)) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hspan j))
    _ ≤ Fintype.card (Sym (Fin N) b) := finrank_range_le_card mon
    _ = (N + b - 1).choose b := by rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- **The skew version of Bollobás's theorem** (P. Frankl, *An extremal problem for two families of
sets* (1982), and G. Kalai, *Intersection patterns of convex sets* (1984)). Let `A i` be sets with
`a` elements and `B i` sets with at most `b` elements, for `i` in a finite linearly ordered set. If
`A i ∩ B i = ∅` for all `i` and `A i ∩ B j ≠ ∅` for all `i < j`, then there are at most `C(a + b,
a)` indices. -/
theorem card_le_choose_of_skew {V : Type*} {I : Type*} [Fintype I] [LinearOrder I]
    {A B : I → Finset V} {a b : ℕ} (hA : ∀ i, #(A i) = a) (hB : ∀ i, #(B i) ≤ b)
    (hdisj : ∀ i, Disjoint (A i) (B i)) (hskew : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) :
    Fintype.card I ≤ (a + b).choose a := by
  classical
  -- different rational numbers for the elements of the sets
  let U : Finset V := univ.biUnion fun i => A i ∪ B i
  have hAU : ∀ i, A i ⊆ U := fun i =>
    subset_union_left.trans (subset_biUnion_of_mem (fun i => A i ∪ B i) (mem_univ i))
  have hBU : ∀ i, B i ⊆ U := fun i =>
    subset_union_right.trans (subset_biUnion_of_mem (fun i => A i ∪ B i) (mem_univ i))
  let t : V → ℚ := fun x => if h : x ∈ U then ((U.equivFin ⟨x, h⟩ : ℕ) : ℚ) else 0
  have ht : ∀ x ∈ U, ∀ z ∈ U, t x = t z → x = z := by
    intro x hx z hz h
    simp only [t, hx, hz, dite_true, Nat.cast_inj] at h
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext h))
  -- the polynomial with roots at the elements of `A i`
  let P : I → Polynomial ℚ := fun i => ∏ z ∈ A i, (Polynomial.X - Polynomial.C (t z))
  have hdeg : ∀ i, (P i).natDegree = a := fun i => by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C _]
    simp [hA i]
  have hmon : ∀ i, (P i).Monic := fun i =>
    Polynomial.monic_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C _
  have heval : ∀ i, ∀ x ∈ U, (P i).eval (t x) = 0 ↔ x ∈ A i := by
    intro i x hx
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨z, hz, h⟩ => ht x hx z (hAU i hz) h ▸ hz, fun h => ⟨x, h, rfl⟩⟩
  -- the linear forms: evaluation at the elements of `B j`, and the leading coefficient
  let c : I → Fin b → Fin (a + 1) → ℚ := fun j k l =>
    if h : (k : ℕ) < #(B j) then t ((B j).equivFin.symm ⟨k, h⟩).1 ^ (l : ℕ)
    else if (l : ℕ) = a then 1 else 0
  let y : I → Fin (a + 1) → ℚ := fun i l => (P i).coeff l
  have hc : ∀ i j k, ∑ l, c j k l * y i l =
      if h : (k : ℕ) < #(B j) then (P i).eval (t ((B j).equivFin.symm ⟨k, h⟩).1) else 1 := by
    intro i j k
    by_cases h : (k : ℕ) < #(B j)
    · simp only [c, y, h, dite_true]
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · simp only [c, y, h, dite_false]
      rw [Finset.sum_eq_single (Fin.last a)]
      · rw [Fin.val_last, ite_eq_left rfl, one_mul, ← hdeg i]
        exact hmon i
      · intro l _ hl
        have hla : (l : ℕ) ≠ a := fun h => hl (Fin.ext h)
        rw [ite_eq_right hla, zero_mul]
      · exact fun h => absurd (mem_univ _) h
  have key := card_le_choose_of_linearForms c y (fun i k => ?_) fun i j hij => ?_
  · rwa [show a + 1 + b - 1 = a + b by omega, ← Nat.choose_symm_add] at key
  · rw [hc]
    split_ifs with h
    · have hx := ((B i).equivFin.symm ⟨k, h⟩).2
      rw [Ne, heval i _ (hBU i hx)]
      exact fun h' => disjoint_left.1 (hdisj i) h' hx
    · exact one_ne_zero
  · obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.1 (hskew i j hij)
    let k := (B j).equivFin ⟨x, hxB⟩
    refine ⟨⟨k, k.2.trans_le (hB j)⟩, ?_⟩
    rw [hc, dite_eq_left k.2]
    have : ((B j).equivFin.symm ⟨(k : ℕ), k.2⟩).1 = x := by
      rw [Fin.eta, Equiv.symm_apply_apply]
    rw [this]
    exact (heval i x (hBU j hxB)).2 hxA

end TopComb.Leray
