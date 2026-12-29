module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting points by Boolean tests with small corners

Let `y x i ∈ {0, 1}` be the value of the test `i ∈ ι` at the point `x ∈ X`, and suppose that no two
points have the same values. The corner of an injective `k`-tuple `j` of tests with pattern `e` in a
set `W` of points consists of the `x ∈ W` with `y x (j i) = e i` for all `i`.

`TopComb.VCDimension.card_le_of_two_small_corners`: suppose that whenever `k` tests have all `2 ^ k`
corners nonempty in a set `W`, two of these corners have fewer than `B` points. Then `X` has at most
`2 B` times as many points as there are sets of fewer than `k` tests that have the value `1`
together at some point.

For `B = 1` the condition says that no `k` tests are shattered, and the bound is a form of the
Sauer–Shelah lemma up to the factor 2.

The proof is a dimension count. Let `L` be the space of functions `X → 𝔽₂` spanned by the products
of fewer than `k` tests. If `k` tests are shattered in `W`, then the sum of the indicators of two
small corners is a member of `L`, because the products of all `k` tests cancel. It is not zero on
`W`, so without its support, of fewer than `2 B` points, the restriction of `L` to `W` has a smaller
dimension. If no `k` tests are shattered in `W`, then every product of tests agrees on `W` with a
member of `L`, and the restriction of `L` to `W` consists of all functions.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1 (counting profiles).
-/

@[expose] public section

open Finset

namespace TopComb.VCDimension

variable {X ι : Type*} [DecidableEq ι] {k B : ℕ}

/-- The test `i` as a function with values in `𝔽₂`. -/
private def test (y : X → ι → Bool) (i : ι) : X → ZMod 2 := fun x => if y x i then 1 else 0

/-- The span of the products of fewer than `k` tests. -/
private def lowSpan (y : X → ι → Bool) (k : ℕ) : Submodule (ZMod 2) (X → ZMod 2) :=
  Submodule.span (ZMod 2) {f | ∃ M : Finset ι, #M < k ∧ f = ∏ i ∈ M, test y i}

omit [DecidableEq ι] in
private theorem prod_test_apply (y : X → ι → Bool) (M : Finset ι) (x : X) :
    (∏ i ∈ M, test y i) x = if ∀ i ∈ M, y x i = true then 1 else 0 := by
  rw [Finset.prod_apply]
  simp only [test]
  rw [prod_ite_zero]
  simp

/-- The product of the tests in `J` or their complements, according to `e`, that is, the indicator
of a corner. -/
private def corner (y : X → ι → Bool) (J : Finset ι) (e : ι → Bool) : X → ZMod 2 :=
  ∏ i ∈ J, (test y i + fun _ => if e i then 0 else 1)

omit [DecidableEq ι] in
private theorem corner_apply (y : X → ι → Bool) (J : Finset ι) (e : ι → Bool) (x : X) :
    corner y J e x = if ∀ i ∈ J, y x i = e i then 1 else 0 := by
  rw [corner, Finset.prod_apply]
  have h1 : ∀ i ∈ J, (test y i + fun _ => if e i then 0 else 1 : X → ZMod 2) x =
      if y x i = e i then 1 else 0 := fun i _ => by
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [Pi.add_apply, test]
    cases y x i <;> cases e i <;> simp [h2]
  rw [prod_congr rfl h1, prod_ite_zero]
  simp

/-- A corner is a combination of the products of the subsets of `J`. -/
private theorem corner_eq (y : X → ι → Bool) (J : Finset ι) (e : ι → Bool) :
    corner y J e = ∑ t ∈ J.powerset,
      (∏ i ∈ J \ t, (if e i then 0 else 1 : ZMod 2)) • ∏ i ∈ t, test y i := by
  rw [corner, prod_add]
  refine sum_congr rfl fun t _ => ?_
  ext x
  simp [Finset.prod_apply, mul_comm]

/-- A corner is the product of all tests in `J`, up to products of fewer tests. -/
private theorem corner_eq_add (y : X → ι → Bool) (J : Finset ι) (e : ι → Bool) :
    corner y J e = ∏ i ∈ J, test y i + ∑ t ∈ J.ssubsets,
      (∏ i ∈ J \ t, (if e i then 0 else 1 : ZMod 2)) • ∏ i ∈ t, test y i := by
  rw [corner_eq, ssubsets, ← add_sum_erase _ _ (mem_powerset_self J)]
  simp

/-- The sum of two corners of `k` tests is a combination of products of fewer tests. -/
private theorem corner_add_corner_mem (y : X → ι → Bool) {J : Finset ι} (hJ : #J = k)
    (e e' : ι → Bool) : corner y J e + corner y J e' ∈ lowSpan y k := by
  have h1 : ∀ e : ι → Bool, ∑ t ∈ J.ssubsets,
      (∏ i ∈ J \ t, (if e i then 0 else 1 : ZMod 2)) • ∏ i ∈ t, test y i ∈ lowSpan y k :=
    fun e => Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨t, hJ ▸ card_lt_card (mem_ssubsets.1 ht), rfl⟩)
  have h2 : ∏ i ∈ J, test y i + ∏ i ∈ J, test y i = 0 := by
    ext x
    exact CharTwo.add_self_eq_zero _
  rw [corner_eq_add, corner_eq_add, add_add_add_comm, h2, zero_add]
  exact Submodule.add_mem _ (h1 e) (h1 e')

/-- The restriction of functions to a subset `W`. -/
private def restr (W : Finset X) : (X → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val

/-- If no `k` tests are shattered in `W`, then all products of tests agree on `W` with
combinations of products of fewer than `k` tests. -/
private theorem restr_prod_mem (y : X → ι → Bool) (W : Finset X)
    (h : ∀ J : Finset ι, #J = k → ∃ e : ι → Bool, ∀ x ∈ W, ∃ i ∈ J, y x i ≠ e i) (M : Finset ι) :
    restr W (∏ i ∈ M, test y i) ∈ (lowSpan y k).map (restr W) := by
  induction M using Finset.strongInduction with
  | H M ih =>
    rcases lt_or_ge (#M) k with hM | hM
    · exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨M, hM, rfl⟩)
    obtain ⟨J, hJM, hJ⟩ := exists_subset_card_eq hM
    obtain ⟨e, he⟩ := h J hJ
    -- on `W` the corner `e` is empty, so the product of the tests in `J` has a smaller degree
    have h1 : restr W (∏ i ∈ M, test y i) = ∑ t ∈ J.ssubsets,
        (∏ i ∈ J \ t, (if e i then 0 else 1 : ZMod 2)) •
          restr W (∏ i ∈ t ∪ M \ J, test y i) := by
      have h2 : ∀ t ∈ J.ssubsets, ∏ i ∈ t ∪ M \ J, test y i =
          (∏ i ∈ t, test y i) * ∏ i ∈ M \ J, test y i := fun t ht =>
        prod_union (disjoint_of_subset_left (mem_ssubsets.1 ht).1 disjoint_sdiff)
      have h3 : restr W (corner y J e * ∏ i ∈ M \ J, test y i) = 0 := by
        ext x
        obtain ⟨i, hi, hie⟩ := he x x.2
        have h4 : corner y J e x = 0 := by
          rw [corner_apply, ite_eq_right fun h => hie (h i hi)]
        change corner y J e x * _ = 0
        rw [h4, zero_mul]
      rw [corner_eq_add, add_mul, mul_comm (∏ i ∈ J, test y i), prod_sdiff hJM, map_add,
        sum_mul, map_sum] at h3
      rw [eq_neg_of_add_eq_zero_left h3]
      have h5 : ∀ g : W → ZMod 2, -g = g := fun g => funext fun x => CharTwo.neg_eq (g x)
      rw [h5]
      refine sum_congr rfl fun t ht => ?_
      rw [h2 t ht, smul_mul_assoc, map_smul]
    rw [h1]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (ih _ ?_)
    have ht := mem_ssubsets.1 ht
    refine ⟨union_subset (ht.1.trans hJM) sdiff_subset, fun h2 => ?_⟩
    obtain ⟨i, hi, hit⟩ := exists_of_ssubset ht
    rcases mem_union.1 (h2 (hJM hi)) with h3 | h3
    · exact hit h3
    · exact (mem_sdiff.1 h3).2 hi

/-- If the tests separate the points and no `k` tests are shattered in `W`, then all functions on
`W` are restrictions of combinations of products of fewer than `k` tests. -/
private theorem map_restr_eq_top [Fintype ι] {y : X → ι → Bool} (hy : Function.Injective y)
    (W : Finset X)
    (h : ∀ J : Finset ι, #J = k → ∃ e : ι → Bool, ∀ x ∈ W, ∃ i ∈ J, y x i ≠ e i) :
    (lowSpan y k).map (restr W) = ⊤ := by
  classical
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : f = ∑ x : W, f x • restr W (corner y univ (y x)) := by
    ext z
    have h2 : ∀ x : W, restr W (corner y univ (y x)) z = if z = x then 1 else 0 := fun x => by
      change corner y univ (y x) z = _
      rw [corner_apply]
      congr 1
      simp only [mem_univ, true_imp_iff, eq_iff_iff]
      exact ⟨fun h => Subtype.ext (hy (funext h)), fun h i => by rw [h]⟩
    simp [Finset.sum_apply, h2]
  rw [h1]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  rw [corner_eq, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (restr_prod_mem y W h t)

/-- Without the support of a member of a space of functions that is not zero on `W`, the dimension
of the restriction to `W` is smaller. -/
private theorem finrank_map_restr_lt [Finite X] {L : Submodule (ZMod 2) (X → ZMod 2)}
    {W W' : Finset X} (hW : W' ⊆ W) {f : X → ZMod 2} (hf : f ∈ L) (hf' : ∀ x ∈ W', f x = 0) {x : X}
    (hx : x ∈ W) (hfx : f x ≠ 0) :
    Module.finrank (ZMod 2) (L.map (restr W')) < Module.finrank (ZMod 2) (L.map (restr W)) := by
  let ρ : (W → ZMod 2) →ₗ[ZMod 2] (W' → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun x => ⟨x, hW x.2⟩
  have h1 : L.map (restr W') = LinearMap.range (ρ.domRestrict (L.map (restr W))) := by
    rw [LinearMap.range_domRestrict, ← Submodule.map_comp]
    rfl
  rw [h1, ← LinearMap.finrank_range_add_finrank_ker (ρ.domRestrict (L.map (restr W)))]
  refine Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun h0 => hfx ?_)
  have h2 : (⟨restr W f, Submodule.mem_map_of_mem hf⟩ : L.map (restr W)) ∈
      LinearMap.ker (ρ.domRestrict (L.map (restr W))) := by
    rw [LinearMap.mem_ker]
    ext z
    exact hf' z z.2
  rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at h2
  exact congrFun (congrArg Subtype.val h2) ⟨x, hx⟩

open Classical in
/-- **The number of points that are separated by tests with small corners** (Section 5.1 of
arXiv:2612.30206). Suppose that the points of `X` have different tuples of values of the tests, and
that whenever `k` tests have all `2 ^ k` patterns on a subset `W`, two patterns occur at fewer than
`B` points of `W`. Then `X` has at most `2 B` times as many points as there are sets of fewer than
`k` tests that have the value `1` together at some point. -/
theorem card_le_of_two_small_corners [Fintype X] [Fintype ι] (hB : 1 ≤ B) (y : X → ι → Bool)
    (hy : Function.Injective y)
    (h : ∀ (W : Finset X) (j : Fin k ↪ ι), (∀ e : Fin k → Bool, ∃ x ∈ W, ∀ i, y x (j i) = e i) →
      ∃ e e' : Fin k → Bool, e ≠ e' ∧ #{x ∈ W | ∀ i, y x (j i) = e i} < B ∧
        #{x ∈ W | ∀ i, y x (j i) = e' i} < B) :
    Fintype.card X ≤ 2 * B * #{M : Finset ι | #M < k ∧ ∃ x, ∀ i ∈ M, y x i = true} := by
  -- the dimension of `L` is at most the number of products that are not zero
  have h1 : Module.finrank (ZMod 2) (lowSpan y k) ≤
      #{M : Finset ι | #M < k ∧ ∃ x, ∀ i ∈ M, y x i = true} := by
    have h2 : lowSpan y k ≤ Submodule.span (ZMod 2)
        (({M : Finset ι | #M < k ∧ ∃ x, ∀ i ∈ M, y x i = true} : Finset (Finset ι)).image
          fun M => ∏ i ∈ M, test y i : Finset (X → ZMod 2)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨M, hM, rfl⟩
      by_cases hx : ∃ x, ∀ i ∈ M, y x i = true
      · exact Submodule.subset_span (mem_coe.2 (mem_image_of_mem _
          (mem_filter.2 ⟨mem_univ _, hM, hx⟩)))
      · have h3 : ∏ i ∈ M, test y i = 0 := by
          ext x
          rw [prod_test_apply, ite_eq_right fun h => hx ⟨x, h⟩, Pi.zero_apply]
        rw [h3]
        exact Submodule.zero_mem _
    exact (Submodule.finrank_mono h2).trans ((finrank_span_finset_le_card _).trans card_image_le)
  -- for every set `W`, induction on the number of points
  have h2 : ∀ W : Finset X,
      #W ≤ 2 * B * Module.finrank (ZMod 2) ((lowSpan y k).map (restr W)) := by
    intro W
    induction W using Finset.strongInduction with
    | H W ih =>
      by_cases hJ : ∀ J : Finset ι, #J = k → ∃ e : ι → Bool, ∀ x ∈ W, ∃ i ∈ J, y x i ≠ e i
      · rw [map_restr_eq_top hy W hJ, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_coe]
        exact Nat.le_mul_of_pos_left _ (by omega)
      push Not at hJ
      obtain ⟨J, hJk, hJ⟩ := hJ
      -- the tests in `J`, as a tuple
      let σ : Fin k ≃ J := (J.equivFinOfCardEq hJk).symm
      let j : Fin k ↪ ι := σ.toEmbedding.trans (Function.Embedding.subtype _)
      let E : (Fin k → Bool) → ι → Bool := fun e i =>
        if hi : i ∈ J then e (σ.symm ⟨i, hi⟩) else true
      have hE : ∀ e x, (∀ i ∈ J, y x i = E e i) ↔ ∀ i, y x (j i) = e i := fun e x => by
        constructor
        · intro h3 i
          have h4 := h3 (j i) (σ i).2
          rw [h4]
          simp [E, j]
        · intro h3 i hi
          have h4 := h3 (σ.symm ⟨i, hi⟩)
          simp only [E, dite_eq_left hi, ← h4]
          simp [j]
      have hall : ∀ e : Fin k → Bool, ∃ x ∈ W, ∀ i, y x (j i) = e i := fun e => by
        obtain ⟨x, hx, hxe⟩ := hJ (E e)
        exact ⟨x, hx, (hE e x).1 hxe⟩
      obtain ⟨e, e', hee, he, he'⟩ := h W j hall
      set f := corner y J (E e) + corner y J (E e') with hf
      have hfx : ∀ x, f x = (if ∀ i, y x (j i) = e i then 1 else 0) +
          if ∀ i, y x (j i) = e' i then 1 else 0 := fun x => by
        rw [hf, Pi.add_apply, corner_apply, corner_apply]
        simp only [hE]
      set Z : Finset X := {x ∈ W | ∀ i, y x (j i) = e i} ∪ {x ∈ W | ∀ i, y x (j i) = e' i}
        with hZ
      have hZW : Z ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
      obtain ⟨x, hx, hxe⟩ := hall e
      have hxZ : x ∈ Z := mem_union_left _ (mem_filter.2 ⟨hx, hxe⟩)
      have hlt := finrank_map_restr_lt (L := lowSpan y k) (W' := W \ Z) sdiff_subset
        (corner_add_corner_mem y hJk (E e) (E e')) (fun z hz => by
          obtain ⟨hzW, hzZ⟩ := mem_sdiff.1 hz
          rw [hZ, mem_union, not_or, mem_filter, mem_filter, not_and, not_and] at hzZ
          rw [← hf, hfx, ite_eq_right (hzZ.1 hzW), ite_eq_right (hzZ.2 hzW), add_zero]) hx (by
          rw [← hf, hfx, ite_eq_left hxe, ite_eq_right fun h3 => hee (funext fun i => by
            rw [← hxe i, h3 i]), add_zero]
          exact one_ne_zero)
      have h3 := ih (W \ Z) (sdiff_ssubset hZW ⟨x, hxZ⟩)
      have h4 : #Z ≤ 2 * B := (card_union_le _ _).trans (by omega)
      have h5 : #W = #(W \ Z) + #Z := (card_sdiff_add_card_eq_card hZW).symm
      calc #W ≤ 2 * B * Module.finrank (ZMod 2) ((lowSpan y k).map (restr (W \ Z))) + 2 * B := by
            omega
        _ = 2 * B * (Module.finrank (ZMod 2) ((lowSpan y k).map (restr (W \ Z))) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hlt
  calc Fintype.card X = #(univ : Finset X) := rfl
    _ ≤ 2 * B * Module.finrank (ZMod 2) ((lowSpan y k).map (restr univ)) := h2 univ
    _ ≤ _ := Nat.mul_le_mul_left _ ((Submodule.finrank_map_le _ _).trans h1)

end TopComb.VCDimension
