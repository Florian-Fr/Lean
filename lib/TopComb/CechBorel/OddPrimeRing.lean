module

public import TopComb.CechBorel.DualityClassification

/-!
# Graded rings of total dimension three and four

Let `V` be a graded algebra over a field with finite total dimension, whose classes of degree zero
are the constants. If the total dimension is three and a product of two homogeneous elements of
positive degree is not zero, then `V` is a truncated polynomial algebra `k[a]/(a³)`
(`isTruncatedPolynomial_two_of_mul_ne_zero`). If the total dimension is four and a product of three
homogeneous elements of positive degree is not zero, then `V` is `k[a]/(a⁴)`
(`isTruncatedPolynomial_three_of_mul_ne_zero`). These statements are used for the cohomology rings
of fixed point sets in Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.9.1
(p. 416).
-/

@[expose] public section

open Module Finset

namespace TopComb.OddPrime

section Components

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]

/-- An additive map that does not vanish at `x` does not vanish at a component of `x`. -/
theorem exists_apply_of_ne_zero {M : Type*} [AddCommMonoid M] (f : DirectSum ℕ V →+ M)
    {x : DirectSum ℕ V} (h : f x ≠ 0) : ∃ r, f (DirectSum.of V r (x r)) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  refine h ?_
  rw [← DirectSum.sum_support_of x, map_sum]
  exact Finset.sum_eq_zero fun r _ => hc r

/-- A nonzero element has a nonzero component. -/
theorem exists_apply_ne_zero {A : DirectSum ℕ V} (h : A ≠ 0) : ∃ i, A i ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (DFinsupp.ext hc)

variable [DirectSum.GRing V]

/-- **Components of products**: if the component of degree `d` of `x y` is not zero, then there are
components of `x` and `y` with total degree `d` and nonzero product. -/
theorem exists_mul_ne_zero_of_apply_ne_zero {x y : DirectSum ℕ V} {d : ℕ} (h : (x * y) d ≠ 0) :
    ∃ r s, r + s = d ∧ DirectSum.of V r (x r) * DirectSum.of V s (y s) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  refine h ?_
  rw [← DirectSum.sum_support_of x, ← DirectSum.sum_support_of y, Finset.sum_mul_sum,
    DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hrs : r + s = d
  · rw [hc r s hrs, DirectSum.zero_apply]
  · rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hrs)

/-- A nonzero product has a nonzero product of components. -/
theorem exists_mul_ne_zero {x y : DirectSum ℕ V} (h : x * y ≠ 0) :
    ∃ r s, DirectSum.of V r (x r) * DirectSum.of V s (y s) ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_apply_of_ne_zero (AddMonoidHom.mulRight y) h
  obtain ⟨s, hs⟩ := exists_apply_of_ne_zero (AddMonoidHom.mulLeft (DirectSum.of V r (x r))) hr
  exact ⟨r, s, hs⟩

/-- A nonzero product of three elements has a nonzero product of three components. -/
theorem exists_mul_mul_ne_zero {x y z : DirectSum ℕ V} (h : x * y * z ≠ 0) :
    ∃ r s t, DirectSum.of V r (x r) * DirectSum.of V s (y s) * DirectSum.of V t (z t) ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_apply_of_ne_zero
    ((AddMonoidHom.mulRight z).comp (AddMonoidHom.mulRight y)) h
  obtain ⟨s, hs⟩ := exists_apply_of_ne_zero
    ((AddMonoidHom.mulRight z).comp (AddMonoidHom.mulLeft (DirectSum.of V r (x r)))) hr
  obtain ⟨t, ht⟩ := exists_apply_of_ne_zero
    (AddMonoidHom.mulLeft (DirectSum.of V r (x r) * DirectSum.of V s (y s))) hs
  exact ⟨r, s, t, ht⟩

end Components

section Dimension

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {N : ℕ} (hN : ∀ i > N, Subsingleton (V i)) [∀ i, FiniteDimensional k (V i)]

include hN in
/-- The number of degrees with nonzero elements is at most the total dimension. -/
theorem card_le_sum_finrank (s : Finset ℕ) (h : ∀ i ∈ s, ∃ v : V i, v ≠ 0) :
    s.card ≤ ∑ i ∈ range (N + 1), finrank k (V i) := by
  have hs : s ⊆ range (N + 1) := fun i hi => by
    obtain ⟨v, hv⟩ := h i hi
    by_contra h'
    have := hN i (by simpa using h')
    exact hv (Subsingleton.elim _ _)
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨v, hv⟩ := h i hi
  exact finrank_pos_iff_exists_ne_zero.2 ⟨v, hv⟩

include hN in
/-- If there are as many degrees with nonzero elements as the total dimension, then the elements of
all other degrees vanish. -/
theorem mem_of_card_eq (s : Finset ℕ) (h : ∀ i ∈ s, ∃ v : V i, v ≠ 0)
    (hs : ∑ i ∈ range (N + 1), finrank k (V i) = s.card) {i : ℕ} {v : V i} (hv : v ≠ 0) :
    i ∈ s := by
  classical
  by_contra hi
  have := card_le_sum_finrank (k := k) hN (insert i s) fun j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · exact ⟨v, hv⟩
    · exact h j hj
  rw [card_insert_of_notMem hi] at this
  omega

include hN in
/-- If there are as many degrees with nonzero elements as the total dimension, then all elements of
one of these degrees are multiples of a nonzero element. -/
theorem exists_smul_eq_of_card_eq (s : Finset ℕ) (h : ∀ i ∈ s, ∃ v : V i, v ≠ 0)
    (hs : ∑ i ∈ range (N + 1), finrank k (V i) = s.card) {i : ℕ} {v : V i} (hv : v ≠ 0) (w : V i) :
    ∃ c : k, c • v = w := by
  have hi := mem_of_card_eq hN s h hs hv
  refine (finrank_eq_one_iff_of_ne_zero' v hv).1 ?_ w
  have hs' : s ⊆ range (N + 1) := fun i hi => by
    obtain ⟨v, hv⟩ := h i hi
    by_contra h'
    have := hN i (by simpa using h')
    exact hv (Subsingleton.elim _ _)
  have h₀ : ∀ i ∈ s, 1 ≤ finrank k (V i) := fun i hi => by
    obtain ⟨v, hv⟩ := h i hi
    exact finrank_pos_iff_exists_ne_zero.2 ⟨v, hv⟩
  refine le_antisymm (not_lt.1 fun h' => ?_) (h₀ i hi)
  have h₁ := sum_lt_sum h₀ ⟨i, hi, h'⟩
  have h₂ := sum_le_sum_of_subset (f := fun i => finrank k (V i)) hs'
  rw [← card_eq_sum_ones] at h₁
  omega

end Dimension

section Truncated

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [DirectSum.GRing V] [DirectSum.GAlgebra k V] {N : ℕ} (hN : ∀ i > N, Subsingleton (V i))
  [∀ i, FiniteDimensional k (V i)]

omit [∀ i, FiniteDimensional k (V i)] [DirectSum.GAlgebra k V] in
/-- Homogeneous elements with a nonzero product: the elements and the unit are not zero, and the
degree of the product carries a nonzero element. -/
theorem ne_zero_of_mul_ne_zero {i j : ℕ} {x : V i} {y : V j}
    (h : DirectSum.of V i x * DirectSum.of V j y ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ (∃ v : V 0, v ≠ 0) ∧ ∃ v : V (i + j), v ≠ 0 ∧
      DirectSum.of V i x * DirectSum.of V j y = DirectSum.of V (i + j) v := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, ⟨GradedMonoid.GOne.one, fun h0 => h ?_⟩,
    GradedMonoid.GMul.mul x y, fun h0 => h ?_, DirectSum.of_mul_of x y⟩
  · rw [h0, map_zero, zero_mul]
  · rw [h0, map_zero, mul_zero]
  · rw [← one_mul (DirectSum.of V i x)]
    have h1 : (1 : DirectSum ℕ V) = 0 := (congrArg (DirectSum.of V 0) h0).trans (map_zero _)
    rw [h1, zero_mul, zero_mul]
  · rw [DirectSum.of_mul_of]
    exact (congrArg _ h0).trans (map_zero _)

include hN in
/-- **Graded algebras of total dimension three** with a nonzero product of two homogeneous elements
of positive degrees are truncated polynomial algebras `k[x]/(x³)`; the two elements have the
same degree. -/
theorem isTruncatedPolynomial_two_of_mul_ne_zero
    (hs : ∑ i ∈ range (N + 1), finrank k (V i) = 3) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x : V i} {y : V j} (h : DirectSum.of V i x * DirectSum.of V j y ≠ 0) :
    j = i ∧ DirectSum.of V i x * DirectSum.of V i x ≠ 0 ∧ IsTruncatedPolynomial k V 2 i ∧
      (∀ {t : ℕ} {v : V t}, v ≠ 0 → t = 0 ∨ t = i ∨ t = i + i) ∧ ∀ w : V i, ∃ c : k, c • x = w := by
  classical
  obtain ⟨hx, hy, h0, v, hv, -⟩ := ne_zero_of_mul_ne_zero h
  have hS : ∀ t ∈ ({0, i, i + j} : Finset ℕ), ∃ v : V t, v ≠ 0 := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [h0, ⟨x, hx⟩, ⟨v, hv⟩]
  have hc : ({0, i, i + j} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  have hm : ∀ {t : ℕ} {v : V t}, v ≠ 0 → t = 0 ∨ t = i ∨ t = i + j := fun hv => by
    simpa only [mem_insert, mem_singleton] using mem_of_card_eq hN _ hS (hs.trans hc.symm) hv
  obtain rfl : j = i := by
    have := hm hy
    omega
  have hw := exists_smul_eq_of_card_eq hN _ hS (hs.trans hc.symm) hx
  obtain ⟨c, rfl⟩ := hw y
  have hxx : DirectSum.of V j x * DirectSum.of V j x ≠ 0 := fun h' => h (by
    have e : DirectSum.of V j (c • x) = c • DirectSum.of V j x :=
      map_smul (DirectSum.lof k ℕ V j) c x
    rw [e, mul_smul_comm, h', smul_zero])
  refine ⟨rfl, hxx, (isTruncatedPolynomial_iff hi).2 ⟨x, ?_⟩, hm, hw⟩
  exact bijective_of_homogeneous (k := k) (N := N) hN hs
    (eq_zero_of_sum_pow hi x (by rwa [pow_two]))

include hN in
/-- **Graded algebras of total dimension four** with a nonzero product of three homogeneous elements
of positive degrees are truncated polynomial algebras `k[x]/(x⁴)`; the three elements have the
same degree. -/
theorem isTruncatedPolynomial_three_of_mul_ne_zero
    (hs : ∑ i ∈ range (N + 1), finrank k (V i) = 4) {i j l : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hl : 1 ≤ l) {x : V i} {y : V j} {z : V l}
    (h : DirectSum.of V i x * DirectSum.of V j y * DirectSum.of V l z ≠ 0) :
    DirectSum.of V i x * DirectSum.of V i x ≠ 0 ∧ IsTruncatedPolynomial k V 3 i ∧
      (∀ {t : ℕ} {v : V t}, v ≠ 0 → t = 0 ∨ t = i ∨ t = i + i ∨ t = i + i + i) ∧
        ∀ w : V i, ∃ c : k, c • x = w := by
  classical
  have h₁ : DirectSum.of V i x * DirectSum.of V j y ≠ 0 := fun h' => h (by rw [h', zero_mul])
  have h₂ : DirectSum.of V j y * DirectSum.of V l z ≠ 0 := fun h' => h (by
    rw [mul_assoc, h', mul_zero])
  obtain ⟨hx, hy, h0, v, hv, e⟩ := ne_zero_of_mul_ne_zero h₁
  obtain ⟨-, hz, -, w, hw, -⟩ := ne_zero_of_mul_ne_zero h₂
  rw [e] at h
  obtain ⟨-, -, -, u, hu, -⟩ := ne_zero_of_mul_ne_zero h
  have hS : ∀ t ∈ ({0, i, i + j, i + j + l} : Finset ℕ), ∃ v : V t, v ≠ 0 := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [h0, ⟨x, hx⟩, ⟨v, hv⟩, ⟨u, hu⟩]
  have hc : ({0, i, i + j, i + j + l} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  have hm : ∀ {t : ℕ} {v : V t}, v ≠ 0 → t = 0 ∨ t = i ∨ t = i + j ∨ t = i + j + l := fun hv => by
    simpa only [mem_insert, mem_singleton] using mem_of_card_eq hN _ hS (hs.trans hc.symm) hv
  obtain rfl : j = i := by
    have := hm hy
    omega
  obtain rfl : l = j := by
    have := hm hw
    omega
  have hcx := exists_smul_eq_of_card_eq hN _ hS (hs.trans hc.symm) hx
  obtain ⟨c, rfl⟩ := hcx y
  obtain ⟨c', rfl⟩ := hcx z
  have e₁ : ∀ c : k, DirectSum.of V l (c • x) = c • DirectSum.of V l x := fun c =>
    map_smul (DirectSum.lof k ℕ V l) c x
  have hxx : DirectSum.of V l x ^ 3 ≠ 0 := fun h' => h (by
    rw [← e, e₁, e₁, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← pow_two, ← pow_succ, h',
      smul_zero, smul_zero])
  refine ⟨fun h' => hxx (by rw [pow_succ, pow_two, h', zero_mul]),
    (isTruncatedPolynomial_iff hi).2 ⟨x, ?_⟩, hm, hcx⟩
  exact bijective_of_homogeneous (k := k) (N := N) hN hs (eq_zero_of_sum_pow hi x hxx)

end Truncated

end TopComb.OddPrime
