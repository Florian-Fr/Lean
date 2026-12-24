module

public import TopComb.CechBorel.OddPrimeRing

/-!
# Graded rings of total dimension four with two generators

Let `V` be a graded commutative algebra of total dimension four over a field of characteristic
different from two, with `V₀ = k`, that is spanned by `1, A, B, A B` for two elements whose
components have degrees at most `n` and `m` and of the parities of `n` and `m`. If `A²` lies in the
span of `1, A, B`, then `V` is the cohomology ring of a product of two spheres or a truncated
polynomial algebra `k[x]/(x⁴)` (`TopComb.OddPrime.connected_classification`). This is the algebraic
part of Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.9.1 (p. 416) for
connected fixed point sets.
-/

@[expose] public section

open Module Finset

namespace TopComb.OddPrime

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

section Independence

variable {N : ℕ} (hN : ∀ i > N, Subsingleton (V i)) [∀ i, FiniteDimensional k (V i)]

include hN in
/-- Spanning families of the right cardinality are independent. -/
theorem injective_of_surjective {ι : Type} [Fintype ι] {x : ι → DirectSum ℕ V}
    (hs : ∑ i ∈ range (N + 1), finrank k (V i) = Fintype.card ι)
    (h : Function.Surjective fun c : ι → k => ∑ j, c j • x j) :
    Function.Injective fun c : ι → k => ∑ j, c j • x j := by
  have hN' : ∀ i ≥ N + 1, Subsingleton (V i) := fun i hi => hN i hi
  have := finiteDimensional_of_bounded (k := k) hN'
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k)
    (f := Fintype.linearCombination k x) ?_).2 h
  rw [finrank_fintype_fun_eq_card, finrank_eq_sum_of_bounded (k := k) hN', hs]

end Independence

variable [DirectSum.GRing V] [DirectSum.GAlgebra k V]

/-- The spanning property of `1, A, B, A B`, with coefficients. -/
def SpannedByPair (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R] (A B : R) : Prop :=
  ∀ y : R, ∃ c₀ c₁ c₂ c₃ : k, y = c₀ • 1 + c₁ • A + c₂ • B + c₃ • (A * B)

/-- The independence of `1, A, B, A B`, with coefficients. -/
def IndependentPair (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R] (A B : R) : Prop :=
  ∀ c₀ c₁ c₂ c₃ : k, c₀ • 1 + c₁ • A + c₂ • B + c₃ • (A * B) = 0 →
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0

section Translate

variable {R : Type*} [Ring R] [Algebra k R] {A B : R}

theorem SpannedByPair.sub (h : SpannedByPair k A B) (c d : k) :
    SpannedByPair k (A - c • 1) (B - d • 1) := fun y => by
  obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := h y
  refine ⟨c₀ + c₁ * c + c₂ * d + c₃ * (c * d), c₁ + c₃ * d, c₂ + c₃ * c, c₃, ?_⟩
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem IndependentPair.sub (h : IndependentPair k A B) (c d : k) :
    IndependentPair k (A - c • 1) (B - d • 1) := fun c₀ c₁ c₂ c₃ e => by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h (c₀ - c₁ * c - c₂ * d + c₃ * (c * d)) (c₁ - c₃ * d) (c₂ - c₃ * c)
    c₃ (by
      rw [← e]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module)
  subst h₃
  simp only [zero_mul, sub_zero, add_zero] at h₀ h₁ h₂
  subst h₁ h₂
  simpa using h₀

end Translate

/-- **Spanning families** `1, A, B, A B` are independent if the total dimension is four. -/
theorem SpannedByPair.independent {N : ℕ} (hN : ∀ i > N, Subsingleton (V i))
    [∀ i, FiniteDimensional k (V i)] (hs : ∑ i ∈ range (N + 1), finrank k (V i) = 4)
    {A B : DirectSum ℕ V} (h : SpannedByPair k A B) :
    IndependentPair k A B := fun c₀ c₁ c₂ c₃ e => by
  have hi := injective_of_surjective hN (x := ![1, A, B, A * B]) hs fun y => by
    obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := h y
    exact ⟨![c₀, c₁, c₂, c₃], by simp [Fin.sum_univ_four]⟩
  have e' := hi (a₁ := ![c₀, c₁, c₂, c₃]) (a₂ := 0) (by simpa [Fin.sum_univ_four] using e)
  exact ⟨congrFun e' 0, congrFun e' 1, congrFun e' 2, congrFun e' 3⟩

section Sphere

/-- Elements `a`, `b` with `a² = b² = 0`, `b a = ε a b` and `a b ≠ 0`: the elements `1, a, b, a b`
are linearly independent. -/
theorem eq_zero_of_sum_sphere_product_sign {R : Type*} [Ring R] [Algebra k R] {a b : R}
    (ha : a * a = 0) (hb : b * b = 0) {ε : k} (hab : b * a = ε • (a * b)) (h : a * b ≠ 0)
    (c : Fin 4 → k) (hc : ∑ j, c j • (![1, a, b, a * b] : Fin 4 → R) j = 0) : c = 0 := by
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
  have h₁ : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have h₂ : a * b * a = 0 := by rw [mul_assoc, hab, mul_smul_comm, ← mul_assoc, ha, zero_mul,
    smul_zero]
  have h₃ : a * (a * b) = 0 := by rw [← mul_assoc, ha, zero_mul]
  have h₄ : b * (a * b) = 0 := by rw [← mul_assoc, hab, smul_mul_assoc, h₁, smul_zero]
  have h₅ : a * b * (a * b) = 0 := by rw [← mul_assoc, h₂, zero_mul]
  have e₀ : c 0 = 0 := by
    have := congrArg (· * (a * b)) hc
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, h₃, h₄, h₅, smul_zero,
      add_zero] at this
    exact (smul_eq_zero.1 this).resolve_right h
  have e₁ : c 1 = 0 := by
    have := congrArg (· * b) hc
    simp only [add_mul, smul_mul_assoc, zero_mul, hb, h₁, e₀, zero_smul, smul_zero,
      add_zero, zero_add] at this
    exact (smul_eq_zero.1 this).resolve_right h
  have e₂ : c 2 = 0 := by
    have := congrArg (a * ·) hc
    simp only [mul_add, mul_smul_comm, mul_zero, ha, h₃, e₀, zero_smul, smul_zero,
      add_zero, zero_add] at this
    exact (smul_eq_zero.1 this).resolve_right h
  rw [e₀, e₁, e₂, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hc
  have e₃ := (smul_eq_zero.1 hc).resolve_right h
  funext j
  fin_cases j <;> assumption

end Sphere

section Connected

variable {N : ℕ} (hN : ∀ i > N, Subsingleton (V i)) [∀ i, FiniteDimensional k (V i)]
  (hs : ∑ i ∈ range (N + 1), finrank k (V i) = 4)
  (hcomm : ∀ {i j : ℕ} (x : V i) (y : V j), DirectSum.of V i x * DirectSum.of V j y =
    (-1 : k) ^ (i * j) • (DirectSum.of V j y * DirectSum.of V i x)) (h2 : (2 : k) ≠ 0)

include hcomm h2 in
omit [∀ i, FiniteDimensional k (V i)] [DirectSum.GAlgebra k V] in
/-- Classes with nonzero square have even degree. -/
theorem even_of_mul_self_ne_zero {i : ℕ} {x : V i}
    (h : DirectSum.of V i x * DirectSum.of V i x ≠ 0) : Even i := by
  by_contra hi
  have h₁ := hcomm x x
  rw [((Nat.not_even_iff_odd.1 hi).mul (Nat.not_even_iff_odd.1 hi)).neg_one_pow, neg_smul,
    one_smul] at h₁
  have h₂ : (2 : k) • (DirectSum.of V i x * DirectSum.of V i x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h₁]
    exact neg_add_cancel _
  exact h ((smul_eq_zero.1 h₂).resolve_left h2)

include hN hs hcomm h2 in
/-- **Two homogeneous elements with `u² = 0` and `u v ≠ 0`** in an algebra of total dimension four
in which the products of three homogeneous elements of positive degree vanish: there is a multiple
`v'` of `v` up to `u` with `v'² = 0`, and `1, u, v', u v'` is a basis. -/
theorem exists_sphere_product_basis {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u : V i} {v : V j}
    (h3 : ∀ {r s t : ℕ} (x : V r) (y : V s) (z : V t), 1 ≤ r → 1 ≤ s → 1 ≤ t →
      DirectSum.of V r x * DirectSum.of V s y * DirectSum.of V t z = 0)
    (hu : DirectSum.of V i u * DirectSum.of V i u = 0)
    (huv : DirectSum.of V i u * DirectSum.of V j v ≠ 0) :
    ∃ v' : V j, DirectSum.of V j v' * DirectSum.of V j v' = 0 ∧
      Function.Bijective fun c : Fin 4 → k => ∑ l, c l • (![1, DirectSum.of V i u,
        DirectSum.of V j v', DirectSum.of V i u * DirectSum.of V j v'] :
          Fin 4 → DirectSum ℕ V) l := by
  classical
  suffices h : ∃ v' : V j, DirectSum.of V j v' * DirectSum.of V j v' = 0 ∧
      DirectSum.of V i u * DirectSum.of V j v' ≠ 0 by
    obtain ⟨v', hv, h⟩ := h
    exact ⟨v', hv, bijective_of_homogeneous (k := k) (N := N) hN hs
      (eq_zero_of_sum_sphere_product_sign hu hv (hcomm v' u) h)⟩
  by_cases hvv : DirectSum.of V j v * DirectSum.of V j v = 0
  · exact ⟨v, hvv, huv⟩
  obtain ⟨hu0, hv0, h0, w, hw, ew⟩ := ne_zero_of_mul_ne_zero huv
  obtain ⟨-, -, -, w', hw', ew'⟩ := ne_zero_of_mul_ne_zero hvv
  by_cases hij : i = j
  · -- equal degrees
    subst hij
    have hli : LinearIndependent k ![u, v] := by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h₁ : s • DirectSum.of V i u + t • DirectSum.of V i v = 0 := by
        have := congrArg (DirectSum.lof k ℕ V i) hst
        rw [map_add, map_smul, map_smul, map_zero] at this
        exact this
      have h₂ : t = 0 := by
        have := congrArg (DirectSum.of V i u * ·) h₁
        simp only [mul_add, mul_smul_comm, hu, smul_zero, zero_add, mul_zero] at this
        exact (smul_eq_zero.1 this).resolve_right huv
      rw [h₂, zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right hu0, h₂⟩
    have hr2 : 2 ≤ finrank k (V i) := by
      have := hli.fintype_card_le_finrank
      simpa using this
    have hr0 : 1 ≤ finrank k (V 0) := finrank_pos_iff_exists_ne_zero.2 h0
    have hw1 : finrank k (V (i + i)) = 1 := by
      have hle : ∀ t, (∃ v : V t, v ≠ 0) → t ∈ range (N + 1) := fun t ⟨v, hv⟩ => by
        by_contra h'
        have := hN t (by simpa using h')
        exact hv (Subsingleton.elim _ _)
      have hsub : ({0, i, i + i} : Finset ℕ) ⊆ range (N + 1) := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [hle _ h0, hle _ ⟨u, hu0⟩, hle _ ⟨w, hw⟩]
      have h₁ := (sum_le_sum_of_subset (f := fun t => finrank k (V t)) hsub).trans hs.le
      rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
        sum_insert (by simp only [mem_singleton]; omega), sum_singleton] at h₁
      have h₂ : 1 ≤ finrank k (V (i + i)) := finrank_pos_iff_exists_ne_zero.2 ⟨w, hw⟩
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' w hw).1 hw1 w'
    have e₁ : DirectSum.of V i v * DirectSum.of V i v =
        c • (DirectSum.of V i u * DirectSum.of V i v) := by
      rw [ew, ew', ← hc]
      exact map_smul (DirectSum.lof k ℕ V (i + i)) c w
    have e₂ : DirectSum.of V i v * DirectSum.of V i u =
        DirectSum.of V i u * DirectSum.of V i v := by
      rw [hcomm v u, ((even_of_mul_self_ne_zero hcomm h2 hvv).mul_left i).neg_one_pow, one_smul]
    have e₃ : DirectSum.of V i (v - (c / 2) • u) =
        DirectSum.of V i v - (c / 2) • DirectSum.of V i u := by
      rw [map_sub]
      exact congrArg _ (map_smul (DirectSum.lof k ℕ V i) (c / 2) u)
    have : NeZero (2 : k) := ⟨h2⟩
    refine ⟨v - (c / 2) • u, ?_, ?_⟩
    · rw [e₃]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hu, e₁, e₂, smul_zero]
      rw [sub_zero, sub_sub, ← add_smul, add_halves, sub_self]
    · rw [e₃, mul_sub, mul_smul_comm, hu, smul_zero, sub_zero]
      exact huv
  · -- different degrees
    exfalso
    have hS : ∀ t ∈ ({0, i, j, i + j} : Finset ℕ), ∃ v : V t, v ≠ 0 := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [h0, ⟨u, hu0⟩, ⟨v, hv0⟩, ⟨w, hw⟩]
    have hc : ({0, i, j, i + j} : Finset ℕ).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp only [mem_singleton]; omega
      · simp only [mem_insert, mem_singleton]; omega
      · simp only [mem_insert, mem_singleton]; omega
    have hm := mem_of_card_eq hN _ hS (hs.trans hc.symm) hw'
    simp only [mem_insert, mem_singleton] at hm
    obtain rfl : i = j + j := by omega
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_card_eq hN _ hS (hs.trans hc.symm) hw' u
    refine huv ?_
    have e₁ : DirectSum.of V (j + j) (c • w') = c • DirectSum.of V (j + j) w' :=
      map_smul (DirectSum.lof k ℕ V (j + j)) c w'
    rw [e₁, ← ew', smul_mul_assoc, h3 v v v hj hj hj, smul_zero]

include hN hs in
omit [DirectSum.GAlgebra k V] in
/-- A component `u` of an element `A` with `A² = 0` and `A₀ = 0` has square zero, if the total
dimension is four. -/
theorem component_mul_self_eq_zero {A : DirectSum ℕ V} (hA0 : A 0 = 0) (hA : A * A = 0) {i : ℕ}
    (hi : 1 ≤ i) : DirectSum.of V i (A i) * DirectSum.of V i (A i) = 0 := by
  classical
  by_contra h
  obtain ⟨hu, -, h0, v, hv, e⟩ := ne_zero_of_mul_ne_zero h
  let w : DirectSum ℕ V := A - DirectSum.of V i (A i)
  have hwi : w i = 0 := by
    rw [DirectSum.sub_apply, DirectSum.of_eq_same, sub_self]
  have hw0 : w 0 = 0 := by
    rw [DirectSum.sub_apply, hA0, DirectSum.of_eq_of_ne _ _ _ (by omega), sub_zero]
  have hof : ∀ r, DirectSum.of V r ((DirectSum.of V i (A i)) r) ≠ 0 → r = i := fun r hr => by
    by_contra hne
    exact hr (by rw [DirectSum.of_eq_of_ne _ _ _ hne, map_zero])
  have h₁ : (DirectSum.of V i (A i) * w) (i + i) = 0 := by
    by_contra h'
    obtain ⟨r, s, hrs, h''⟩ := exists_mul_ne_zero_of_apply_ne_zero h'
    obtain rfl : r = i := hof r (left_ne_zero_of_mul h'')
    obtain rfl : s = r := by omega
    exact right_ne_zero_of_mul h'' (by rw [hwi, map_zero])
  have h₂ : (w * DirectSum.of V i (A i)) (i + i) = 0 := by
    by_contra h'
    obtain ⟨r, s, hrs, h''⟩ := exists_mul_ne_zero_of_apply_ne_zero h'
    obtain rfl : s = i := hof s (right_ne_zero_of_mul h'')
    obtain rfl : r = s := by omega
    exact left_ne_zero_of_mul h'' (by rw [hwi, map_zero])
  have h₃ : (w * w) (i + i) = -v := by
    have e₁ : A = DirectSum.of V i (A i) + w := (add_sub_cancel _ _).symm
    have e₂ : (DirectSum.of V i (A i) + w) * (DirectSum.of V i (A i) + w) = 0 := by
      rw [← e₁, hA]
    rw [add_mul, mul_add, mul_add, e] at e₂
    have e₃ := congrArg (fun y : DirectSum ℕ V => y (i + i)) e₂
    rw [DirectSum.add_apply, DirectSum.add_apply, DirectSum.add_apply, h₁, h₂,
      DirectSum.of_eq_same, add_zero, zero_add, DirectSum.zero_apply] at e₃
    exact (neg_eq_of_add_eq_zero_right e₃).symm
  obtain ⟨r, s, hrs, h₄⟩ := exists_mul_ne_zero_of_apply_ne_zero
    (h₃.trans_ne (neg_ne_zero.2 hv))
  obtain ⟨hr, hs', -, -⟩ := ne_zero_of_mul_ne_zero h₄
  have hr0 : r ≠ 0 := by rintro rfl; exact hr hw0
  have hs0 : s ≠ 0 := by rintro rfl; exact hs' hw0
  have hri : r ≠ i := by rintro rfl; exact hr hwi
  have hsi : s ≠ i := by rintro rfl; exact hs' hwi
  have hS := card_le_sum_finrank (k := k) hN {0, r, s, i, i + i} fun t ht => by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [h0, ⟨_, hr⟩, ⟨_, hs'⟩, ⟨_, hu⟩, ⟨v, hv⟩]
  rw [hs, card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton] at hS
  omega

variable {n m : ℕ} {A B : DirectSum ℕ V} (hA : ∀ i, A i ≠ 0 → i ≤ n ∧ (Even i ↔ Even n))
  (hB : ∀ i, B i ≠ 0 → i ≤ m ∧ (Even i ↔ Even m))
  (hAn : 1 ≤ n → DirectSum.of V n (A n) * DirectSum.of V n (A n) = 0)

include hN hs hcomm h2 hA hB hAn in
/-- The classification for elements without components of degree zero. -/
theorem connected_classification_aux (hA0 : A 0 = 0) (hB0 : B 0 = 0) (hi : IndependentPair k A B)
    {c c' : k} (hAA : A * A = c • A + c' • B) :
    (∃ q r, 1 ≤ q ∧ q ≤ n ∧ (Even q ↔ Even n) ∧ 1 ≤ r ∧ r ≤ m ∧ (Even r ↔ Even m) ∧
      ∃ (a : V q) (b : V r), DirectSum.of V q a * DirectSum.of V q a = 0 ∧
        DirectSum.of V r b * DirectSum.of V r b = 0 ∧
        Function.Bijective fun c : Fin 4 → k => ∑ l, c l • (![1, DirectSum.of V q a,
          DirectSum.of V r b, DirectSum.of V q a * DirectSum.of V r b] :
            Fin 4 → DirectSum ℕ V) l) ∨
    ∃ q, 1 ≤ q ∧ q < n ∧ Even n ∧ Even m ∧ Even q ∧ IsTruncatedPolynomial k V 3 q := by
  have hAne : A ≠ 0 := fun h => one_ne_zero (hi 0 1 0 0 (by simp [h])).2.1
  have hBne : B ≠ 0 := fun h => one_ne_zero (hi 0 0 1 0 (by simp [h])).2.2.1
  have hABne : A * B ≠ 0 := fun h => one_ne_zero (hi 0 0 0 1 (by simp [h])).2.2.2
  by_cases h3 : ∀ {r s t : ℕ} (x : V r) (y : V s) (z : V t), 1 ≤ r → 1 ≤ s → 1 ≤ t →
      DirectSum.of V r x * DirectSum.of V s y * DirectSum.of V t z = 0
  · left
    have h3' : ∀ X Y Z : DirectSum ℕ V, X 0 = 0 → Y 0 = 0 → Z 0 = 0 → X * Y * Z = 0 := by
      intro X Y Z hX hY hZ
      by_contra h
      obtain ⟨r, s, t, h⟩ := exists_mul_mul_ne_zero h
      refine h (h3 _ _ _ ?_ ?_ ?_) <;> refine Nat.one_le_iff_ne_zero.2 ?_ <;> rintro rfl
      · exact h (by rw [hX, map_zero, zero_mul, zero_mul])
      · exact h (by rw [hY, map_zero, mul_zero, zero_mul])
      · exact h (by rw [hZ, map_zero, mul_zero])
    have hAA0 : A * A = 0 := by
      have h₁ := h3' A A A hA0 hA0 hA0
      rw [mul_assoc, hAA, mul_add, mul_smul_comm, mul_smul_comm, hAA] at h₁
      obtain ⟨-, h₂, -, h₃⟩ := hi 0 (c * c) (c * c') c' (by rw [← h₁]; module)
      rw [hAA, h₃, mul_self_eq_zero.1 h₂, zero_smul, zero_smul, zero_add]
    obtain ⟨i, j, hij⟩ := exists_mul_ne_zero hABne
    obtain ⟨hu, hv, -, -⟩ := ne_zero_of_mul_ne_zero hij
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact hu hA0)
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact hv hB0)
    have huu := component_mul_self_eq_zero hN hs hA0 hAA0 hi1
    obtain ⟨v', hv', hb⟩ := exists_sphere_product_basis hN hs hcomm h2 hi1 hj1 h3 huu hij
    exact ⟨i, j, hi1, (hA i hu).1, (hA i hu).2, hj1, (hB j hv).1, (hB j hv).2, _, v', huu, hv', hb⟩
  · right
    push Not at h3
    obtain ⟨q, s, t, x, y, z, hq, hs1, ht, hxyz⟩ := h3
    obtain ⟨hxx, hT, hdeg, hsm⟩ := isTruncatedPolynomial_three_of_mul_ne_zero hN hs hq hs1 ht hxyz
    have hqe := even_of_mul_self_ne_zero hcomm h2 hxx
    have heven : ∀ {t : ℕ} {v : V t}, v ≠ 0 → Even t := fun hv => by
      rcases hdeg hv with rfl | rfl | rfl | rfl
      exacts [Even.zero, hqe, hqe.add hqe, (hqe.add hqe).add hqe]
    obtain ⟨i, hi'⟩ := exists_apply_ne_zero hAne
    obtain ⟨j, hj'⟩ := exists_apply_ne_zero hBne
    have hi0 : i ≠ 0 := by rintro rfl; exact hi' hA0
    have hqi : q ≤ i := by
      have := hdeg hi'
      omega
    have hin := (hA i hi').1
    refine ⟨q, hq, lt_of_le_of_ne (hqi.trans hin) ?_, (hA i hi').2.1 (heven hi'),
      (hB j hj').2.1 (heven hj'), hqe, hT⟩
    rintro rfl
    obtain rfl : i = q := le_antisymm hin hqi
    obtain ⟨c, hc⟩ := hsm (A i)
    have h₁ := hAn hq
    have e₁ : DirectSum.of V i (A i) = c • DirectSum.of V i x := by
      rw [← hc]
      exact map_smul (DirectSum.lof k ℕ V i) c x
    rw [e₁, smul_mul_smul_comm] at h₁
    have h₂ := mul_self_eq_zero.1 ((smul_eq_zero.1 h₁).resolve_right hxx)
    exact hi' (by rw [← hc, h₂, zero_smul])

include hN hs hcomm h2 hA hB hAn in
/-- **Graded commutative algebras of total dimension four with `V₀ = k`** that are spanned by
`1, A, B, A B`, where the components of `A` and `B` have degrees at most `n` and `m` and of the
parities of `n` and `m`, the component of degree `n` of `A` has square zero for `n ≥ 1`, and `A²`
lies in the span of `1, A, B`: they have a basis `1, a, b, a b` with homogeneous `a`, `b` of
positive degrees `q ≤ n`, `r ≤ m` of the parities of `n`, `m` and `a² = b² = 0`, or `n`, `m` are
even and they are truncated polynomial algebras `k[x]/(x⁴)` with `x` of even degree less than
`n`. -/
theorem connected_classification (h0 : ∀ x : V 0, ∃ c : k, DirectSum.of V 0 x = c • 1)
    (hS : SpannedByPair k A B) {c₀ c c' : k} (hAA : A * A = c₀ • 1 + c • A + c' • B) :
    (∃ q r, 1 ≤ q ∧ q ≤ n ∧ (Even q ↔ Even n) ∧ 1 ≤ r ∧ r ≤ m ∧ (Even r ↔ Even m) ∧
      ∃ (a : V q) (b : V r), DirectSum.of V q a * DirectSum.of V q a = 0 ∧
        DirectSum.of V r b * DirectSum.of V r b = 0 ∧
        Function.Bijective fun c : Fin 4 → k => ∑ l, c l • (![1, DirectSum.of V q a,
          DirectSum.of V r b, DirectSum.of V q a * DirectSum.of V r b] :
            Fin 4 → DirectSum ℕ V) l) ∨
    ∃ q, 1 ≤ q ∧ q < n ∧ Even n ∧ Even m ∧ Even q ∧ IsTruncatedPolynomial k V 3 q := by
  obtain ⟨a, ha⟩ := h0 (A 0)
  obtain ⟨b, hb⟩ := h0 (B 0)
  have hz : ∀ (X : DirectSum ℕ V) (x : k), DirectSum.of V 0 (X 0) = x • 1 →
      (X - x • 1) 0 = 0 ∧ ∀ i ≠ 0, (X - x • 1) i = X i := fun X x hx => by
    rw [← hx]
    refine ⟨by rw [DirectSum.sub_apply, DirectSum.of_eq_same, sub_self], fun i hi => ?_⟩
    rw [DirectSum.sub_apply, DirectSum.of_eq_of_ne _ _ _ hi, sub_zero]
  obtain ⟨hA0, hA1⟩ := hz A a ha
  obtain ⟨hB0, hB1⟩ := hz B b hb
  have hind := (hS.independent hN hs).sub a b
  have hone : (1 : DirectSum ℕ V) 0 ≠ 0 := fun h => by
    have h₁ : (1 : DirectSum ℕ V) = 0 := by
      have e : (1 : DirectSum ℕ V) = DirectSum.of V 0 GradedMonoid.GOne.one := rfl
      rw [e] at h ⊢
      rw [DirectSum.of_eq_same] at h
      rw [h, map_zero]
    exact one_ne_zero (hind 1 0 0 0 (by simp [h₁])).1
  have e₁ : (A - a • 1) * (A - a • 1) = (c₀ + c * a + c' * b - a * a) • 1 +
      ((c - 2 * a) • (A - a • 1) + c' • (B - b • 1)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAA]
    module
  have e₂ : c₀ + c * a + c' * b - a * a = 0 := by
    have h₁ : ((A - a • 1) * (A - a • 1)) 0 = 0 := by
      by_contra h
      obtain ⟨r, s, hrs, h⟩ := exists_mul_ne_zero_of_apply_ne_zero h
      obtain rfl : r = 0 := by omega
      exact h (by rw [hA0, map_zero, zero_mul])
    have h₂ := congrArg (DirectSum.component k ℕ V 0) e₁
    simp only [map_add, map_smul] at h₂
    have e₃ : DirectSum.component k ℕ V 0 (A - a • 1) = 0 := hA0
    have e₄ : DirectSum.component k ℕ V 0 (B - b • 1) = 0 := hB0
    have e₅ : DirectSum.component k ℕ V 0 ((A - a • 1) * (A - a • 1)) = 0 := h₁
    rw [e₃, e₄, e₅, smul_zero, smul_zero, add_zero, add_zero] at h₂
    exact (smul_eq_zero.1 h₂.symm).resolve_right hone
  rw [e₂, zero_smul, zero_add] at e₁
  refine connected_classification_aux hN hs hcomm h2 (fun i hi => ?_) (fun i hi => ?_)
    (fun hn => ?_) hA0 hB0 hind e₁
  · have hi0 : i ≠ 0 := by rintro rfl; exact hi hA0
    exact hA i (by rwa [hA1 i hi0] at hi)
  · have hi0 : i ≠ 0 := by rintro rfl; exact hi hB0
    exact hB i (by rwa [hB1 i hi0] at hi)
  · rw [hA1 n (by omega)]
    exact hAn hn

end Connected

end TopComb.OddPrime
