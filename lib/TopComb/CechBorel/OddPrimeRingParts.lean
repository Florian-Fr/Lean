module

public import TopComb.CechBorel.OddPrimeRingFour

/-!
# Products of graded rings with two generators

Let the product `V' × V''` of two graded commutative algebras over a field of characteristic
different from two have the basis `1, A, B, A B`, where the components of `A` and `B` have degrees
at most `n` and `m` and of the parities of `n` and `m`.

* `TopComb.OddPrime.projective_part`: if `V'` has total dimension three and `V'' = k`, then
  `V' = k[x]/(x³)` with `x` of even degree less than `n`, and `n` and `m` are even;
* `TopComb.OddPrime.two_spheres`: if `V'` and `V''` are of total dimension two, with elements in
  degrees `0`, `q` and `0`, `r`, then `q` and `r` are restricted by `n` and `m`.

This is the algebraic part of Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.9.1 (p. 416) for fixed point sets that are not connected.
-/

@[expose] public section

open Module Finset

namespace TopComb.OddPrime

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [DirectSum.GRing V] [DirectSum.GAlgebra k V]

section Constants

omit [DirectSum.GAlgebra k V] in
/-- An element that differs from all constants has a nonzero component of positive degree, if the
elements of degree zero are constants. -/
theorem exists_pos_of_ne_constant (h0 : ∀ x : V 0, ∃ c : k, DirectSum.of V 0 x = c • 1)
    {A : DirectSum ℕ V} (h : ∀ c : k, A ≠ c • 1) : ∃ i, 1 ≤ i ∧ A i ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc'⟩ := h0 (A 0)
  refine h c (DFinsupp.ext fun i => ?_)
  rw [← hc']
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact (DirectSum.of_eq_same 0 (A 0)).symm
  · rw [hc i hi]
    exact (DirectSum.of_eq_of_ne _ _ _ hi.ne').symm

end Constants

section Projective

variable {N : ℕ} (hN : ∀ i > N, Subsingleton (V i)) [∀ i, FiniteDimensional k (V i)]
  (hs : ∑ i ∈ range (N + 1), finrank k (V i) = 3)
  (hcomm : ∀ {i j : ℕ} (x : V i) (y : V j), DirectSum.of V i x * DirectSum.of V j y =
    (-1 : k) ^ (i * j) • (DirectSum.of V j y * DirectSum.of V i x)) (h2 : (2 : k) ≠ 0)

include hN hs hcomm h2 in
/-- **Graded commutative algebras of total dimension three with `V₀ = k`** and elements `A`, `B`
such that `A, B, A B` are independent and `A²` is a combination of `A` and `B`: they are truncated
polynomial algebras `k[x]/(x³)` with `x` of even degree. -/
theorem projective_part (h0 : ∀ x : V 0, ∃ c : k, DirectSum.of V 0 x = c • 1) {n m : ℕ}
    {A B : DirectSum ℕ V} (hA : ∀ i, 1 ≤ i → A i ≠ 0 → i ≤ n ∧ (Even i ↔ Even n))
    (hB : ∀ i, 1 ≤ i → B i ≠ 0 → i ≤ m ∧ (Even i ↔ Even m))
    (hAn : 1 ≤ n → DirectSum.of V n (A n) * DirectSum.of V n (A n) = 0)
    (hi : ∀ c₁ c₂ c₃ : k, c₁ • A + c₂ • B + c₃ • (A * B) = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0)
    {l l' : k} (hAA : A * A = l • A + l' • B) :
    ∃ q, 1 ≤ q ∧ q < n ∧ Even n ∧ Even m ∧ Even q ∧ IsTruncatedPolynomial k V 2 q := by
  obtain ⟨c, hc⟩ := h0 (A 0)
  obtain ⟨d, hd⟩ := h0 (B 0)
  have hz : ∀ (X : DirectSum ℕ V) (x : k), DirectSum.of V 0 (X 0) = x • 1 →
      (X - x • 1) 0 = 0 := fun X x hx => by
    rw [← hx, DirectSum.sub_apply, DirectSum.of_eq_same, sub_self]
  -- a nonzero product of homogeneous elements of positive degree
  obtain ⟨q, s, x, y, hq, hs1, hxy⟩ : ∃ (q s : ℕ) (x : V q) (y : V s), 1 ≤ q ∧ 1 ≤ s ∧
      DirectSum.of V q x * DirectSum.of V s y ≠ 0 := by
    by_contra hall
    push Not at hall
    have h3 : ∀ X Y : DirectSum ℕ V, X 0 = 0 → Y 0 = 0 → X * Y = 0 := by
      intro X Y hX hY
      by_contra h
      obtain ⟨r, s, h⟩ := exists_mul_ne_zero h
      refine h (hall _ _ _ _ ?_ ?_) <;> refine Nat.one_le_iff_ne_zero.2 ?_ <;> rintro rfl
      · exact h (by rw [hX, map_zero, zero_mul])
      · exact h (by rw [hY, map_zero, mul_zero])
    have h₁ := h3 _ _ (hz A c hc) (hz A c hc)
    have h₂ := h3 _ _ (hz A c hc) (hz B d hd)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAA] at h₁ h₂
    have h₃ : (c * d) • (1 : DirectSum ℕ V) = c • B + d • A - A * B := by
      rw [← sub_eq_zero, ← h₂]
      module
    have h₄ : (c * c) • (1 : DirectSum ℕ V) = (2 * c - l) • A - l' • B := by
      rw [← sub_eq_zero, ← h₁]
      module
    have h₅ : (d * (2 * c - l) - c * d) • A + (-(d * l') - c * c) • B + c • (A * B) = 0 := by
      have h₆ : d • ((c * c) • (1 : DirectSum ℕ V)) = c • ((c * d) • 1) := by module
      rw [h₃, h₄, ← sub_eq_zero] at h₆
      rw [← h₆]
      module
    obtain ⟨-, -, h₇⟩ := hi _ _ _ h₅
    rw [h₇, zero_mul, zero_smul, zero_smul, zero_add] at h₃
    refine one_ne_zero (hi (-d) 0 1 ?_).2.2
    rw [zero_smul, add_zero, one_smul, neg_smul, ← neg_eq_zero]
    refine Eq.trans ?_ h₃.symm
    abel
  obtain ⟨rfl, hxx, hT, hdeg, hsm⟩ := isTruncatedPolynomial_two_of_mul_ne_zero hN hs hq hs1 hxy
  have hqe := even_of_mul_self_ne_zero hcomm h2 hxx
  have heven : ∀ {t : ℕ} {v : V t}, v ≠ 0 → Even t := fun hv => by
    rcases hdeg hv with rfl | rfl | rfl
    exacts [Even.zero, hqe, hqe.add hqe]
  obtain ⟨i, hi0, hi'⟩ := exists_pos_of_ne_constant h0 (A := A) fun a ha => by
    refine one_ne_zero (hi 0 (-a) 1 ?_).2.2
    rw [ha, smul_mul_assoc, one_mul]
    module
  obtain ⟨j, hj0, hj'⟩ := exists_pos_of_ne_constant h0 (A := B) fun b hb => by
    refine one_ne_zero (hi (-b) 0 1 ?_).2.2
    rw [hb, mul_smul_comm, mul_one]
    module
  have hqi : s ≤ i := by
    have := hdeg hi'
    omega
  have hin := (hA i hi0 hi').1
  refine ⟨s, hq, lt_of_le_of_ne (hqi.trans hin) ?_, (hA i hi0 hi').2.1 (heven hi'),
    (hB j hj0 hj').2.1 (heven hj'), hqe, hT⟩
  rintro rfl
  obtain rfl : i = s := le_antisymm hin hqi
  obtain ⟨c, hc⟩ := hsm (A i)
  have h₁ := hAn hq
  have e₁ : DirectSum.of V i (A i) = c • DirectSum.of V i x := by
    rw [← hc]
    exact map_smul (DirectSum.lof k ℕ V i) c x
  rw [e₁, smul_mul_smul_comm] at h₁
  have h₂ := mul_self_eq_zero.1 ((smul_eq_zero.1 h₁).resolve_right hxx)
  exact hi' (by rw [← hc, h₂, zero_smul])

end Projective

section Spheres

/-- The elements of a graded algebra are concentrated in the degrees `0` and `q`, with constants in
degree `0` for `q > 0` and a nonzero element in degree `q`. -/
structure IsSphereAlgebra (k : Type*) [Field k] (V : ℕ → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [DirectSum.GRing V] [DirectSum.GAlgebra k V] (q : ℕ) : Prop where
  degree : ∀ {t : ℕ} {v : V t}, v ≠ 0 → t = 0 ∨ t = q
  constant : 1 ≤ q → ∀ x : V 0, ∃ c : k, DirectSum.of V 0 x = c • 1
  exists_ne_zero : ∃ v : V q, v ≠ 0

variable {q : ℕ} (hV : IsSphereAlgebra k V q)

include hV in
/-- Products of elements of odd degrees vanish. -/
theorem IsSphereAlgebra.mul_eq_zero {X Y : DirectSum ℕ V} (hX : ∀ i, X i ≠ 0 → ¬Even i)
    (hY : ∀ i, Y i ≠ 0 → ¬Even i) : X * Y = 0 := by
  by_contra h
  obtain ⟨r, s, h⟩ := exists_mul_ne_zero h
  obtain ⟨hr, hs, -, v, hv, -⟩ := ne_zero_of_mul_ne_zero h
  have h₁ := hV.degree hr
  have h₂ := hV.degree hs
  have h₃ := hV.degree hv
  have h₄ := hX r hr
  have h₅ : r ≠ 0 := by rintro rfl; exact h₄ Even.zero
  have h₆ : s ≠ 0 := by rintro rfl; exact hY 0 hs Even.zero
  omega

include hV in
/-- One of two generators has a nonzero component of degree `q ≥ 1`. -/
theorem IsSphereAlgebra.apply_ne_zero {A B : DirectSum ℕ V} (h : SpannedByPair k A B) (hq : 1 ≤ q) :
    A q ≠ 0 ∨ B q ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨y, hy⟩ := hV.exists_ne_zero
  obtain ⟨c₀, c₁, c₂, c₃, e⟩ := h (DirectSum.of V q y)
  have hAB : (A * B) q = 0 := by
    by_contra h'
    obtain ⟨r, s, hrs, h'⟩ := exists_mul_ne_zero_of_apply_ne_zero h'
    obtain ⟨hr, hs, -, -⟩ := ne_zero_of_mul_ne_zero h'
    have hr' : r ≠ q := by rintro rfl; exact hr hc.1
    have hs' : s ≠ q := by rintro rfl; exact hs hc.2
    have h₁ := hV.degree hr
    have h₂ := hV.degree hs
    omega
  have e' := congrArg (DirectSum.component k ℕ V q) e
  simp only [map_add, map_smul] at e'
  have e₁ : DirectSum.component k ℕ V q (DirectSum.of V q y) = y := DirectSum.of_eq_same _ _
  have e₂ : DirectSum.component k ℕ V q A = 0 := hc.1
  have e₃ : DirectSum.component k ℕ V q B = 0 := hc.2
  have e₄ : DirectSum.component k ℕ V q (A * B) = 0 := hAB
  have e₅ : DirectSum.component k ℕ V q 1 = 0 :=
    DirectSum.of_eq_of_ne 0 q (GradedMonoid.GOne.one : V 0) (by omega)
  rw [e₁, e₂, e₃, e₄, e₅, smul_zero, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
    add_zero] at e'
  exact hy e'

include hV in
/-- Elements of odd degrees vanish if `q` is even. -/
theorem IsSphereAlgebra.eq_zero_of_even {X : DirectSum ℕ V} (hX : ∀ i, X i ≠ 0 → ¬Even i)
    (hq : Even q) : X = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := exists_apply_ne_zero h
  have h₁ := hX i hi
  rcases hV.degree hi with rfl | rfl
  exacts [h₁ Even.zero, h₁ hq]

include hV in
/-- Elements of even degrees are constants if `q` is odd. -/
theorem IsSphereAlgebra.exists_constant {X : DirectSum ℕ V} (hX : ∀ i, X i ≠ 0 → Even i)
    (hq : ¬Even q) : ∃ c : k, X = c • 1 := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact hq Even.zero)
  by_contra h
  push Not at h
  obtain ⟨i, hi, hi'⟩ := exists_pos_of_ne_constant (hV.constant hq1) h
  rcases hV.degree hi' with rfl | rfl
  · omega
  · exact hq (hX _ hi')

variable {V' : ℕ → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
  [DirectSum.GRing V'] [DirectSum.GAlgebra k V'] {r : ℕ} (hV' : IsSphereAlgebra k V' r)
  {n m : ℕ} {A B : DirectSum ℕ V} {A' B' : DirectSum ℕ V'}

include hV hV' in
/-- If `C'` has even degrees and `O` and `O'` have odd degrees and are not both zero, and `q` is
even, then `O = 0` and `C'` is constant. -/
theorem even_generator {O : DirectSum ℕ V} {C' O' : DirectSum ℕ V'}
    (hO : ∀ i, O i ≠ 0 → ¬Even i) (hC' : ∀ i, C' i ≠ 0 → Even i) (hO' : ∀ i, O' i ≠ 0 → ¬Even i)
    (h : O = 0 → O' = 0 → False) (hq : Even q) : O = 0 ∧ ∃ c : k, C' = c • 1 := by
  have h₁ := hV.eq_zero_of_even hO hq
  refine ⟨h₁, hV'.exists_constant hC' fun hr => h h₁ (hV'.eq_zero_of_even hO' hr)⟩

include hV hV' in
/-- **Two spheres**: let `V` and `V'` have elements in the degrees `0, q` and `0, r`, and let
`(A, A')` and `(B, B')` be generators of `V × V'` whose components have degrees at most `n ≤ m` and
of the parities of `n` and `m`. Then `n`, `m`, `q`, `r` are even and `q, r ≤ m`, or `n` is even,
`m`, `q`, `r` are odd and `q, r ≤ m`, or `m` is even, `n`, `q`, `r` are odd and `q, r ≤ n`. -/
theorem two_spheres (hnm : n ≤ m) (hA : ∀ i, A i ≠ 0 → i ≤ n ∧ (Even i ↔ Even n))
    (hB : ∀ i, B i ≠ 0 → i ≤ m ∧ (Even i ↔ Even m))
    (hA' : ∀ i, A' i ≠ 0 → i ≤ n ∧ (Even i ↔ Even n))
    (hB' : ∀ i, B' i ≠ 0 → i ≤ m ∧ (Even i ↔ Even m)) (hS : SpannedByPair k A B)
    (hS' : SpannedByPair k A' B')
    (hi : ∀ c₁ c₂ c₃ : k, c₁ • A + c₂ • B + c₃ • (A * B) = 0 →
      c₁ • A' + c₂ • B' + c₃ • (A' * B') = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0) :
    (Even n ∧ Even m ∧ Even q ∧ Even r ∧ q ≤ m ∧ r ≤ m) ∨
      (Even n ∧ Odd m ∧ Odd q ∧ Odd r ∧ q ≤ m ∧ r ≤ m) ∨
        (Odd n ∧ Even m ∧ Odd q ∧ Odd r ∧ q ≤ n ∧ r ≤ n) := by
  have hq0 : ¬Even q → 1 ≤ q := fun h =>
    Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact h Even.zero)
  have hr0 : ¬Even r → 1 ≤ r := fun h =>
    Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact h Even.zero)
  have hAne : A = 0 → A' = 0 → False := fun h h' =>
    one_ne_zero (hi 1 0 0 (by simp [h]) (by simp [h'])).1
  have hBne : B = 0 → B' = 0 → False := fun h h' =>
    one_ne_zero (hi 0 1 0 (by simp [h]) (by simp [h'])).2.1
  have hle : 1 ≤ q → q ≤ m := fun h => by
    rcases hV.apply_ne_zero hS h with h | h
    exacts [(hA q h).1.trans hnm, (hB q h).1]
  have hle' : 1 ≤ r → r ≤ m := fun h => by
    rcases hV'.apply_ne_zero hS' h with h | h
    exacts [(hA' r h).1.trans hnm, (hB' r h).1]
  by_cases hn : Even n <;> by_cases hm : Even m
  · refine Or.inl ⟨hn, hm, ?_, ?_, ?_, ?_⟩
    · by_contra hq
      rcases hV.apply_ne_zero hS (hq0 hq) with h | h
      exacts [hq ((hA q h).2.2 hn), hq ((hB q h).2.2 hm)]
    · by_contra hr
      rcases hV'.apply_ne_zero hS' (hr0 hr) with h | h
      exacts [hr ((hA' r h).2.2 hn), hr ((hB' r h).2.2 hm)]
    · rcases Nat.eq_zero_or_pos q with h | h
      exacts [h ▸ Nat.zero_le _, hle h]
    · rcases Nat.eq_zero_or_pos r with h | h
      exacts [h ▸ Nat.zero_le _, hle' h]
  · have h₁ : ¬Even q := fun hq => by
      obtain ⟨h₁, c, h₂⟩ := even_generator hV hV' (O := B) (C' := A') (O' := B')
        (fun i h h' => hm ((hB i h).2.1 h')) (fun i h => (hA' i h).2.2 hn)
        (fun i h h' => hm ((hB' i h).2.1 h')) hBne hq
      refine one_ne_zero (hi 0 (-c) 1 (by simp [h₁]) ?_).2.2
      rw [h₂, smul_mul_assoc, one_mul]
      module
    have h₂ : ¬Even r := fun hr => by
      obtain ⟨h₁, c, h₂⟩ := even_generator hV' hV (O := B') (C' := A) (O' := B)
        (fun i h h' => hm ((hB' i h).2.1 h')) (fun i h => (hA i h).2.2 hn)
        (fun i h h' => hm ((hB i h).2.1 h')) (fun h h' => hBne h' h) hr
      refine one_ne_zero (hi 0 (-c) 1 ?_ (by simp [h₁])).2.2
      rw [h₂, smul_mul_assoc, one_mul]
      module
    exact Or.inr (Or.inl ⟨hn, Nat.not_even_iff_odd.1 hm, Nat.not_even_iff_odd.1 h₁,
      Nat.not_even_iff_odd.1 h₂, hle (hq0 h₁), hle' (hr0 h₂)⟩)
  · have h₁ : ¬Even q := fun hq => by
      obtain ⟨h₁, c, h₂⟩ := even_generator hV hV' (O := A) (C' := B') (O' := A')
        (fun i h h' => hn ((hA i h).2.1 h')) (fun i h => (hB' i h).2.2 hm)
        (fun i h h' => hn ((hA' i h).2.1 h')) hAne hq
      refine one_ne_zero (hi (-c) 0 1 (by simp [h₁]) ?_).2.2
      rw [h₂, mul_smul_comm, mul_one]
      module
    have h₂ : ¬Even r := fun hr => by
      obtain ⟨h₁, c, h₂⟩ := even_generator hV' hV (O := A') (C' := B) (O' := A)
        (fun i h h' => hn ((hA' i h).2.1 h')) (fun i h => (hB i h).2.2 hm)
        (fun i h h' => hn ((hA i h).2.1 h')) (fun h h' => hAne h' h) hr
      refine one_ne_zero (hi (-c) 0 1 ?_ (by simp [h₁])).2.2
      rw [h₂, mul_smul_comm, mul_one]
      module
    refine Or.inr (Or.inr ⟨Nat.not_even_iff_odd.1 hn, hm, Nat.not_even_iff_odd.1 h₁,
      Nat.not_even_iff_odd.1 h₂, ?_, ?_⟩)
    · rcases hV.apply_ne_zero hS (hq0 h₁) with h | h
      exacts [(hA q h).1, absurd ((hB q h).2.2 hm) h₁]
    · rcases hV'.apply_ne_zero hS' (hr0 h₂) with h | h
      exacts [(hA' r h).1, absurd ((hB' r h).2.2 hm) h₂]
  · refine absurd (hi 0 0 1 ?_ ?_).2.2 one_ne_zero
    · rw [hV.mul_eq_zero (fun i h h' => hn ((hA i h).2.1 h')) fun i h h' => hm ((hB i h).2.1 h')]
      simp
    · rw [hV'.mul_eq_zero (fun i h h' => hn ((hA' i h).2.1 h'))
        fun i h h' => hm ((hB' i h).2.1 h')]
      simp

end Spheres

end TopComb.OddPrime
