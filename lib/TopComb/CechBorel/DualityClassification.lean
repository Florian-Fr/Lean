module

public import TopComb.CechBorel.DualityBases
public import TopComb.CechBorel.DualityPairs

/-!
# Poincaré duality spaces of small total rank

The mod 2 cohomology rings of connected Poincaré duality spaces `Y` of total rank at most four:

* total rank two: `Y` is a cohomology sphere (`Cech.exists_isModCohomologySphere`; this holds for
  every space that is not empty);
* total rank three: `Y` is a cohomology projective plane
  (`Cech.isCohomologyProjectiveSpace_of_finrank_three`);
* total rank four: `Y` is a cohomology product of two spheres, a cohomology projective 3-space or
  a cohomology connected sum of two projective planes (`Cech.classification_of_finrank_four`).

This is the last step in the proof of Theorem VII.8.1 of Bredon, *Introduction to Compact
Transformation Groups* (p. 410).
-/

@[expose] public section

noncomputable section

open Module Finset

universe u

namespace TopComb

section Dimensions

variable {h : ℕ → ℕ} {r : ℕ}

theorem exists_dimensions_three (h0 : h 0 = 1) (hr : ∀ i > r, h i = 0)
    (hsymm : ∀ i j, i + j = r → h i = h j) (hs : ∑ i ∈ range (r + 1), h i = 3) :
    ∃ q, 1 ≤ q ∧ r = 2 * q ∧
      ∀ i, h i = ((if i = 2 * q then 1 else 0) + if i = q then 1 else 0) +
        if i = 0 then 1 else 0 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [h0] at hs
  have hhr : h r = 1 := (hsymm 0 r (zero_add r)).symm.trans h0
  obtain ⟨h₁, e₁, hr₁, hs₁⟩ := exists_eq_add_ite (Nat.zero_le r) (by omega) hr hs
  have e₁r := e₁ r
  rw [ite_eq_right hr0] at e₁r
  obtain ⟨h₂, e₂, hr₂, hs₂⟩ := exists_eq_add_ite le_rfl (by omega) hr₁ hs₁
  obtain ⟨q, hq, e₃⟩ := exists_eq_ite_of_sum_eq_one hr₂ hs₂
  have e : ∀ i, h i = ((if i = q then 1 else 0) + if i = r then 1 else 0) +
      if i = 0 then 1 else 0 := fun i => by rw [e₁, e₂, e₃]
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := e 0
    simp only [ite_true] at this
    omega
  have hqr : q ≠ r := by
    rintro rfl
    have := e q
    simp only [ite_true] at this
    omega
  have h₃ := hsymm q (r - q) (by omega)
  have hq₁ := e q
  have hq₂ := e (r - q)
  rw [ite_eq_left rfl] at hq₁
  rw [ite_eq_right (by omega : r - q ≠ r), ite_eq_right (by omega : r - q ≠ 0)] at hq₂
  have h₄ : r - q = q := by
    by_contra hne
    rw [ite_eq_right hne] at hq₂
    omega
  obtain rfl : r = 2 * q := by omega
  exact ⟨q, by omega, rfl, fun i => by rw [e, Nat.add_comm (if i = q then 1 else 0)]⟩

theorem exists_dimensions_four (h0 : h 0 = 1) (hr : ∀ i > r, h i = 0)
    (hsymm : ∀ i j, i + j = r → h i = h j) (hs : ∑ i ∈ range (r + 1), h i = 4) :
    ∃ q q', 1 ≤ q ∧ q ≤ q' ∧ r = q + q' ∧
      ∀ i, h i = (((if i = q + q' then 1 else 0) + if i = q' then 1 else 0) +
        if i = q then 1 else 0) + if i = 0 then 1 else 0 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [h0] at hs
  have hhr : h r = 1 := (hsymm 0 r (zero_add r)).symm.trans h0
  obtain ⟨h₁, e₁, hr₁, hs₁⟩ := exists_eq_add_ite (Nat.zero_le r) (by omega) hr hs
  have e₁r := e₁ r
  rw [ite_eq_right hr0] at e₁r
  obtain ⟨h₂, e₂, hr₂, hs₂⟩ := exists_eq_add_ite le_rfl (by omega) hr₁ hs₁
  obtain ⟨q, hq, hne⟩ := exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ i ∈ range (r + 1), h₂ i ≠ 0)
  have hq' := mem_range.1 hq
  obtain ⟨h₃, e₃, hr₃, hs₃⟩ := exists_eq_add_ite (by omega : q ≤ r) hne hr₂ hs₂
  obtain ⟨q', hq'', e₄⟩ := exists_eq_ite_of_sum_eq_one hr₃ hs₃
  have e : ∀ i, h i = (((if i = q' then 1 else 0) + if i = q then 1 else 0) +
      if i = r then 1 else 0) + if i = 0 then 1 else 0 := fun i => by rw [e₁, e₂, e₃, e₄]
  have e₀ : ∀ i, i ≠ 0 → i ≠ r → h i = h₂ i := fun i hi hi' => by
    rw [e₁, e₂, ite_eq_right hi, ite_eq_right hi', add_zero, add_zero]
  have z₀ : h₂ 0 = 0 := by
    have := e₁ 0
    rw [ite_eq_left rfl, e₂] at this
    omega
  have zr : h₂ r = 0 := by
    have := e₂ r
    rw [ite_eq_left rfl] at this
    omega
  have hne' : h₂ q' ≠ 0 := by
    rw [e₃, e₄, ite_eq_left rfl]
    omega
  have hmem : ∀ i, h₂ i ≠ 0 → i = q ∨ i = q' := fun i hi => by
    by_contra hc
    push Not at hc
    rw [e₃, e₄, ite_eq_right hc.1, ite_eq_right hc.2] at hi
    exact hi rfl
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hne z₀
  have hq0' : q' ≠ 0 := by
    rintro rfl
    exact hne' z₀
  have hqr : q ≠ r := by
    rintro rfl
    exact hne zr
  have hqr' : q' ≠ r := by
    rintro rfl
    exact hne' zr
  have b₁ := hmem (r - q) (by
    rw [← e₀ _ (by omega) (by omega), ← hsymm q (r - q) (by omega), e₀ q hq0 hqr]
    exact hne)
  have b₂ := hmem (r - q') (by
    rw [← e₀ _ (by omega) (by omega), ← hsymm q' (r - q') (by omega), e₀ q' hq0' hqr']
    exact hne')
  obtain rfl : r = q + q' := by omega
  rcases le_total q q' with hle | hle
  · exact ⟨q, q', by omega, hle, rfl, fun i => by rw [e]; ring⟩
  · refine ⟨q', q, by omega, hle, add_comm _ _, fun i => ?_⟩
    rw [e, add_comm q' q]
    ring

end Dimensions

section Independent

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- In a ring with commuting elements `a`, `b` with `a² = b² = 0` and `a b ≠ 0` the elements
`1, a, b, a b` are linearly independent. -/
theorem eq_zero_of_sum_sphere_product {a b : A} (ha : a * a = 0) (hb : b * b = 0)
    (hab : a * b = b * a) (h : a * b ≠ 0) (c : Fin 4 → k)
    (hc : ∑ j, c j • (![1, a, b, a * b] : Fin 4 → A) j = 0) : c = 0 := by
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
  have h₁ : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have h₂ : a * b * a = 0 := by rw [mul_assoc, ← hab, ← mul_assoc, ha, zero_mul]
  have h₃ : a * b * (a * b) = 0 := by rw [← mul_assoc, h₂, zero_mul]
  have e₀ : c 0 = 0 := by
    have := congrArg (· * (a * b)) hc
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, ← mul_assoc, ha, ← hab, h₁, h₂,
      smul_zero, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_right h
  have e₁ : c 1 = 0 := by
    have := congrArg (· * b) hc
    simp only [add_mul, smul_mul_assoc, zero_mul, hb, h₁, e₀, zero_smul, smul_zero,
      add_zero, zero_add] at this
    exact (smul_eq_zero.1 this).resolve_right h
  have e₂ : c 2 = 0 := by
    have := congrArg (· * a) hc
    simp only [add_mul, smul_mul_assoc, zero_mul, ha, h₂, e₀, zero_smul, smul_zero,
      add_zero, zero_add, ← hab] at this
    exact (smul_eq_zero.1 this).resolve_right h
  rw [e₀, e₁, e₂, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hc
  have e₃ := (smul_eq_zero.1 hc).resolve_right h
  funext j
  fin_cases j <;> assumption

/-- In a ring with commuting elements `u`, `v` with `u v = 0`, `u² = −v² ≠ 0` and `u³ = 0` the
elements `1, u, v, u²` are linearly independent. -/
theorem eq_zero_of_sum_projective_sum {u v : A} (huv : u * v = 0) (hvu : v * u = 0)
    (h2 : u * u = -(v * v)) (h : u * u ≠ 0) (h3 : u * u * u = 0) (c : Fin 4 → k)
    (hc : ∑ j, c j • (![1, u, v, u * u] : Fin 4 → A) j = 0) : c = 0 := by
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
  have h₁ : u * u * v = 0 := by rw [mul_assoc, huv, mul_zero]
  have hv : v * v ≠ 0 := fun h' => h (by rw [h2, h', neg_zero])
  have e₀ : c 0 = 0 := by
    have := congrArg (· * (u * u)) hc
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, ← mul_assoc, h3, hvu,
      smul_zero, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_right h
  have e₁ : c 1 = 0 := by
    have := congrArg (· * u) hc
    simp only [add_mul, smul_mul_assoc, zero_mul, hvu, h3, e₀, zero_smul, smul_zero,
      add_zero, zero_add] at this
    exact (smul_eq_zero.1 this).resolve_right h
  have e₂ : c 2 = 0 := by
    have := congrArg (· * v) hc
    simp only [add_mul, smul_mul_assoc, zero_mul, huv, h₁, e₀, zero_smul, smul_zero,
      add_zero, zero_add] at this
    exact (smul_eq_zero.1 this).resolve_right hv
  rw [e₀, e₁, e₂, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at hc
  have e₃ := (smul_eq_zero.1 hc).resolve_right h
  funext j
  fin_cases j <;> assumption

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [DirectSum.GRing V]
  [DirectSum.GAlgebra k V]

omit [DirectSum.GAlgebra k V] in
/-- The powers `1, a, …, aʰ ≠ 0` of a class of positive degree are linearly independent. -/
theorem eq_zero_of_sum_pow {n h : ℕ} (hn : 1 ≤ n) (a : V n) (ha : DirectSum.of V n a ^ h ≠ 0)
    (c : Fin (h + 1) → k) (hc : ∑ j, c j • DirectSum.of V n a ^ (j : ℕ) = 0) : c = 0 := by
  funext j
  have h1 := degreePart_sum_pow (R := k) a hn c j
  rw [hc, map_zero, dite_eq_left j.2] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right fun h0 =>
    ha (pow_eq_zero_of_le (Nat.lt_succ_iff.1 j.2) h0)

end Independent

namespace Cech

variable {Y : Type u} [TopologicalSpace Y]

/-- **The mod 2 cohomology ring is commutative.** -/
theorem cohomologyRing_two_mul_comm (x y : CohomologyRing (ZMod 2) Y) : x * y = y * x := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, mul_add, hx, hx']
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, zero_mul]
    | add y y' hy hy' => rw [mul_add, add_mul, hy, hy']
    | of j y =>
      rw [of_mul_of_eq rfl, of_mul_of_eq (add_comm j i)]
      refine congrArg _ ((pairCup_comm rfl (add_comm j i) x y).trans ?_)
      rw [neg_one_eq_one_iff.2 (ZMod.ringChar_zmod_n 2), one_pow, one_smul]

/-- **Spaces of total rank two are cohomology spheres.** -/
theorem exists_isModCohomologySphere (p : ℕ) [Fact p.Prime] [Nonempty Y] {N : ℕ}
    (hfin : ∀ i, FiniteDimensional (ZMod p) (PairGroup (ZMod p) Y ∅ i))
    (hN : ∀ i > N, Subsingleton (PairGroup (ZMod p) Y ∅ i))
    (hs : ∑ i ∈ range (N + 1), finrank (ZMod p) (PairGroup (ZMod p) Y ∅ i) = 2) :
    ∃ q ≤ N, IsModCohomologySphere p Y q := by
  have h0 : finrank (ZMod p) (PairGroup (ZMod p) Y ∅ 0) ≠ 0 := fun h =>
    one_ne_zero_of_nonempty (k := ZMod p) (Y := Y)
      (@Subsingleton.elim _ (finrank_zero_iff.1 h) _ _)
  obtain ⟨h₁, e₁, hr₁, hs₁⟩ := exists_eq_add_ite (Nat.zero_le N) h0
    (fun i hi => by have := hN i hi; exact finrank_zero_of_subsingleton) hs
  obtain ⟨q, hq, e₂⟩ := exists_eq_ite_of_sum_eq_one hr₁ hs₁
  refine ⟨q, hq, fun i => (rankENat_eq_finrank (M := PairGroup (ZMod p) Y ∅ i)).trans ?_⟩
  rw [e₁ i, e₂ i, Nat.add_comm]

variable {r : ℕ} (hP : IsPoincareDualityPair (ZMod 2) Y ∅ r)
  (h0 : finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ 0) = 1)

include hP in
theorem IsPoincareDualityPair.of_exists_mul_ne_zero {i j : ℕ} (h : i + j = r)
    {x : PairGroup (ZMod 2) Y ∅ i} (hx : x ≠ 0) : ∃ y : PairGroup (ZMod 2) Y ∅ j,
      DirectSum.of (CohomologyGroup (ZMod 2) Y) i x *
        DirectSum.of (CohomologyGroup (ZMod 2) Y) j y ≠ 0 := by
  obtain ⟨j', h', y, hy⟩ := hP.exists_pairCup_ne_zero' hx
  obtain rfl : j = j' := by omega
  refine ⟨y, fun h0 => hy ?_⟩
  rw [of_mul_of_eq h] at h0
  exact DirectSum.of_injective _ (h0.trans (map_zero _).symm)

theorem of_mul_of_eq_zero {i j : ℕ} (h : Subsingleton (PairGroup (ZMod 2) Y ∅ (i + j)))
    (x : PairGroup (ZMod 2) Y ∅ i) (y : PairGroup (ZMod 2) Y ∅ j) :
    DirectSum.of (CohomologyGroup (ZMod 2) Y) i x *
      DirectSum.of (CohomologyGroup (ZMod 2) Y) j y = 0 := by
  rw [of_mul_of_eq rfl]
  exact (congrArg _ (Subsingleton.elim _ _)).trans (map_zero _)

include hP h0 in
/-- **Connected Poincaré duality spaces of total rank three** are cohomology projective planes. -/
theorem isCohomologyProjectiveSpace_of_finrank_three
    (hs : ∑ i ∈ range (r + 1), finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ i) = 3) :
    ∃ q, 1 ≤ q ∧ r = 2 * q ∧ IsCohomologyProjectiveSpace (ZMod 2) Y 2 q := by
  have := hP.finite
  obtain ⟨q, hq, rfl, e⟩ := exists_dimensions_three h0 (fun i hi => by
    have := hP.subsingleton i hi
    exact finrank_zero_of_subsingleton)
    (fun i j h => (hP.finite_relative_and_finrank_eq h).2) hs
  have hq1 : finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ q) = 1 := by
    rw [e q, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨x, hx, hx'⟩ := finrank_eq_one_iff'.1 hq1
  obtain ⟨y, hy⟩ := hP.of_exists_mul_ne_zero (by omega : q + q = 2 * q) hx
  obtain ⟨c, rfl⟩ := hx' y
  refine ⟨q, hq, rfl, (isTruncatedPolynomial_iff hq).2 ⟨x, ?_⟩⟩
  refine bijective_of_homogeneous (k := ZMod 2) (N := 2 * q) hP.subsingleton hs
    (eq_zero_of_sum_pow hq x fun h => hy ?_)
  have hsm : DirectSum.of (CohomologyGroup (ZMod 2) Y) q (c • x) =
      c • DirectSum.of (CohomologyGroup (ZMod 2) Y) q x :=
    map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) q) c x
  rw [hsm, mul_smul_comm, ← pow_two, h, smul_zero]

include hP h0 in
/-- **Connected Poincaré duality spaces of total rank four** have the cohomology ring of a product
of two spheres of positive dimensions, of a projective 3-space or of a connected sum of two
projective planes. -/
theorem classification_of_finrank_four
    (hs : ∑ i ∈ range (r + 1), finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ i) = 4) :
    ∃ q q', 1 ≤ q ∧ q ≤ q' ∧
      (∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ i) =
        (((if i = q + q' then 1 else 0) + if i = q' then 1 else 0) +
          if i = q then 1 else 0) + if i = 0 then 1 else 0) ∧
      (IsCohomologySphereProduct (ZMod 2) Y q q' ∨
        IsCohomologyProjectiveSpace (ZMod 2) Y 3 q ∨
        q = q' ∧ IsCohomologyProjectiveSum (ZMod 2) Y q) := by
  have hfin := hP.finite
  obtain ⟨q, q', hq, hqq, rfl, e⟩ := exists_dimensions_four h0 (fun i hi => by
    have := hP.subsingleton i hi
    exact finrank_zero_of_subsingleton)
    (fun i j h => (hP.finite_relative_and_finrank_eq h).2) hs
  refine ⟨q, q', hq, hqq, e, ?_⟩
  let o := fun i => DirectSum.of (CohomologyGroup (ZMod 2) Y) i
  have hcomm := cohomologyRing_two_mul_comm (Y := Y)
  have hq0 : finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ q) ≠ 0 := by
    rw [e q, ite_eq_left (rfl : q = q)]
    omega
  have hzero : ∀ i, i ≠ q + q' → i ≠ q' → i ≠ q → i ≠ 0 →
      Subsingleton (PairGroup (ZMod 2) Y ∅ i) := fun i h₁ h₂ h₃ h₄ => by
    refine finrank_zero_iff (R := ZMod 2) (M := PairGroup (ZMod 2) Y ∅ i) |>.1 ?_
    rw [e i, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]
  -- products of two spheres
  have hprod : ∀ (x : PairGroup (ZMod 2) Y ∅ q) (y : PairGroup (ZMod 2) Y ∅ q'),
      o q x * o q x = 0 → o q' y * o q' y = 0 → o q x * o q' y ≠ 0 →
      IsCohomologySphereProduct (ZMod 2) Y q q' := fun x y hx hy hxy => by
    refine ⟨x, y, bijective_of_homogeneous (k := ZMod 2) (N := q + q') hP.subsingleton hs
      (eq_zero_of_sum_sphere_product hx hy (hcomm _ _) hxy), ?_, ?_⟩
    · rw [ite_eq_right (by omega)]
      exact hx
    · rw [ite_eq_right (by omega)]
      exact hy
  rcases hqq.lt_or_eq with hlt | rfl
  · -- different degrees
    have hq1 : finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ q') = 1 := by
      rw [e q', ite_eq_left (rfl : q' = q'), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have := nontrivial_of_finrank_pos (R := ZMod 2) (Nat.pos_of_ne_zero hq0)
    obtain ⟨x, hx⟩ := exists_ne (0 : PairGroup (ZMod 2) Y ∅ q)
    obtain ⟨y, hy⟩ := hP.of_exists_mul_ne_zero rfl hx
    by_cases hxx : o q x * o q x = 0
    · exact Or.inl (hprod x y hxx
        (of_mul_of_eq_zero (hP.subsingleton _ (by omega)) y y) hy)
    · right; left
      obtain rfl : q' = q + q := by
        by_contra hne
        exact hxx (of_mul_of_eq_zero (hzero _ (by omega) (fun h => hne h.symm) (by omega)
          (by omega)) x x)
      have hxx' : (ringCup (rfl : q + q = q + q) x x : PairGroup (ZMod 2) Y ∅ (q + q)) ≠ 0 :=
        fun h => hxx ((of_mul_of_eq rfl x x).trans ((congrArg _ h).trans (map_zero _)))
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hxx').1 hq1 y
      refine (isTruncatedPolynomial_iff hq).2 ⟨x, ?_⟩
      refine bijective_of_homogeneous (k := ZMod 2) (N := q + (q + q)) hP.subsingleton hs
        (eq_zero_of_sum_pow hq x fun h => hy ?_)
      have hsm : DirectSum.of (CohomologyGroup (ZMod 2) Y) (q + q) (c • ringCup rfl x x) =
          c • (o q x * o q x) :=
        (map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) (q + q)) c _).trans
          (congrArg _ (of_mul_of_eq rfl x x).symm)
      rw [hsm, mul_smul_comm]
      have h' : o q x * (o q x * o q x) = 0 := by
        rw [← mul_assoc, ← pow_two, ← pow_succ]
        exact h
      rw [h', smul_zero]
  · -- equal degrees
    have hq2 : finrank (ZMod 2) (PairGroup (ZMod 2) Y ∅ q) = 2 := by
      rw [e q, ite_eq_left (rfl : q = q), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have := nontrivial_of_finrank_pos (R := ZMod 2) (Nat.pos_of_ne_zero hq0)
    by_cases hall : ∀ x : PairGroup (ZMod 2) Y ∅ q, o q x * o q x = 0
    · obtain ⟨x, hx⟩ := exists_ne (0 : PairGroup (ZMod 2) Y ∅ q)
      obtain ⟨y, hy⟩ := hP.of_exists_mul_ne_zero rfl hx
      exact Or.inl (hprod x y (hall x) (hall y) hy)
    · right; right
      push Not at hall
      obtain ⟨u, hu⟩ := hall
      have htop := hP.finrank_top
      have := hP.finite_top
      let f : PairGroup (ZMod 2) Y ∅ q →ₗ[ZMod 2] PairGroup (ZMod 2) Y ∅ (q + q) :=
        pairCup rfl u
      have hf : 0 < finrank (ZMod 2) (LinearMap.ker f) := by
        have h₁ := f.finrank_range_add_finrank_ker
        have h₂ := Submodule.finrank_le (LinearMap.range f)
        omega
      have := nontrivial_of_finrank_pos hf
      obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LinearMap.ker f)
      have hv0 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
      have huv : o q u * o q v = 0 := (of_mul_of_eq rfl u v).trans
        ((congrArg _ (LinearMap.mem_ker.1 hv)).trans (map_zero _))
      have hvu : o q v * o q u = 0 := (hcomm _ _).trans huv
      -- `u` and `v` span the group of degree `q`
      have hli : LinearIndependent (ZMod 2) ![u, v] := by
        refine LinearIndependent.pair_iff.2 fun s t hst => ?_
        have h₁ : s • o q u + t • o q v = 0 := by
          have := congrArg (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) q) hst
          rw [map_add, map_smul, map_smul, map_zero] at this
          exact this
        have h₂ : s = 0 := by
          have := congrArg (· * o q u) h₁
          simp only [add_mul, smul_mul_assoc, hvu, smul_zero, add_zero, zero_mul] at this
          exact (smul_eq_zero.1 this).resolve_right hu
        rw [h₂, zero_smul, zero_add] at hst
        exact ⟨h₂, (smul_eq_zero.1 hst).resolve_right hv0⟩
      have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [hq2, Fintype.card_fin])
      have hvv : o q v * o q v ≠ 0 := fun h => by
        obtain ⟨w, hw⟩ := hP.of_exists_mul_ne_zero rfl hv0
        have hw' : w ∈ Submodule.span (ZMod 2) (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
        rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
          Set.singleton_union, Submodule.mem_span_pair] at hw'
        obtain ⟨s, t, rfl⟩ := hw'
        refine hw ?_
        have h₁ : o q (s • u + t • v) = s • o q u + t • o q v :=
          (map_add (o q) _ _).trans (congrArg₂ (· + ·)
            (map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) q) s u)
            (map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) q) t v))
        refine (congrArg (o q v * ·) h₁).trans ?_
        rw [mul_add, mul_smul_comm, mul_smul_comm, hvu, h, smul_zero, smul_zero, add_zero]
      have h2 : o q u * o q u = -(o q v * o q v) := by
        have h₁ : (ringCup (rfl : q + q = q + q) u u : PairGroup (ZMod 2) Y ∅ (q + q)) ≠ 0 :=
          fun h => hu ((of_mul_of_eq rfl u u).trans ((congrArg _ h).trans (map_zero _)))
        have h₂ : (ringCup (rfl : q + q = q + q) v v : PairGroup (ZMod 2) Y ∅ (q + q)) ≠ 0 :=
          fun h => hvv ((of_mul_of_eq rfl v v).trans ((congrArg _ h).trans (map_zero _)))
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h₂).1 htop (ringCup rfl u u)
        have hc1 : c = -1 := by
          have : c ≠ 0 := by
            rintro rfl
            exact h₁ (hc.symm.trans (zero_smul _ _))
          exact (by decide : ∀ c : ZMod 2, c ≠ 0 → c = -1) c this
        have h₃ : o q u * o q u = c • (o q v * o q v) := by
          refine (of_mul_of_eq rfl u u).trans ((congrArg _ hc.symm).trans ?_)
          exact (map_smul (DirectSum.lof (ZMod 2) ℕ (CohomologyGroup (ZMod 2) Y) (q + q)) c _).trans
            (congrArg _ (of_mul_of_eq rfl v v).symm)
        rw [h₃, hc1, neg_smul, one_smul]
      have h3 : o q u * o q u * o q u = 0 := by
        have h₁ : o q u * o q u = o (q + q) (ringCup rfl u u) := of_mul_of_eq rfl u u
        rw [h₁]
        exact of_mul_of_eq_zero (hP.subsingleton _ (by omega)) _ _
      exact ⟨rfl, u, v, bijective_of_homogeneous (k := ZMod 2) (N := q + q) hP.subsingleton hs
        (eq_zero_of_sum_projective_sum huv hvu h2 hu h3), huv, h2⟩

end Cech

end TopComb
