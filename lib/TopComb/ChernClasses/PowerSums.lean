module

public import TopComb.ChernClasses.Whitney
public import TopComb.ChernClasses.Twist
public import TopComb.ChernClasses.Complexification
public import TopComb.CircleSigns.PowerSums
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Power sums of complex vector bundles

The power sum `s_k(E) ∈ H^{2k}(X; K)` of a complex vector bundle is the power sum of its Chern
polynomial `C_E(T) = T^r + c_1 T^{r-1} + ⋯ + c_r`, an integral polynomial in the Chern classes. If
`E` is a sum of line bundles with first Chern classes `a_i`, then `s_k(E) = ∑ a_i^k`.

* `CircleSigns.powerSum_eq_newton`: **Newton's identity** for the power sums of a monic polynomial;
* `HasRank.evenPowerSum`, `HasRank.powerSum`: the power sums of a bundle, in the even cohomology and
  in `H^{2k}(X; K)`; `HasRank.evenClass_powerSum`: the power sum is homogeneous;
* `HasRank.evenPowerSum_sum`, `HasRank.powerSum_sum`: **additivity**;
* `FiberMap.powerSum_eq`: naturality;
* `Twisting.evenPowerSum_eq`: **the tensor product with a line bundle**,
  `s_k(E ⊗ L) = ∑ binom(k, i) s_i(E) c_1(L)^{k-i}`;
* `Conjugation.powerSum_eq`: `s_k(conj E) = (-1)^k s_k(E)`;
* `ProjectionBundle.HasRank.powerSum_complexify_eq_zero`: **the odd power sums of a complexification
  vanish** if two is invertible in the coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Polynomial

namespace TopComb

/-! ### Newton's identity -/

namespace CircleSigns

universe u

variable {A : Type u} [CommRing A]

/-- The coefficient `c_i` of `P = T^n + c_1 T^{n-1} + ⋯ + c_n`, zero for `i > n`. -/
def lowerCoeff (P : A[X]) (i : ℕ) : A := if i ≤ P.natDegree then P.coeff (P.natDegree - i) else 0

theorem _root_.Multiset.sum_pow_eq_newton (s : Multiset A) {k : ℕ} (hk : 0 < k) :
    (s.map (· ^ k)).sum = (-1) ^ (k + 1) * k * s.esymm k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum := by
  obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → A), s = Finset.univ.val.map f := by
    induction s using Quotient.inductionOn with
    | h l => exact ⟨l.length, l.get, by simp [Fin.univ_val_map]⟩
  have h := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℤ k hk)
  have hp (j : ℕ) : MvPolynomial.aeval f (MvPolynomial.psum (Fin n) ℤ j) =
      ((Finset.univ.val.map f).map (· ^ j)).sum := by
    rw [MvPolynomial.psum, map_sum, Multiset.map_map]
    simp only [map_pow, MvPolynomial.aeval_X]
    rfl
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, hp,
    MvPolynomial.aeval_esymm_eq_multiset_esymm] using h

/-- **Newton's identity**: for `k > 0`,
`s_k = (-1)^{k+1} k c_k - ∑_{0 < i < k} (-1)^i c_i s_{k-i}`. -/
theorem powerSum_eq_newton {P : A[X]} (hP : P.Monic) {k : ℕ} (hk : 0 < k) :
    powerSum P k = (-1) ^ (k + 1) * k * lowerCoeff P k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1) ^ a.1 * lowerCoeff P a.1 * powerSum P a.2 := by
  nontriviality A
  obtain ⟨B, _, _, _, hB, s, hc, hs, hsk⟩ := exists_powerSum hP
  have h (i : ℕ) : algebraMap A B (lowerCoeff P i) = s.esymm i := by
    rw [lowerCoeff, ← hc]
    split_ifs with hi
    · rw [← coeff_map, hs, Multiset.prod_X_add_C_coeff s (Nat.sub_le _ _), Nat.sub_sub_self hi]
    · rw [map_zero, Multiset.esymm, Multiset.powersetCard_eq_empty _ (not_le.1 hi)]
      rfl
  refine hB ?_
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, h, hsk]
  exact s.sum_pow_eq_newton hk

/-- A homogeneity principle: a property of `c_i` and `s_i` that is compatible with Newton's identity
holds for all power sums. -/
theorem powerSum_induction {P : A[X]} (hP : P.Monic) (S : ℕ → AddSubgroup A)
    (hmul : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, x * y ∈ S (i + j)) (h1 : 1 ∈ S 0)
    (h : ∀ i, lowerCoeff P i ∈ S i) (k : ℕ) : powerSum P k ∈ S k := by
  nontriviality A
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hz (z : ℤ) : (z : A) ∈ S 0 := by
      have := (S 0).zsmul_mem h1 z
      rwa [zsmul_eq_mul, mul_one] at this
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [powerSum_zero hP]
      exact_mod_cast hz P.natDegree
    · rw [powerSum_eq_newton hP hk]
      refine (S k).sub_mem ?_ ((S k).sum_mem fun a ha ↦ ?_)
      · have := hmul 0 k _ (hz ((-1) ^ (k + 1) * k)) _ (h k)
        rw [zero_add] at this
        exact_mod_cast this
      · rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        obtain ⟨ha, h0, h2⟩ := ha
        have h3 := hmul 0 a.1 _ (hz ((-1) ^ a.1)) _ (h a.1)
        rw [zero_add] at h3
        have h4 := hmul a.1 a.2 _ h3 _ (ih a.2 (by omega))
        rw [ha] at h4
        exact_mod_cast h4

end CircleSigns

/-- The polynomials `T^r + (terms of degree < r)` are the monic polynomials of degree `r`. -/
theorem IsMonicOfRank.monic {R : Type*} [CommRing R] {r : ℕ} {p : R[X]} (hp : IsMonicOfRank r p) :
    p.Monic := monic_of_degree_le r hp.degree_le hp.coeff_self

theorem IsMonicOfRank.natDegree_eq {R : Type*} [CommRing R] [Nontrivial R] {r : ℕ} {p : R[X]}
    (hp : IsMonicOfRank r p) : p.natDegree = r :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le hp.degree_le)
    (by rw [hp.coeff_self]; exact one_ne_zero)

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r : ℕ} (K : Type) [CommRing K]
  (hr : E.HasRank r)

/-! ### The classes -/

/-- **The power sum** `s_k(E)` in the even cohomology. -/
def HasRank.evenPowerSum (k : ℕ) : EvenCohomology K (TopCat.of X) :=
  CircleSigns.powerSum (hr.chernPoly K) k

/-- **The power sum** `s_k(E) ∈ H^{2k}(X; K)`. -/
def HasRank.powerSum (k : ℕ) : CohomologyGroup K (TopCat.of X) (2 * k) :=
  (hr.evenPowerSum K k).val (2 * k)

theorem HasRank.lowerCoeff_chernPoly (i : ℕ) :
    CircleSigns.lowerCoeff (hr.chernPoly K) i = hr.evenChern K i := by
  rcases subsingleton_or_nontrivial (EvenCohomology K (TopCat.of X)) with h | h
  · exact Subsingleton.elim _ _
  rw [CircleSigns.lowerCoeff, (hr.isMonicOfRank_chernPoly K).natDegree_eq]
  split_ifs with hi
  · exact hr.coeff_chernPoly K hi
  · exact (hr.evenChern_of_lt K (not_le.1 hi)).symm

/-- **Newton's identity** for the power sums and the Chern classes. -/
theorem HasRank.evenPowerSum_eq {k : ℕ} (hk : 0 < k) :
    hr.evenPowerSum K k = (-1) ^ (k + 1) * k * hr.evenChern K k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1) ^ a.1 * hr.evenChern K a.1 * hr.evenPowerSum K a.2 := by
  simp only [← hr.lowerCoeff_chernPoly K]
  exact CircleSigns.powerSum_eq_newton (hr.isMonicOfRank_chernPoly K).monic hk

/-- **The power sum `s_k(E)` is homogeneous** of degree `2k`. -/
theorem HasRank.evenClass_powerSum (k : ℕ) :
    evenClass (even_two_mul k) (hr.powerSum K k) = hr.evenPowerSum K k := by
  have h := CircleSigns.powerSum_induction (hr.isMonicOfRank_chernPoly K).monic
    (fun i ↦ (LinearMap.range (evenClass (K := K) (X := TopCat.of X)
      (even_two_mul i))).toAddSubgroup) ?_ ⟨cohomologyOne, evenClass_one⟩ ?_ k
  · obtain ⟨a, ha⟩ := h
    rw [powerSum, evenPowerSum, ← ha, val_evenClass, cohomologyOf_apply_same]
  · rintro i j _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨_, (evenClass_mul _ _ (even_two_mul (i + j)) (mul_add 2 i j).symm a b).symm⟩
  · exact fun i ↦ ⟨hr.chernClass K i, (hr.lowerCoeff_chernPoly K i).symm⟩

/-- The power sum `s_0(E)` is the rank. -/
theorem HasRank.evenPowerSum_zero : hr.evenPowerSum K 0 = r := by
  rcases subsingleton_or_nontrivial (EvenCohomology K (TopCat.of X)) with h | h
  · exact Subsingleton.elim _ _
  rw [evenPowerSum, CircleSigns.powerSum_zero (hr.isMonicOfRank_chernPoly K).monic,
    (hr.isMonicOfRank_chernPoly K).natDegree_eq]

/-- The power sum `s_1(E)` is the first Chern class. -/
theorem HasRank.powerSum_one : hr.powerSum K 1 = hr.chernClass K 1 := by
  refine evenClass_injective (even_two_mul 1) ((hr.evenClass_powerSum K 1).trans ?_)
  rw [hr.evenPowerSum_eq K one_pos, Finset.sum_eq_zero]
  · rw [Nat.cast_one, mul_one, one_add_one_eq_two, neg_one_sq, one_mul, sub_zero]
    rfl
  · intro a ha
    have := (Finset.mem_filter.1 ha).2
    exact absurd this.1 (not_lt.2 (Nat.lt_succ_iff.1 this.2))

/-- The Chern polynomial of a line bundle is `T + c_1(L)`. -/
theorem HasRank.chernPoly_of_line (h : E.HasRank 1) :
    h.chernPoly K = Polynomial.X + C (h.evenChern K 1) := by
  rw [h.chernPoly_eq K, Finset.sum_range_succ, Finset.sum_range_one, h.evenChern_zero K, C_1,
    one_mul, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one]

/-- The power sums of a line bundle are the powers of its first Chern class. -/
theorem HasRank.evenPowerSum_of_line (h : E.HasRank 1) (k : ℕ) :
    h.evenPowerSum K k = h.evenChern K 1 ^ k := by
  rcases subsingleton_or_nontrivial (EvenCohomology K (TopCat.of X)) with h' | h'
  · exact Subsingleton.elim _ _
  rw [evenPowerSum, h.chernPoly_of_line K, CircleSigns.powerSum_X_add_C]

/-- The positive power sums of a trivial bundle vanish. -/
theorem HasRank.evenPowerSum_eq_zero (h : ∀ i ≠ 0, hr.chernClass K i = 0) {k : ℕ} (hk : 0 < k) :
    hr.evenPowerSum K k = 0 := by
  have h' (i : ℕ) (hi : i ≠ 0) : hr.evenChern K i = 0 := by rw [evenChern, h i hi, map_zero]
  rw [hr.evenPowerSum_eq K hk, h' k hk.ne', mul_zero, Finset.sum_eq_zero, sub_zero]
  intro a ha
  rw [h' a.1 (Finset.mem_filter.1 ha).2.1.ne', mul_zero, zero_mul]

/-! ### Additivity, naturality, tensor products with line bundles, conjugate bundles -/

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The power sums are additive**, in the even cohomology. -/
theorem HasRank.evenPowerSum_sum {F : ComplexProjectionBundle X W} {s : ℕ} (hs : F.HasRank s)
    (k : ℕ) : (hr.sum hs).evenPowerSum K k = hr.evenPowerSum K k + hs.evenPowerSum K k := by
  rw [evenPowerSum, hr.chernPoly_sum K hs]
  exact CircleSigns.powerSum_mul (hr.isMonicOfRank_chernPoly K).monic
    (hs.isMonicOfRank_chernPoly K).monic k

/-- **The power sums are additive**: `s_k(E ⊕ F) = s_k(E) + s_k(F)`. -/
theorem HasRank.powerSum_sum {F : ComplexProjectionBundle X W} {s : ℕ} (hs : F.HasRank s)
    (k : ℕ) : (hr.sum hs).powerSum K k = hr.powerSum K k + hs.powerSum K k := by
  rw [powerSum, hr.evenPowerSum_sum K hs, map_add]
  rfl

/-- **Naturality of the power sums** in the even cohomology. -/
theorem FiberMap.evenPowerSum_eq {Y : Type} [TopologicalSpace Y]
    {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E') (hr' : E'.HasRank r)
    (k : ℕ) : hr.evenPowerSum K k = evenMap (TopCat.ofHom g) (hr'.evenPowerSum K k) := by
  rcases subsingleton_or_nontrivial (EvenCohomology K (TopCat.of X)) with h | h
  · exact Subsingleton.elim _ _
  rw [HasRank.evenPowerSum, φ.chernPoly_eq K hr hr']
  exact CircleSigns.powerSum_map _ (hr'.isMonicOfRank_chernPoly K).monic k

/-- **Naturality of the power sums.** -/
theorem FiberMap.powerSum_eq {Y : Type} [TopologicalSpace Y] {E' : ComplexProjectionBundle Y W}
    {g : C(X, Y)} (φ : FiberMap g E E') (hr' : E'.HasRank r) (k : ℕ) :
    hr.powerSum K k = cohomologyMap (TopCat.ofHom g) (2 * k) (hr'.powerSum K k) := by
  rw [HasRank.powerSum, φ.evenPowerSum_eq K hr hr', val_evenMap, cohomologyRingMap_apply]
  rfl

/-- The power sums of the pullback of a bundle. -/
theorem HasRank.powerSum_pullback {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) (k : ℕ) :
    (hr.pullback g).powerSum K k = cohomologyMap (TopCat.ofHom g) (2 * k) (hr.powerSum K k) :=
  (FiberMap.ofPullback E g).powerSum_eq K (hr.pullback g) hr k

/-- **The power sums of the conjugate bundle**: `s_k(conj E) = (-1)^k s_k(E)`. -/
theorem Conjugation.evenPowerSum_eq {F : ComplexProjectionBundle X W} (φ : Conjugation E F)
    (hF : F.HasRank r) (k : ℕ) :
    hF.evenPowerSum K k = (-1) ^ k * hr.evenPowerSum K k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hF.evenPowerSum_zero K, hr.evenPowerSum_zero K, pow_zero, one_mul]
    · rw [hF.evenPowerSum_eq K hk, hr.evenPowerSum_eq K hk, mul_sub, φ.evenChern_eq K hr hF,
        Finset.mul_sum]
      refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun a ha ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      have h₁ : a.2 < k := by have := ha.2.1; omega
      rw [ih a.2 h₁, φ.evenChern_eq K hr hF, ← ha.1, pow_add]
      ring

/-- The power sums `s_k`, `k` odd, of a bundle with a conjugation onto itself vanish if two is
invertible in the coefficients. -/
theorem Conjugation.powerSum_eq_zero (ψ : Conjugation E E) (h2 : IsUnit (2 : K)) {k : ℕ}
    (hk : Odd k) : hr.powerSum K k = 0 := by
  have h := ψ.evenPowerSum_eq K hr hr k
  rw [hk.neg_one_pow, neg_one_mul] at h
  have h' := congrArg (fun y ↦ y.val (2 * k)) h
  simp only [map_neg] at h'
  have h3 : hr.powerSum K k = -hr.powerSum K k := h'
  have h4 : (2 : K) • hr.powerSum K k = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h3
  exact h2.smul_eq_zero.1 h4

/-- **The power sums of the tensor product with a line bundle**:
`s_k(E ⊗ L) = ∑_{i ≤ k} binom(k, i) s_i(E) c_1(L)^{k-i}`. -/
theorem Twisting.evenPowerSum_eq {L : ComplexProjectionBundle X W} {U : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    {F : ComplexProjectionBundle X U} (β : Twisting E L F) (hL : L.HasRank 1) (hF : F.HasRank r)
    (k : ℕ) : hF.evenPowerSum K k = ∑ i ∈ Finset.range (k + 1),
      k.choose i * hr.evenPowerSum K i * hL.evenChern K 1 ^ (k - i) := by
  rw [HasRank.evenPowerSum, β.chernPoly_eq hL K hr hF]
  exact CircleSigns.powerSum_taylor (hr.isMonicOfRank_chernPoly K).monic _ k

end ComplexProjectionBundle

/-- **The odd power sums of the complexification of a real vector bundle vanish** if two is
invertible in the coefficients. -/
theorem ProjectionBundle.HasRank.powerSum_complexify_eq_zero {X V ι : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] {E : ProjectionBundle X V}
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hr : E.HasRank r) (K : Type) [CommRing K]
    (h2 : IsUnit (2 : K)) {k : ℕ} (hk : Odd k) : (hr.complexify b).powerSum K k = 0 :=
  (E.complexifyConj b).powerSum_eq_zero K _ h2 hk

end TopComb
