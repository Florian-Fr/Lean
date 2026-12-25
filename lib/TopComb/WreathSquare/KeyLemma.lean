module

public import TopComb.WreathSquare.DiagonalClasses
public import TopComb.WreathSquare.DiagonalInjective
public import TopComb.WreathSquare.Retract
public import TopComb.WreathSquare.TowerBundle

/-!
# The top class of sums of the bundles over the iterated spaces `(X × X × S^k)/±`

Let `X` be a compact Euclidean neighbourhood retract with `Hⁱ(X; 𝔽₂) = 0` for `i > n`, let `E` be a
vector bundle of rank `r` over `X`, and let `f` be the class of the double cover over
`WreathSquare X k = (X × X × S^k)/±`. Then the normalized class `u(E) = w(S²E) (1 + f)^{n-r}` has no
components of degree greater than `2n` (`HasRank.normalizedSW_eq_zero`), so that the component of
degree `k + 2n` of `w(S²E) (1 + f)^c` is `C(r - n + c, k) f^k u_{2n}(E)`
(`HasRank.totalSW_wreath_mul_pow_apply`). It is not zero if `w_n(E) ≠ 0` and the binomial
coefficient is odd (`HasRank.totalSW_wreath_mul_pow_apply_ne_zero`).

By induction this gives the **Key Lemma** for the spaces `WreathTower k m`, whose cohomology ends in
the degree `topDegree k m = k (2^m - 1)`. Let `ξ = bundle k m` and `μ[i] = lineBundle k m (m - i)`.
The class of degree `k (2^m - 1)` of `N ξ ⊕ r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]` is not zero if for all
`i = 1, …, m` the binomial coefficient

`C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)`

is odd (`WreathTower.totalSW_pow_mul_prod_apply_ne_zero`). See Lemma 6.6 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350. The proof uses the condition for all `i ≤ m`.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.WreathSquare
open TopComb.Postnikov (pull)

namespace TopComb

/-! ### The induction step -/

namespace ProjectionBundle

section Step

variable {X V : Type} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r n : ℕ}

/-- The normalized class `w(S²E) (1 + f)^{n-r}` has no components of degree greater than `2n`, if
`X` is a compact Euclidean neighbourhood retract with `Hⁱ(X; 𝔽₂) = 0` for `i > n`. -/
theorem HasRank.normalizedSW_eq_zero (hr : E.HasRank r) (h : IsEuclideanNeighborhoodRetract X)
    (hX : ∀ i, n < i → Subsingleton (H X i)) (k : ℕ) {j : ℕ} (hj : 2 * n < j) :
    hr.normalizedSW n k j = 0 :=
  eq_zero_of_pull_diagonal_eq_zero h hX hj (fun k => hr.normalizedSW n k j)
    (fun k => hr.pull_inclusion_normalizedSW n k j)
    ⟨0, fun k _ => hr.pull_diagonal_normalizedSW_eq_zero hX k hj⟩ k

/-- The component of degree `k + 2n` of `w(S²E) (1 + f)^c` is `C(m, k) f^k u_{2n}(E)` for
`m = r - n + c`, where `u(E)` is the normalized class. -/
theorem HasRank.totalSW_wreath_mul_pow_apply (hr : E.HasRank r)
    (h : IsEuclideanNeighborhoodRetract X) (hX : ∀ i, n < i → Subsingleton (H X i)) (k : ℕ)
    {c m q : ℕ} (hm : m + n = r + c) (hq : k + 2 * n = q) :
    ((hr.wreath k).totalSW * (1 + cls 1 (firstClass X k)) ^ c) q = (m.choose k : F) •
      cup hq (mono (firstClass X k) k) (hr.normalizedSW n k (2 * n)) := by
  rw [hr.totalSW_wreath_mul_pow hm, mul_comm]
  exact one_add_pow_mul_apply (fun j hj => hr.normalizedSW_eq_zero h hX k hj) m hq

/-- **The induction step of the Key Lemma.** Let `X` be a compact Euclidean neighbourhood retract
with `Hⁱ(X; 𝔽₂) = 0` for `i > n`, and let `E` be a bundle of rank `r` with `w_n(E) ≠ 0`. If
`C(r - n + c, k)` is odd, then the class of degree `k + 2n` of `S²E ⊕ c σ` is not zero, where `σ` is
the line bundle of the double cover. -/
theorem HasRank.totalSW_wreath_mul_pow_apply_ne_zero (hr : E.HasRank r)
    (h : IsEuclideanNeighborhoodRetract X) (hX : ∀ i, n < i → Subsingleton (H X i)) (k : ℕ)
    {c m q : ℕ} (hm : m + n = r + c) (hq : k + 2 * n = q) (hw : hr.sw n ≠ 0)
    (hodd : Odd (m.choose k)) :
    ((hr.wreath k).totalSW * (1 + cls 1 (firstClass X k)) ^ c) q ≠ 0 := by
  obtain ⟨s⟩ : Nonempty (Examples.Sphere k) := sphere_nonempty k
  have h1 : (m.choose k : F) = 1 := ZMod.natCast_eq_one_iff_odd.2 hodd
  rw [hr.totalSW_wreath_mul_pow_apply h hX k hm hq, h1, one_smul]
  exact mono_cup_ne_zero hX hw (hr.pull_fibre_normalizedSW hX s) hq

end Step

/-! ### Pairs of classes that belong to a bundle and its wreath square -/

section Pairs

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- The classes `a` and `b` are the total classes of a bundle `E` of rank `r` over `X` and of its
wreath square. -/
def IsWreathPair (k r : ℕ) (a : HRing X) (b : HRing (WreathSquare X k)) : Prop :=
  ∃ (V : FiniteInnerSpace) (_ : NormedAddCommGroup V.carrier) (_ : InnerProductSpace ℝ V.carrier)
    (_ : FiniteDimensional ℝ V.carrier) (E : ProjectionBundle X V.carrier) (hr : E.HasRank r),
      hr.totalSW = a ∧ (hr.wreath k).totalSW = b

theorem HasRank.isWreathPair {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r : ℕ} (hr : E.HasRank r) (k : ℕ) :
    IsWreathPair k r hr.totalSW (hr.wreath k).totalSW :=
  ⟨⟨V⟩, _, _, inferInstance, E, hr, rfl, rfl⟩

/-- Direct sums of bundles. -/
theorem IsWreathPair.mul {r s : ℕ} {a a' : HRing X} {b b' : HRing (WreathSquare X k)}
    (h : IsWreathPair k r a b) (h' : IsWreathPair k s a' b') :
    IsWreathPair k (r + s) (a * a') (b * b') := by
  obtain ⟨V, _, _, _, E, hr, rfl, rfl⟩ := h
  obtain ⟨W, _, _, _, E', hs, rfl, rfl⟩ := h'
  rw [← hr.totalSW_sum hs, ← hr.totalSW_wreath_sum hs]
  exact (hr.sum hs).isWreathPair k

/-- Multiples of bundles. -/
theorem IsWreathPair.pow {r : ℕ} {a : HRing X} {b : HRing (WreathSquare X k)}
    (h : IsWreathPair k r a b) (n : ℕ) : IsWreathPair k (n * r) (a ^ n) (b ^ n) := by
  obtain ⟨V, _, _, _, E, hr, rfl, rfl⟩ := h
  rw [← hr.totalSW_copies, ← hr.totalSW_wreath_copies]
  exact (hr.copies n).isWreathPair k

theorem IsWreathPair.one : IsWreathPair k 0 (1 : HRing X) 1 := by
  simpa using ((hasRank_trivial_real X).isWreathPair k).pow 0

/-- Direct sums of finitely many bundles. -/
theorem IsWreathPair.prod {ι : Type*} (s : Finset ι) {r : ι → ℕ} {a : ι → HRing X}
    {b : ι → HRing (WreathSquare X k)} (h : ∀ i ∈ s, IsWreathPair k (r i) (a i) (b i)) :
    IsWreathPair k (∑ i ∈ s, r i) (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Pairs

end ProjectionBundle

/-! ### The Key Lemma -/

namespace WreathTower

open ProjectionBundle

/-- The rank `N 2^m + ∑_{1 ≤ j ≤ m} r_j 2^{m-j}` of the bundle `N ξ ⊕ r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]` over
`WreathTower k m`. -/
def sumRank (N : ℕ) (r : ℕ → ℕ) (m : ℕ) : ℕ :=
  N * 2 ^ m + ∑ j ∈ Finset.Icc 1 m, r j * 2 ^ (m - j)

theorem sumRank_eq (N : ℕ) (r : ℕ → ℕ) (m : ℕ) :
    sumRank N r m = N * 2 ^ m + ∑ j : Fin m, r (m - j) * 2 ^ (j : ℕ) := by
  rw [sumRank, Finset.sum_fin_eq_sum_range]
  congr 1
  refine Finset.sum_nbij' (fun j => m - j) (fun j => m - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_Icc.1 hj
    exact Finset.mem_range.2 (by omega)
  · intro j hj
    have := Finset.mem_range.1 hj
    exact Finset.mem_Icc.2 (by omega)
  · intro j hj
    have := Finset.mem_Icc.1 hj
    change m - (m - j) = j
    omega
  · intro j hj
    have := Finset.mem_range.1 hj
    change m - (m - j) = j
    omega
  · intro j hj
    have := Finset.mem_Icc.1 hj
    rw [dite_eq_left (show m - j < m by omega), Nat.sub_sub_self this.2]

/-- **The Key Lemma.** Let `ξ = bundle k m`, of rank `2^m`, and `μ[i] = lineBundle k m (m - i)`, of
rank `2^{m-i}`, be the bundles over `WreathTower k m`, and let `N` and `r₁, …, r_m` be natural
numbers. Suppose that for all `i = 1, …, m` the binomial coefficient
`C(N 2^{i-1} + ∑_{1 ≤ j < i} r_j 2^{i-1-j} + r_i - k (2^{i-1} - 1), k)` is odd, where the first
number is given as `a i`. Then the component of the top degree `k (2^m - 1)` of
`w(ξ)^N w(μ[1])^{r₁} ⋯ w(μ[m])^{r_m}`, the total class of `N ξ ⊕ r₁ μ[1] ⊕ ⋯ ⊕ r_m μ[m]`, is not
zero.

This is Lemma 6.6 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, for `d = k + 1`,
with the condition for all `i ≤ m`, which the induction uses. -/
theorem totalSW_pow_mul_prod_apply_ne_zero (k N : ℕ) (r a : ℕ → ℕ) (m : ℕ)
    (ha : ∀ i < m, a (i + 1) + topDegree k i = sumRank N r i + r (i + 1))
    (hodd : ∀ i < m, Odd ((a (i + 1)).choose k)) :
    ((hasRank_bundle k m).totalSW ^ N *
      ∏ j : Fin m, (hasRank_lineBundle k j.2).totalSW ^ r (m - j)) (topDegree k m) ≠ 0 := by
  induction m with
  | zero =>
    have h : (hasRank_bundle k 0).totalSW ^ N *
        ∏ j : Fin 0, (hasRank_lineBundle k j.2).totalSW ^ r (0 - j) = cls 0 (one _) := by
      rw [totalSW_bundle_zero, one_pow, Finset.univ_eq_empty, Finset.prod_empty, mul_one, cls_one]
    have h1 : topDegree k 0 = 0 := topDegree_zero k
    rw [h, h1, cls_apply_same]
    exact one_ne_zero
  | succ m ih =>
    have ih := ih (fun i hi => ha i (by omega)) fun i hi => hodd i (by omega)
    have h := (((hasRank_bundle k m).isWreathPair k).pow N).mul
      (IsWreathPair.prod (Finset.univ : Finset (Fin m)) fun j _ =>
        ((hasRank_lineBundle k (m := m) j.2).isWreathPair k).pow (r (m - j)))
    rw [← sumRank_eq] at h
    obtain ⟨V, _, _, _, E, hr, h1, h2⟩ := h
    rw [← h1, HasRank.totalSW_apply] at ih
    have h3 := hr.totalSW_wreath_mul_pow_apply_ne_zero (isEuclideanNeighborhoodRetract k m)
      (subsingleton_cohomology k m) k (ha m (by omega)) (add_two_mul_topDegree k m) ih
      (hodd m (by omega))
    rw [h2] at h3
    have h4 : @Eq (HRing (WreathTower k (m + 1)))
        ((hasRank_bundle k (m + 1)).totalSW ^ N * ∏ j : Fin (m + 1),
          (hasRank_lineBundle k j.2).totalSW ^ r (m + 1 - j))
        (((hasRank_bundle k m).wreath k).totalSW ^ N * (∏ j : Fin m,
          ((hasRank_lineBundle k j.2).wreath k).totalSW ^ r (m - j)) *
            ((1 : HRing (WreathSquare (WreathTower k m) k)) +
              cls 1 (firstClass (WreathTower k m) k)) ^ r (m + 1)) := by
      rw [Fin.prod_univ_succ, totalSW_bundle_succ, mul_comm (_ ^ r (m + 1 - _)), ← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun j _ => ?_)) ?_
      · exact congrArg₂ (fun (z : HRing (WreathTower k (m + 1))) (n : ℕ) => z ^ n)
          (totalSW_lineBundle_succ k j.2 j.succ.2) (congrArg r (Nat.add_sub_add_right m 1 j))
      · exact congrArg (· ^ _) (totalSW_lineBundle_zero k m m.succ_pos)
    rw [h4]
    exact h3

end WreathTower

end TopComb
