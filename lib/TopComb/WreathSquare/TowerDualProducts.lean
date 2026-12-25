module

public import TopComb.Cohomology.ModTwo.HomogeneousBasis
public import TopComb.StiefelWhitney.DualProducts
public import TopComb.WreathSquare.Additive

/-!
# Dual classes of external sums in the sum of two given degrees

Let `E` be a bundle over `X` and `E'` a bundle over `Y`, where the groups `Hⁱ(Y; 𝔽₂)` are finite
dimensional. By the Künneth theorem the classes `w̄_i(E) × w̄_j(E')`, `i + j = n`, whose sum is
`w̄_n(E ⊞ E')`, lie in different direct summands of `Hⁿ(X × Y; 𝔽₂)`. So if `w̄_i(E) ≠ 0` and
`w̄_j(E') ≠ 0` for *some* `i + j = n`, then `w̄_n(E ⊞ E') ≠ 0`
(`ProjectionBundle.HasRank.dualSW_prodSum_ne_zero`). The same holds for the multiples `n (E ⊞ E')`
(`ProjectionBundle.HasRank.dualSW_copies_prodSum_ne_zero`).

This is the argument of the proofs of Lemmas 5.6, 5.12 and Theorems 5.17, 5.21 of P. V. M.
Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height

namespace TopComb

namespace Height

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluation of the first factor: for a linear form `φ` on `H*(X)` there is a linear map
`H*(X × Y) → H*(Y)` with `x × y ↦ φ(x) y`. -/
theorem exists_linearMap_crossRing (hY : ∀ p, Module.Finite F (H Y p)) (φ : HRing X →ₗ[F] F) :
    ∃ Φ : HRing (X × Y) →ₗ[F] HRing Y, ∀ x y, Φ (crossRing x y) = φ x • y := by
  let b := Basis.ofVectorSpace F (HRing X)
  let b' := Basis.ofVectorSpace F (HRing Y)
  let Φ := (crossBasis hY b b').constr F fun p ↦ φ (b p.1) • b' p.2
  let c : HRing X →ₗ[F] HRing Y →ₗ[F] HRing (X × Y) :=
    (LinearMap.mul F _).compl₁₂ (pullLinear .fst) (pullLinear .snd)
  have h : c.compr₂ Φ = (LinearMap.lsmul F (HRing Y)) ∘ₗ φ :=
    b.ext fun i ↦ b'.ext fun j ↦ by
      change Φ (crossRing (b i) (b' j)) = φ (b i) • b' j
      rw [← crossBasis_apply hY]
      exact (crossBasis hY b b').constr_basis F _ (i, j)
  exact ⟨Φ, fun x y ↦ LinearMap.congr_fun₂ h x y⟩

/-- **External products in different bidegrees are independent.** If `∑_{i+j=n} a_i × b_j = 0`, then
`a_i = 0` or `b_j = 0` for all `i + j = n`. -/
theorem sum_crossRing_ne_zero (hY : ∀ p, Module.Finite F (H Y p)) {n i j : ℕ} (a : ∀ i, H X i)
    (b : ∀ j, H Y j) (hij : i + j = n) (ha : a i ≠ 0) (hb : b j ≠ 0) :
    ∑ p ∈ Finset.antidiagonal n, crossRing (cls p.1 (a p.1)) (cls p.2 (b p.2)) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual F (H X i), ψ (a i) ≠ 0 := by
    by_contra! h
    exact ha ((Module.forall_dual_apply_eq_zero_iff F (a i)).1 h)
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_crossRing (X := X) hY (ψ ∘ₗ DFinsupp.lapply i)
  have h1 (p : ℕ) : (ψ ∘ₗ DFinsupp.lapply i) (cls p (a p)) = ψ ((cls p (a p)) i) := rfl
  intro h
  have h2 := congrArg Φ h
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.2 hij), hΦ,
    h1, cls_apply_same] at h2
  · exact smul_ne_zero hψ (fun h0 ↦ hb (cls_injective j (h0.trans (map_zero _).symm))) h2
  · rintro ⟨p, q⟩ hpq hne
    have hp : p ≠ i := by
      rintro rfl
      exact hne (congrArg (Prod.mk p)
        (Nat.add_left_cancel ((Finset.mem_antidiagonal.1 hpq).trans hij.symm)))
    rw [hΦ, h1, cls_apply_ne hp.symm, map_zero, zero_smul]

end Height

namespace ProjectionBundle

variable {X Y V W U : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {F' : ProjectionBundle (X × Y) U}
  {r s t i j : ℕ}

/-- If the dual series of a bundle over `X × Y` is the external product of the dual series of `E`
and `E'`, and `w̄_i(E) ≠ 0`, `w̄_j(E') ≠ 0`, then its dual class of degree `i + j` is not zero. -/
theorem HasRank.dualSW_ne_zero_of_dualSeries_eq (hY : ∀ p, Module.Finite F (H Y p))
    (hr : E.HasRank r) (hs : E'.HasRank s) (ht : F'.HasRank t)
    (h : ht.dualSeries = hr.dualSeries.map (pullRing (.fst : C(X × Y, X))) *
      hs.dualSeries.map (pullRing (.snd : C(X × Y, Y))))
    (hi : hr.dualSW i ≠ 0) (hj : hs.dualSW j ≠ 0) : ht.dualSW (i + j) ≠ 0 := by
  intro h0
  refine sum_crossRing_ne_zero hY hr.dualSW hs.dualSW rfl hi hj ?_
  have h1 := congrArg (PowerSeries.coeff (i + j)) h
  rw [coeff_dualSeries, h0, map_zero, PowerSeries.coeff_mul] at h1
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) h1.symm
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_dualSeries, coeff_dualSeries, crossRing]

/-- **External sums.** If `w̄_i(E) ≠ 0` and `w̄_j(E') ≠ 0`, then `w̄_{i+j}(E ⊞ E') ≠ 0`. -/
theorem HasRank.dualSW_prodSum_ne_zero (hY : ∀ p, Module.Finite F (H Y p)) (hr : E.HasRank r)
    (hs : E'.HasRank s) (hi : hr.dualSW i ≠ 0) (hj : hs.dualSW j ≠ 0) :
    (hr.prodSum hs).dualSW (i + j) ≠ 0 :=
  hr.dualSW_ne_zero_of_dualSeries_eq hY hs (hr.prodSum hs) (hr.dualSeries_prodSum hs) hi hj

/-- **Multiples of external sums.** If `w̄_i(n E) ≠ 0` and `w̄_j(n E') ≠ 0`, then
`w̄_{i+j}(n (E ⊞ E')) ≠ 0`. -/
theorem HasRank.dualSW_copies_prodSum_ne_zero (hY : ∀ p, Module.Finite F (H Y p))
    (hr : E.HasRank r) (hs : E'.HasRank s) {n : ℕ} (hi : (hr.copies n).dualSW i ≠ 0)
    (hj : (hs.copies n).dualSW j ≠ 0) : ((hr.prodSum hs).copies n).dualSW (i + j) ≠ 0 := by
  refine (hr.copies n).dualSW_ne_zero_of_dualSeries_eq hY (hs.copies n)
    ((hr.prodSum hs).copies n) ?_ hi hj
  rw [hr.dualSeries_copies, hs.dualSeries_copies, (hr.prodSum hs).dualSeries_copies,
    hr.dualSeries_prodSum hs, mul_pow, map_pow, map_pow]

end ProjectionBundle

end TopComb
