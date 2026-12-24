module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TopComb.GroupTheory.ExteriorPolynomial
public import TopComb.KTheory.EquivariantThom.LineBundles
public import TopComb.KTheory.EquivariantThom.ProjectiveCompletion

/-!
# The characters of the homogeneous polynomials

Let `V` be a unitary representation of a finite group `G`, `N = dim V`, and let `Rₘ` be the
representation on the homogeneous polynomials of degree `m` on `V ⊕ ℂ`, as in the quantization of
the unit sphere. The character of `Rₘ` at `g` is the complete homogeneous symmetric function of
degree `m` in the eigenvalues of `g` on `V ⊕ ℂ`. The comparison with the characters of the exterior
powers gives the identity `∑ᵢ (-1)ⁱ [Λⁱ V] [Rₙ₋ᵢ] = 1` in `R(G)` for `n ≥ N`
(`TopComb.EquivariantThom.sum_power_mul_scalarRep`).
-/

@[expose] public section

noncomputable section

open MeasureTheory TauCeti Module
open scoped ComplexConjugate InnerProductSpace

namespace TopComb.EquivariantThom

open Quantization UnitSphere BurnsideRing

universe u

/-! ### Orthonormal bases of eigenvectors -/

/-- A unitary map has an orthonormal basis of eigenvectors. -/
theorem exists_orthonormal_eigenbasis {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (e : W ≃ₗᵢ[ℂ] W) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℂ W)) ℂ W) (ζ : Fin (finrank ℂ W) → ℂ),
      ∀ j, e (b j) = ζ j • b j := by
  classical
  let f : End ℂ W := e.toLinearEquiv.toLinearMap
  have hinner (v w : W) : ⟪f v, f w⟫_ℂ = ⟪v, w⟫_ℂ := e.inner_map_map v w
  have hnorm {μ : ℂ} {v : W} (hv : f v = μ • v) (h0 : v ≠ 0) : conj μ * μ = 1 := by
    have h1 := hinner v v
    rw [hv, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
    exact mul_right_cancel₀ (inner_self_ne_zero.2 h0) (h1.trans (one_mul _).symm)
  -- eigenvectors for different eigenvalues are orthogonal
  have horth : OrthogonalFamily ℂ (fun μ : End.Eigenvalues f ↦ End.eigenspace f μ)
      fun μ ↦ (End.eigenspace f μ).subtypeₗᵢ := by
    rintro μ ν hμν ⟨v, hv⟩ ⟨w, hw⟩
    change ⟪v, w⟫_ℂ = 0
    have hv' := End.mem_eigenspace_iff.1 hv
    have hw' := End.mem_eigenspace_iff.1 hw
    by_cases h0 : v = 0
    · rw [h0, inner_zero_left]
    have h1 := hinner v w
    rw [hv', hw', inner_smul_left, inner_smul_right, ← mul_assoc] at h1
    have h2 : conj (μ : ℂ) * ν ≠ 1 := fun h ↦ hμν (Subtype.ext (by
      have h3 := hnorm hv' h0
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h3) (h3.trans h.symm)))
    by_contra h3
    exact h2 (mul_right_cancel₀ h3 (h1.trans (one_mul _).symm))
  have hint : DirectSum.IsInternal fun μ : End.Eigenvalues f ↦ End.eigenspace f μ := by
    rw [horth.isInternal_iff]
    let K : Submodule ℂ W := (⨆ μ : End.Eigenvalues f, End.eigenspace f μ)ᗮ
    by_contra hK
    have hinv : ∀ w ∈ K, f w ∈ K := by
      intro w hw
      rw [Submodule.mem_orthogonal]
      intro v hv
      induction hv using Submodule.iSup_induction' with
      | mem μ v hv =>
        have hv' := End.mem_eigenspace_iff.1 hv
        by_cases h0 : v = 0
        · rw [h0, inner_zero_left]
        have h1 := hinner v w
        rw [Submodule.mem_orthogonal _ _ |>.1 hw v (Submodule.mem_iSup_of_mem μ hv), hv',
          inner_smul_left] at h1
        exact (mul_eq_zero.1 h1).resolve_left (left_ne_zero_of_mul_eq_one (hnorm hv' h0))
      | zero => exact inner_zero_left _
      | add v v' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hK
    obtain ⟨μ, hμ⟩ := End.exists_eigenvalue (f.restrict hinv)
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have h1 : f w = μ • (w : W) := congrArg Subtype.val (End.mem_eigenspace_iff.1 hw.1)
    have h2 : (w : W) ≠ 0 := fun h ↦ hw.2 (Subtype.ext h)
    have h3 : End.HasEigenvalue f μ := End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 h1, h2⟩
    have h4 : (w : W) ∈ ⨆ μ : End.Eigenvalues f, End.eigenspace f μ :=
      Submodule.mem_iSup_of_mem (⟨μ, h3⟩ : End.Eigenvalues f) (End.mem_eigenspace_iff.2 h1)
    exact h2 (inner_self_eq_zero.1 (Submodule.mem_orthogonal _ _ |>.1 w.2 _ h4))
  refine ⟨hint.subordinateOrthonormalBasis rfl horth, fun j ↦
    ((hint.subordinateOrthonormalBasisIndex rfl j horth : End.Eigenvalues f) : ℂ), fun j ↦ ?_⟩
  exact End.mem_eigenspace_iff.1 (hint.subordinateOrthonormalBasis_subordinate rfl j horth)

/-! ### The character of the homogeneous polynomials -/

section Sphere

variable {G : Type u} [Group G] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [Nontrivial W] [DistribMulAction G W] [SMulCommClass G ℂ W]
  [IsIsometricSMul G W] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character of the homogeneous polynomials of degree `m` is the complete homogeneous
symmetric function of degree `m` in the eigenvalues. -/
theorem character_scalarRep (m : ℕ) (g : G) (b : OrthonormalBasis ι ℂ W) (ζ : ι → ℂ)
    (h : ∀ j, g • b j = ζ j • b j) : (scalarRep G (UnitSphere W) m).character g =
      ∑ α ∈ Finset.univ.piAntidiag m, ∏ i, ζ i ^ α i := by
  classical
  have h1 : (scalarRep G (UnitSphere W) m).character g =
      ∑ k, repMat (UnitSphere W) m g k k := by
    change LinearMap.trace ℂ _ (Matrix.of (repMat (UnitSphere W) m g)).mulVecLin = _
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
    rfl
  have hr (x : W) (i : ι) : b.repr (g • x) i = ζ i * b.repr x i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.smul_sum, map_sum]
    simp only [smul_comm g, h, map_smul, OrthonormalBasis.repr_self]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj.symm]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have h2 (s : UnitSphere W) : kernel m (g⁻¹ • s) s = ∑ α ∈ Finset.univ.piAntidiag m,
      (polyDim W m * Nat.multinomial Finset.univ α * ∏ i, ζ i ^ α i : ℂ) *
        (conj (coordMonomial b α s) * coordMonomial b α s) := by
    rw [kernel_inv_smul, kernel_eq, ← sum_monomials b]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h3 : coordMonomial b α (g • s) = (∏ i, ζ i ^ α i) * coordMonomial b α s := by
      simp only [coordMonomial, coe_smul, hr, mul_pow, Finset.prod_mul_distrib]
    rw [h3]
    ring
  rw [h1, sum_repMat_self]
  simp only [h2]
  rw [integral_finsetSum (f := fun α s ↦
    (polyDim W m * Nat.multinomial Finset.univ α * ∏ i, ζ i ^ α i : ℂ) *
      (conj (coordMonomial b α s) * coordMonomial b α s)) _
    fun α _ ↦ integrable_of_continuous (continuous_const.mul
      ((Complex.continuous_conj.comp (continuous_coordMonomial b α)).mul
        (continuous_coordMonomial b α)))]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := (Finset.mem_piAntidiag.1 hα).1
  have e1 : (polyDim W m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (polyDim_pos m).ne'
  have e2 : (Nat.multinomial Finset.univ α : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
  rw [integral_const_mul, integral_conj_monomial_mul b hα' hα', ite_eq_left rfl]
  field_simp

end Sphere

/-! ### Generating functions -/

section Generating

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generating function of the powers of `z`. -/
def powerSeries (z : ℂ) : PowerSeries ℂ := .mk fun k ↦ z ^ k

theorem one_sub_mul_powerSeries (z : ℂ) :
    (1 - PowerSeries.C z * PowerSeries.X) * powerSeries z = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [powerSeries]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    simp only [powerSeries, PowerSeries.coeff_mk, pow_succ']
    exact sub_self _

/-- The generating function of the complete homogeneous symmetric functions. -/
theorem coeff_prod_powerSeries (ζ : ι → ℂ) (m : ℕ) :
    PowerSeries.coeff m (∏ i, powerSeries (ζ i)) =
      ∑ α ∈ Finset.univ.piAntidiag m, ∏ i, ζ i ^ α i := by
  rw [PowerSeries.coeff_prod]
  simp only [powerSeries, PowerSeries.coeff_mk]
  refine Finset.sum_bij (fun l _ ↦ ⇑l) (fun l hl ↦ ?_) (fun l _ l' _ h ↦ DFunLike.coe_injective h)
    (fun α hα ↦ ?_) fun _ _ ↦ rfl
  · exact Finset.mem_piAntidiag.2 ⟨(Finset.mem_finsuppAntidiag.1 hl).1, fun i _ ↦
      Finset.mem_univ i⟩
  · exact ⟨Finsupp.equivFunOnFinite.symm α, Finset.mem_finsuppAntidiag.2
      ⟨(Finset.mem_piAntidiag.1 hα).1, Finset.subset_univ _⟩, rfl⟩

/-- The reverse of the characteristic polynomial of a diagonalizable endomorphism. -/
theorem reverse_charpoly_of_eigenbasis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (f : End ℂ V) (ζ : ι → ℂ) (h : ∀ j, f (b j) = ζ j • b j) :
    have := Module.Finite.of_basis b
    have := Module.Free.of_basis b
    f.charpoly.reverse = ∏ i, (1 - Polynomial.C (ζ i) * Polynomial.X) := by
  intro _ _
  have h1 : LinearMap.toMatrix b b f = Matrix.diagonal ζ := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_smul, Finsupp.smul_apply, b.repr_self,
      Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [← LinearMap.charpoly_toMatrix f b, h1, Matrix.reverse_charpoly, Matrix.charpolyRev,
    Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub, Matrix.det_diagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change 1 - Polynomial.X * Polynomial.C (ζ i) = _
  rw [mul_comm]

omit [DecidableEq ι] in
/-- The identity of the generating functions for the eigenvalues `ζᵢ` and one additional
eigenvalue `1`. -/
theorem prod_mul_prod_powerSeries (ζ : ι → ℂ) :
    ((∏ i, (1 - Polynomial.C (ζ i) * Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) *
      ∏ i, powerSeries (Sum.elim ζ (fun _ : Unit ↦ 1) i) = powerSeries 1 := by
  have h : ((∏ i, (1 - Polynomial.C (ζ i) * Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) =
      ∏ i, (1 - PowerSeries.C (ζ i) * PowerSeries.X) := by
    refine (map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) _ _).trans
      (Finset.prod_congr rfl fun i _ ↦ ?_)
    simp
  rw [h, Fintype.prod_sum_type, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr, one_sub_mul_powerSeries, Finset.prod_const_one, one_mul,
    Finset.univ_unique, Finset.prod_singleton]

end Generating

/-! ### The identity in the representation ring -/

section Identity

variable {G : Type u} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [IsIsometricSMul G V]

variable (G V) in
/-- The representation `V` as an object of the category of representations. -/
def repObj : FDRep ℂ G := FDRep.of (Representation.ofDistribMulAction ℂ G V)

open ExteriorCharacters in
/-- **The identity `∑ᵢ (-1)ⁱ [Λⁱ V] [Rₙ₋ᵢ] = 1`** in `R(G)` for `n ≥ dim V`, where `Rₘ` is the
representation on the homogeneous polynomials of degree `m` on `V ⊕ ℂ`. -/
theorem sum_power_mul_scalarRep [Finite G] {n : ℕ} (hn : finrank ℂ V ≤ n) :
    ∑ i ∈ Finset.range (finrank ℂ V + 1), (-1) ^ i * (SplitK0.of (power (repObj G V) i) *
      SplitK0.of (scalarRep G (UnitSphere (ExtRep V)) (n - i))) = (1 : repRing ℂ G) := by
  classical
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  change atElement ℂ g _ = atElement ℂ g 1
  obtain ⟨b, ζ, hb⟩ := exists_orthonormal_eigenbasis (unitary V g)
  let c : OrthonormalBasis (Fin (finrank ℂ V) ⊕ Unit) ℂ (ExtRep V) :=
    b.prod (OrthonormalBasis.singleton Unit ℂ)
  have hc (j) : g • c j = Sum.elim ζ (fun _ ↦ 1) j • c j := by
    rcases j with j | j
    · refine ExtRep.ext ?_ ?_
      · have h1 : ExtRep.fst V (c (.inl j)) = b j := congrArg (fun x ↦ x.ofLp.1)
          (OrthonormalBasis.prod_apply b (OrthonormalBasis.singleton Unit ℂ) (.inl j))
        rw [ExtRep.fst_smul, map_smul, h1]
        exact hb j
      · have h1 : ExtRep.snd V (c (.inl j)) = 0 := congrArg (fun x ↦ x.ofLp.2)
          (OrthonormalBasis.prod_apply b (OrthonormalBasis.singleton Unit ℂ) (.inl j))
        rw [ExtRep.snd_smul, map_smul, h1, smul_zero]
    · have h1 : ExtRep.fst V (c (.inr j)) = 0 := congrArg (fun x ↦ x.ofLp.1)
          (OrthonormalBasis.prod_apply b (OrthonormalBasis.singleton Unit ℂ) (.inr j))
      rw [Sum.elim_inr, one_smul]
      refine ExtRep.ext ?_ (ExtRep.snd_smul g _)
      rw [ExtRep.fst_smul, h1, smul_zero]
  let p : Polynomial ℂ := ∏ i, (1 - Polynomial.C (ζ i) * Polynomial.X)
  have hp : ((repObj G V).ρ g).charpoly.reverse = p :=
    reverse_charpoly_of_eigenbasis b.toBasis _ ζ fun j ↦ by
      rw [OrthonormalBasis.coe_toBasis]
      exact hb j
  have h1 (i : ℕ) : atElement ℂ g ((-1) ^ i * (SplitK0.of (power (repObj G V) i) *
      SplitK0.of (scalarRep G (UnitSphere (ExtRep V)) (n - i)))) = PowerSeries.coeff i (p :
        PowerSeries ℂ) * PowerSeries.coeff (n - i)
          (∏ i, powerSeries (Sum.elim ζ (fun _ : Unit ↦ 1) i)) := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, atElement_of, atElement_of, ← mul_assoc,
      character_power, hp, Polynomial.coeff_coe, character_scalarRep _ g c _ hc,
      coeff_prod_powerSeries]
  have h2 (i : ℕ) (hi : i ∉ Finset.range (finrank ℂ V + 1)) :
      PowerSeries.coeff i (p : PowerSeries ℂ) = 0 := by
    rw [Polynomial.coeff_coe, ← hp]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have h3 := (Polynomial.reverse_natDegree_le ((repObj G V).ρ g).charpoly).trans
      (LinearMap.charpoly_natDegree _).le
    have h4 : finrank ℂ (repObj G V).V = finrank ℂ V := rfl
    rw [Finset.mem_range] at hi
    omega
  rw [map_sum, map_one, Finset.sum_congr rfl fun i _ ↦ h1 i,
    Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hn)) fun i _ hi ↦ by
      rw [h2 i hi, zero_mul],
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ PowerSeries.coeff i
      (p : PowerSeries ℂ) * PowerSeries.coeff j
        (∏ i, powerSeries (Sum.elim ζ (fun _ : Unit ↦ 1) i)),
    ← PowerSeries.coeff_mul, prod_mul_prod_powerSeries, powerSeries, PowerSeries.coeff_mk, one_pow]

end Identity

end TopComb.EquivariantThom
