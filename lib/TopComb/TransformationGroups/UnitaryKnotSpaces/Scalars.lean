module

public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicGroup

/-!
# Unitary groups over the complex numbers and over the quaternions

The groups `U(n)` and `Sp(n)`, `n = r + 2`, treated together: `K` is `ℂ` or `ℍ`, of real dimension
`d = 2` or `d = 4` (`TopComb.UnitaryScalars`), and `G = U_n(K)` is the group of unitary matrices
over `K` with rows and columns indexed by `Fin 2 ⊕ Fin r`, acting on columns. For `K = ℂ` this is
`Matrix.unitaryGroup (Fin 2 ⊕ Fin r) ℂ`, for `K = ℍ` it is `TopComb.QuatUnitary (Fin 2 ⊕ Fin r)`.

* `TopComb.UnitaryKnot.isFiniteDimRealLieGroup_unitary`: `G` is a compact Lie group.
* `TopComb.UnitaryKnot.exists_unitary_mulVec_eq`: vectors of equal length lie in one orbit.
* `TopComb.UnitaryKnot.exists_unitary_pair`: pairs with equal Gram matrices lie in one orbit.
* `TopComb.UnitaryKnot.stabOne`, `TopComb.UnitaryKnot.stabTwo`: the subgroups `U_{n-1}(K)` and
  `U_{n-2}(K)`, the isotropy groups of `e₀` and of the pair `e₀, e₁`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric

namespace TopComb

/-- **The scalars `ℂ` and `ℍ`**: a normed division algebra `K` over `ℝ` with an involution such that
`a* a = |a|²`, isometric to `ℝᵈ`, `d = dim K ≥ 2`. -/
class UnitaryScalars (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] :
    Prop where
  star_mul_self : ∀ a : K, star a * a = algebraMap ℝ K (‖a‖ ^ 2)
  star_algebraMap : ∀ t : ℝ, star (algebraMap ℝ K t) = algebraMap ℝ K t
  isometry : Nonempty (K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ K)))
  two_le : 2 ≤ Module.finrank ℝ K

instance : UnitaryScalars ℂ where
  star_mul_self a := by
    rw [Complex.star_def, Complex.conj_mul']
    simp
  star_algebraMap := Complex.conj_ofReal
  isometry := by
    rw [Complex.finrank_real_complex]
    exact ⟨Complex.orthonormalBasisOneI.repr⟩
  two_le := Complex.finrank_real_complex.ge

open Quaternion in
instance : UnitaryScalars ℍ[ℝ] where
  star_mul_self a := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
    rfl
  star_algebraMap t := Quaternion.star_coe t
  isometry := by
    rw [Quaternion.finrank_eq_four]
    exact ⟨Quaternion.linearIsometryEquivTuple⟩
  two_le := by
    rw [Quaternion.finrank_eq_four]
    norm_num

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K]

/-! ### The scalars -/

section Scalars

variable (K) in
/-- The inclusion of the real numbers. -/
abbrev ofR : ℝ →+* K := algebraMap ℝ K

omit [StarRing K] in
theorem ofR_injective : Function.Injective (ofR K) := (algebraMap ℝ K).injective

omit [StarRing K] in
theorem norm_ofR (t : ℝ) : ‖ofR K t‖ = |t| := (norm_algebraMap' K t).trans (Real.norm_eq_abs t)

omit [StarRing K] in
theorem ofR_comm (t : ℝ) (a : K) : ofR K t * a = a * ofR K t := Algebra.commutes t a

theorem star_ofR (t : ℝ) : star (ofR K t) = ofR K t := UnitaryScalars.star_algebraMap t

theorem star_mul_self (a : K) : star a * a = ofR K (‖a‖ ^ 2) := UnitaryScalars.star_mul_self a

theorem norm_star (a : K) : ‖star a‖ = ‖a‖ := by
  by_cases h : a = 0
  · simp [h]
  · have h1 := congrArg norm (star_mul_self a)
    rw [norm_mul, norm_ofR, abs_of_nonneg (sq_nonneg _), sq] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 h) h1

theorem mul_star_self (a : K) : a * star a = ofR K (‖a‖ ^ 2) := by
  have h := star_mul_self (star a)
  rwa [star_star, norm_star] at h

variable (K) in
theorem continuous_star' : Continuous (star : K → K) :=
  (AddMonoidHomClass.isometry_of_norm (starAddEquiv : K ≃+ K) norm_star).continuous

instance : ContinuousStar K := ⟨continuous_star' K⟩

variable (K) in
theorem finiteDimensional : FiniteDimensional ℝ K := by
  obtain ⟨e⟩ := UnitaryScalars.isometry (K := K)
  exact Module.Finite.equiv e.symm.toLinearEquiv

instance : FiniteDimensional ℝ K := finiteDimensional K

instance : ProperSpace K := FiniteDimensional.proper ℝ K

end Scalars

/-! ### Vectors and unitary matrices -/

section Lie

variable {ι : Type} [Fintype ι]

/-- **The square of the length** `∑ |uᵢ|²` of `u ∈ Kⁿ`. -/
def normSq (u : ι → K) : ℝ := ∑ i, ‖u i‖ ^ 2

omit [NormedAlgebra ℝ K] [StarRing K] in
theorem normSq_nonneg (u : ι → K) : 0 ≤ normSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [NormedAlgebra ℝ K] [StarRing K] in
theorem normSq_eq_zero {u : ι → K} : normSq u = 0 ↔ u = 0 := by
  rw [normSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  refine ⟨fun h => funext fun i => ?_, fun h i _ => by simp [h]⟩
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h i (Finset.mem_univ i)))

omit [NormedAlgebra ℝ K] [StarRing K] in
theorem continuous_normSq : Continuous (normSq : (ι → K) → ℝ) := by
  unfold normSq
  fun_prop

theorem star_dotProduct_self (u : ι → K) : star u ⬝ᵥ u = ofR K (normSq u) := by
  rw [dotProduct, normSq, map_sum]
  exact Finset.sum_congr rfl fun i _ => star_mul_self (u i)

theorem star_dotProduct_self_eq_iff {u v : ι → K} :
    star u ⬝ᵥ u = star v ⬝ᵥ v ↔ normSq u = normSq v := by
  rw [star_dotProduct_self, star_dotProduct_self, ofR_injective.eq_iff]

theorem continuous_dotProduct : Continuous fun p : (ι → K) × (ι → K) => star p.1 ⬝ᵥ p.2 := by
  unfold dotProduct
  have := continuous_star' K
  refine continuous_finsetSum _ fun i _ => ?_
  exact (this.comp ((continuous_apply i).comp continuous_fst)).mul
    ((continuous_apply i).comp continuous_snd)

/-- **The inequality of Cauchy and Schwarz**: `|u* v|² ≤ |u|² |v|²`. -/
theorem norm_dotProduct_sq_le (u v : ι → K) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ normSq u * normSq v := by
  have h : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

variable [DecidableEq ι]

variable (K ι) in
/-- **The unitary group `U_n(K)`**: `U(n)` for `K = ℂ` and `Sp(n)` for `K = ℍ`. -/
abbrev UGroup : Type := unitary (Matrix ι ι K)

omit [NormedAlgebra ℝ K] in
theorem star_mul_val (A : UGroup K ι) : A.1ᴴ * A.1 = 1 := Unitary.star_mul_self_of_mem A.2

omit [NormedAlgebra ℝ K] in
theorem mul_mulVec (A B : UGroup K ι) (v : ι → K) : (A * B).1 *ᵥ v = A.1 *ᵥ B.1 *ᵥ v :=
  (mulVec_mulVec v A.1 B.1).symm

omit [NormedAlgebra ℝ K] in
/-- `U_n(K)` preserves the products `u* v`. -/
theorem star_mulVec_dotProduct (A : UGroup K ι) (u v : ι → K) :
    star (A.1 *ᵥ u) ⬝ᵥ (A.1 *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, star_mul_val, vecMul_one]

theorem normSq_mulVec (A : UGroup K ι) (u : ι → K) : normSq (A.1 *ᵥ u) = normSq u :=
  star_dotProduct_self_eq_iff.1 (star_mulVec_dotProduct A u u)

omit [NormedAlgebra ℝ K] [StarRing K] in
theorem normSq_single (i : ι) (a : K) : normSq (Pi.single i a) = ‖a‖ ^ 2 := by
  rw [normSq, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same]

theorem norm_apply_le (A : UGroup K ι) (i j : ι) : ‖A.1 i j‖ ≤ 1 := by
  have h := normSq_mulVec A (Pi.single j 1)
  rw [mulVec_single_one, normSq_single, norm_one, one_pow] at h
  have h1 := Finset.single_le_sum (f := fun i => ‖A.1.col j i‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h1.trans h.le)

theorem compactSpace_unitary : CompactSpace (UGroup K ι) := by
  refine isCompact_iff_compactSpace (s := (unitary (Matrix ι ι K) : Set (Matrix ι ι K))).1 ?_
  have hs : IsCompact (univ.pi fun _ : ι => univ.pi fun _ : ι => closedBall (0 : K) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hs.of_isClosed_subset ?_ fun A hA i _ j _ => ?_
  · exact isClosed_unitary (R := Matrix ι ι K)
  · exact mem_closedBall_zero_iff.2 (norm_apply_le ⟨A, hA⟩ i j)

instance : CompactSpace (UGroup K ι) := compactSpace_unitary

omit [DecidableEq ι] [StarRing K] in
variable (K ι) in
/-- `A ↦ (v ↦ A v)`, a real linear map from matrices to endomorphisms of `Kⁿ`. -/
def mulVecCLM [FiniteDimensional ℝ K] : Matrix ι ι K →ₗ[ℝ] (ι → K) →L[ℝ] (ι → K) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun := fun v => A *ᵥ v
      map_add' := mulVec_add A
      map_smul' := fun r v => mulVec_smul A r v }
  map_add' A B := by ext1 v; exact add_mulVec A B v
  map_smul' r A := by ext1 v; exact smul_mulVec r A v

variable (K ι) in
/-- **`U_n(K)` is a compact Lie group**, as a closed subgroup of the general linear group of the
real vector space `Kⁿ`. -/
theorem isFiniteDimRealLieGroup_unitary :
    TopologicalGroup.IsFiniteDimRealLieGroup (UGroup K ι) := by
  refine isFiniteDimRealLieGroup_of_faithful (E := ι → K)
    { toFun := fun A => mulVecCLM K ι A.1
      map_one' := by ext1 v; exact one_mulVec v
      map_mul' := fun A B => by ext1 v; exact (mulVec_mulVec v A.1 B.1).symm }
    ((LinearMap.continuous_of_finiteDimensional (mulVecCLM K ι)).comp continuous_subtype_val) ?_
  intro a b h
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h' := congrFun (congrArg (fun f : (ι → K) →L[ℝ] (ι → K) => f (Pi.single j 1)) h) i
  change (a.1 *ᵥ _) i = (b.1 *ᵥ _) i at h'
  rwa [mulVec_single_one, mulVec_single_one] at h'

/-! ### Transitivity -/

omit [DecidableEq ι] [NormedAlgebra ℝ K] in
theorem outer_mulVec (x : ι → K) (c : K) (v : ι → K) (i : ι) :
    ((Matrix.of fun i j => x i * c * star (x j)) *ᵥ v) i = x i * c * (star x ⬝ᵥ v) := by
  rw [mulVec, dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

omit [NormedAlgebra ℝ K] in
theorem outer_combine (x : ι → K) {a b : K} (h : a * (star x ⬝ᵥ x) * b = a + b) :
    (1 - Matrix.of fun i j => x i * a * star (x j)) *
      (1 - Matrix.of fun i j => x i * b * star (x j)) = (1 : Matrix ι ι K) := by
  have h1 : (Matrix.of fun i j => x i * a * star (x j)) *
      (Matrix.of fun i j => x i * b * star (x j)) =
      (Matrix.of fun i j => x i * a * star (x j)) + Matrix.of fun i j => x i * b * star (x j) := by
    ext1 i j
    have h2 := outer_mulVec x a (fun k => x k * b * star (x j)) i
    change _ = x i * a * star (x j) + x i * b * star (x j)
    rw [← add_mul, ← mul_add, ← h]
    refine h2.trans ?_
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]
  abel

/-- **Vectors of equal length lie in one orbit of `U_n(K)`**: if `|u| = |w|`, then some `A`
satisfies `A u = w`, and `A v = v` for every `v` orthogonal to `u - w`. With `x = u - w`
and `s = x* u`, it is `A = 1 - x s⁻¹ x*`. -/
theorem exists_unitary_mulVec_eq {u w : ι → K} (h : normSq u = normSq w) :
    ∃ A : UGroup K ι, A.1 *ᵥ u = w ∧ ∀ v : ι → K, star (u - w) ⬝ᵥ v = 0 → A.1 *ᵥ v = v := by
  replace h := star_dotProduct_self_eq_iff.2 h
  set x := u - w with hx
  set s := star x ⬝ᵥ u with hs
  have hxx : star x ⬝ᵥ x = s + star s := by
    have h1 : star s = star u ⬝ᵥ x := by rw [hs, star_dotProduct, star_star]
    rw [h1, hs, hx, star_sub, sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
    abel
  by_cases h0 : s = 0
  · have h1 : u = w := by
      rw [h0, star_zero, add_zero, star_dotProduct_self, ← map_zero (ofR K),
        ofR_injective.eq_iff, normSq_eq_zero] at hxx
      exact sub_eq_zero.1 hxx
    exact ⟨1, by rw [← h1]; exact one_mulVec u, fun v _ => one_mulVec v⟩
  · have h0' : star s ≠ 0 := star_ne_zero.2 h0
    have e1 : star s⁻¹ * (star x ⬝ᵥ x) * s⁻¹ = star s⁻¹ + s⁻¹ := by
      rw [hxx, star_inv₀, mul_add, add_mul, mul_assoc, mul_inv_cancel₀ h0, mul_one,
        inv_mul_cancel₀ h0', one_mul]
    have e2 : s⁻¹ * (star x ⬝ᵥ x) * star s⁻¹ = s⁻¹ + star s⁻¹ := by
      rw [hxx, star_inv₀, mul_add, add_mul, mul_assoc (s⁻¹) (star s), mul_inv_cancel₀ h0', mul_one,
        inv_mul_cancel₀ h0, one_mul, add_comm]
    have hstar : star (1 - Matrix.of fun i j => x i * s⁻¹ * star (x j)) =
        1 - Matrix.of fun i j => x i * star s⁻¹ * star (x j) := by
      rw [star_sub, star_one, star_eq_conjTranspose]
      congr 1
      ext1 i j
      simp [conjTranspose_apply, mul_assoc]
    refine ⟨⟨1 - Matrix.of fun i j => x i * s⁻¹ * star (x j), Unitary.mem_iff.2 ⟨?_, ?_⟩⟩, ?_,
      fun v hv => ?_⟩
    · rw [hstar]; exact outer_combine x e1
    · rw [hstar]; exact outer_combine x e2
    · funext i
      change ((1 - Matrix.of fun i j => x i * s⁻¹ * star (x j)) *ᵥ u) i = w i
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, outer_mulVec, ← hs, mul_assoc,
        inv_mul_cancel₀ h0, mul_one, hx, Pi.sub_apply, sub_sub_cancel]
    · funext i
      change ((1 - Matrix.of fun i j => x i * s⁻¹ * star (x j)) *ᵥ v) i = v i
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, outer_mulVec, hv, mul_zero, sub_zero]

/-- **Pairs with equal Gram matrices lie in one orbit of `U_n(K)`.** -/
theorem exists_unitary_pair {u v u' v' : ι → K} (hu : normSq u = normSq u')
    (hv : normSq v = normSq v') (huv : star u ⬝ᵥ v = star u' ⬝ᵥ v') :
    ∃ A : UGroup K ι, A.1 *ᵥ u = u' ∧ A.1 *ᵥ v = v' := by
  obtain ⟨A, hA, -⟩ := exists_unitary_mulVec_eq hu
  obtain ⟨B, hB, hB'⟩ := exists_unitary_mulVec_eq (u := A.1 *ᵥ v) (w := v')
    ((normSq_mulVec A v).trans hv)
  refine ⟨B * A, ?_, by rw [mul_mulVec, hB]⟩
  rw [mul_mulVec, hA]
  refine hB' u' ?_
  rw [star_dotProduct, dotProduct_sub, ← huv, ← hA, star_mulVec_dotProduct, sub_self, star_zero]

end Lie

/-! ### Isotropy groups of vectors -/

section Stab

variable {r : ℕ}

variable (K r) in
/-- The vector space `Kⁿ = K² × Kʳ`. -/
abbrev Vec : Type := Fin 2 ⊕ Fin r → K

variable (K r) in
/-- **The group `U_n(K)`**, `n = r + 2`. -/
abbrev Un : Type := UGroup K (Fin 2 ⊕ Fin r)

variable (K r) in
/-- The first two basis vectors of `Kⁿ`. -/
def baseVec (i : Fin 2) : Vec K r := Pi.single (Sum.inl i) 1

/-- **The isotropy group of a vector** `v ∈ Kⁿ`. -/
def vecStab (v : Vec K r) : Subgroup (Un K r) where
  carrier := {A | A.1 *ᵥ v = v}
  mul_mem' {A B} hA hB := by
    change (A * B).1 *ᵥ v = v
    rw [mul_mulVec, hB, hA]
  one_mem' := one_mulVec v
  inv_mem' {A} hA := by
    change (A⁻¹).1 *ᵥ v = v
    conv_lhs => rw [← show A.1 *ᵥ v = v from hA]
    rw [← mul_mulVec, inv_mul_cancel]
    exact one_mulVec v

omit [NormedAlgebra ℝ K] in
theorem mem_vecStab {v : Vec K r} {A : Un K r} : A ∈ vecStab v ↔ A.1 *ᵥ v = v := Iff.rfl

omit [NormedAlgebra ℝ K] in
theorem isClosed_vecStab (v : Vec K r) : IsClosed (vecStab v : Set (Un K r)) :=
  isClosed_eq (continuous_subtype_val.matrix_mulVec continuous_const) continuous_const

omit [NormedAlgebra ℝ K] in
/-- Conjugating the isotropy group of `v` by `c` gives the isotropy group of `c v`. -/
theorem vecStab_map_conj (c : Un K r) (v : Vec K r) :
    (vecStab v).map (MulAut.conj c).toMonoidHom = vecStab (c.1 *ᵥ v) := by
  ext g
  rw [mem_map_conj_iff, mem_vecStab, mem_vecStab, ← mul_mulVec]
  have h (x y : Vec K r) : (c⁻¹).1 *ᵥ x = y ↔ x = c.1 *ᵥ y := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, ← mul_mulVec, mul_inv_cancel]
      exact (one_mulVec x).symm
    · rw [h, ← mul_mulVec, inv_mul_cancel]
      exact one_mulVec y
  rw [mul_assoc, mul_mulVec, h]

variable (K r) in
/-- **The subgroup `U_{n-1}(K)`**: the isotropy group of `e₀`. -/
def stabOne : Subgroup (Un K r) := vecStab (baseVec K r 0)

variable (K r) in
/-- **The subgroup `U_{n-2}(K)`**: the isotropy group of `e₀` and `e₁`. -/
def stabTwo : Subgroup (Un K r) := vecStab (baseVec K r 0) ⊓ vecStab (baseVec K r 1)

omit [NormedAlgebra ℝ K] in
theorem stabTwo_le_one : stabTwo K r ≤ stabOne K r := inf_le_left

omit [NormedAlgebra ℝ K] in
theorem isClosed_stabOne : IsClosed (stabOne K r : Set (Un K r)) := isClosed_vecStab _

omit [NormedAlgebra ℝ K] in
theorem isClosed_stabTwo : IsClosed (stabTwo K r : Set (Un K r)) :=
  (isClosed_vecStab _).inter (isClosed_vecStab _)

/-- The diagonal matrix with a unit scalar `q` at `e_k` and `1` elsewhere. -/
def diagU (k : Fin 2 ⊕ Fin r) (q : sphere (0 : K) 1) : Un K r :=
  ⟨diagonal fun i => if i = k then (q : K) else 1, by
    have hq : ‖(q : K)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    have h1 := star_mul_self (q : K)
    have h2 := mul_star_self (q : K)
    rw [hq, one_pow, map_one] at h1 h2
    rw [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    constructor <;>
    · convert diagonal_one with i
      by_cases h : i = k
      · simp [h, h1, h2]
      · simp [h]⟩

theorem diagU_mulVec (k : Fin 2 ⊕ Fin r) (q : sphere (0 : K) 1) (v : Vec K r) (i : Fin 2 ⊕ Fin r) :
    ((diagU k q).1 *ᵥ v) i = (if i = k then (q : K) else 1) * v i :=
  mulVec_diagonal _ _ _

theorem diagU_mem {k : Fin 2 ⊕ Fin r} {j : Fin 2} (h : Sum.inl j ≠ k) (q : sphere (0 : K) 1) :
    diagU k q ∈ vecStab (baseVec K r j) := by
  rw [mem_vecStab]
  funext i
  rw [diagU_mulVec, baseVec]
  by_cases hi : i = k
  · subst hi; simp [h.symm]
  · simp [hi]

/-- A coordinate `v_k` vanishes if `v` is fixed by `diag(1, …, -1, …, 1)` with `-1` at `e_k`. -/
theorem apply_eq_zero_of_diagU_mem {k : Fin 2 ⊕ Fin r} {v : Vec K r}
    (hv : diagU k (-1) ∈ vecStab v) : v k = 0 := by
  have h := congrFun (mem_vecStab.1 hv) k
  rw [diagU_mulVec] at h
  simp only [↓reduceIte] at h
  change (-1 : K) * v k = v k at h
  rw [neg_one_mul] at h
  have h2 : (2 : ℝ) • v k = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [NormedAlgebra ℝ K] in
theorem apply_of_mem_vecStab {A : Un K r} {k : Fin 2} (hA : A ∈ vecStab (baseVec K r k))
    (i : Fin 2 ⊕ Fin r) : A.1 i (Sum.inl k) = baseVec K r k i := by
  have := congrFun (mem_vecStab.1 hA) i
  rwa [baseVec, mulVec_single_one] at this

/-- **The vectors fixed by `U_{n-2}(K)` are the vectors of `K² × 0`.** -/
theorem stabTwo_le_iff {v : Vec K r} : stabTwo K r ≤ vecStab v ↔ ∀ j, v (Sum.inr j) = 0 := by
  constructor
  · exact fun hv j => apply_eq_zero_of_diagU_mem
      (hv ⟨diagU_mem (by simp) _, diagU_mem (by simp) _⟩)
  · intro hv A hA
    rw [mem_vecStab]
    have h (i j) : A.1 i (Sum.inl j) = baseVec K r j i := by
      fin_cases j
      · exact apply_of_mem_vecStab hA.1 i
      · exact apply_of_mem_vecStab hA.2 i
    funext i
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [hv, mul_zero, Finset.sum_const_zero, add_zero, h]
    rcases i with i | i
    · simp [baseVec, Pi.single_apply]
    · simp [hv, baseVec]

/-- **The vectors fixed by `U_{n-1}(K)` are the multiples of `e₀`.** -/
theorem stabOne_le_iff {v : Vec K r} : stabOne K r ≤ vecStab v ↔ ∀ k ≠ Sum.inl 0, v k = 0 := by
  constructor
  · exact fun hv k hk => apply_eq_zero_of_diagU_mem (hv (diagU_mem hk.symm _))
  · intro hv A hA
    rw [mem_vecStab]
    funext i
    rw [mulVec, dotProduct, Finset.sum_eq_single (Sum.inl 0)
      (fun k _ hk => by rw [hv k hk, mul_zero])
      (by simp), apply_of_mem_vecStab hA]
    by_cases h : i = Sum.inl 0
    · simp [h, baseVec]
    · simp [h, hv i h, baseVec]

end Stab

end UnitaryKnot

end TopComb
