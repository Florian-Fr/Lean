module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TopComb.MassAssignments.PolynomialPartitions

/-!
# The bundle of homogeneous polynomial functions

Let `F` be a vector bundle over a space `X`, given as a continuous family of orthogonal projections
`P_b` of a Euclidean space `V` of dimension `N`. The homogeneous polynomial functions of degree `d`
on the fibres of `F` form a vector bundle `P^d(F)`, the dual of the symmetric power. As a family of
projections it is the bundle of the symmetric tensors in the tensor power `F^{⊗d}`, a subbundle of
the trivial bundle with fibre `ℝ^(N^d)`.

* `TopComb.MassAssignments.polyBundle F d`: the bundle `P^d(F)`;
* `TopComb.MassAssignments.polyBundleFiberEquiv`: its fibre over `b` is the space of homogeneous
  polynomial functions of degree `d` on `F_b`;
* `TopComb.MassAssignments.hasRank_polyBundle`: the rank is `(n + d - 1).choose d` if `F` has the
  rank `n`;
* `TopComb.MassAssignments.polyBundleEmbedding`: a subbundle of `P^d(F)` has an embedding in the
  sense of `TopComb.MassAssignments.PolynomialEmbedding`, so that the results on partitions by
  homogeneous polynomials apply to all subbundles of the bundles `P^d(F)`:
  `TopComb.MassAssignments.exists_regionIntegral_eq_of_le_polyBundle`,
  `TopComb.MassAssignments.exists_measure_le_of_le_polyBundle`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.1.
-/

@[expose] public section

noncomputable section

open Set Module Function
open scoped RealInnerProductSpace Matrix

namespace TopComb.MassAssignments

/-! ### Tensors and polynomials -/

section Tensors

variable {ι : Type*} [Fintype ι] {d : ℕ}

omit [Fintype ι] in
/-- Two families with the same number of members of every kind differ by a permutation. -/
theorem exists_perm_of_sum_single_eq [DecidableEq ι] {I J : Fin d → ι}
    (h : ∑ a, Finsupp.single (I a) 1 = ∑ a, (Finsupp.single (J a) 1 : ι →₀ ℕ)) :
    ∃ σ : Equiv.Perm (Fin d), J ∘ σ = I := by
  have hcard (i : ι) : Fintype.card {a // I a = i} = Fintype.card {a // J a = i} := by
    have h1 := DFunLike.congr_fun h i
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype] using h1
  let e (i : ι) := Fintype.equivOfCardEq (hcard i)
  refine ⟨(Equiv.sigmaFiberEquiv I).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv J)), funext fun a => ?_⟩
  exact (e (I a) ⟨a, rfl⟩).2

/-- **Symmetric tensors are determined by their polynomials.** -/
theorem eq_zero_of_symmetric {T : (Fin d → ι) → ℝ}
    (hT : ∀ (σ : Equiv.Perm (Fin d)) I, T (I ∘ σ) = T I)
    (h : ∀ x : ι → ℝ, ∑ I, T I * ∏ a, x (I a) = 0) : T = 0 := by
  classical
  let ty (I : Fin d → ι) : ι →₀ ℕ := ∑ a, Finsupp.single (I a) 1
  let q : MvPolynomial ι ℝ := ∑ I, MvPolynomial.monomial (ty I) (T I)
  have hq : q = 0 := MvPolynomial.funext fun x => by
    rw [map_zero, ← h x, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← mul_one (T I), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.eval_C, mul_one,
      MvPolynomial.monomial_sum_one, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => MvPolynomial.eval_X _)
  funext I₀
  have h1 : ∑ I, (if ty I = ty I₀ then T I else 0) = 0 := by
    have h2 := congrArg (fun p => p.coeff (ty I₀)) hq
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] using h2
  have h3 : ∑ I, (if ty I = ty I₀ then T I else 0) =
      (Finset.univ.filter fun I => ty I = ty I₀).card • T I₀ := by
    rw [← Finset.sum_filter, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨σ, rfl⟩ := exists_perm_of_sum_single_eq (Finset.mem_filter.1 hI).2
    exact hT σ I₀
  rw [h3, smul_eq_zero] at h1
  refine h1.resolve_left (Finset.card_ne_zero.2 ⟨I₀, ?_⟩)
  simp

/-- The symmetrized tensor power of a matrix. -/
def symPower (d : ℕ) (P : Matrix ι ι ℝ) : Matrix (Fin d → ι) (Fin d → ι) ℝ :=
  fun I J => (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∏ a, P (I (σ a)) (J a)

omit [Fintype ι] in
theorem continuous_symPower : Continuous (symPower (ι := ι) d) := by
  unfold symPower
  fun_prop

omit [Fintype ι] in
theorem transpose_symPower {P : Matrix ι ι ℝ} (hP : Pᵀ = P) : (symPower d P)ᵀ = symPower d P := by
  have hP' (i j) : P i j = P j i := congrFun (congrFun hP j) i
  ext I J
  rw [Matrix.transpose_apply, symPower, symPower]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun a => ?_
  simp [hP' (J (σ a))]

/-- A sum over families of a product with one factor for each member. -/
private theorem sum_prod_eq (f : Fin d → ι → ℝ) :
    ∑ J : Fin d → ι, ∏ a, f a (J a) = ∏ a, ∑ i, f a i := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem sum_comp_perm (f : (Fin d → ι) → ℝ) (τ : Equiv.Perm (Fin d)) :
    ∑ J : Fin d → ι, f (J ∘ τ) = ∑ J, f J :=
  Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl ι)) _ _ fun _ => rfl

private theorem sum_mul_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : α → γ → ℝ) (B : β → γ → ℝ) :
    ∑ J, (∑ σ, A σ J) * ∑ τ, B τ J = ∑ σ, ∑ τ, ∑ J, A σ J * B τ J := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm

private theorem inv_factorial_mul (d : ℕ) (x : ℝ) :
    (d.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin d), x = x := by
  have hd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hd]

theorem symPower_mul_self {P : Matrix ι ι ℝ} (hP : P * P = P) :
    symPower d P * symPower d P = symPower d P := by
  ext I K
  have key (σ τ : Equiv.Perm (Fin d)) :
      ∑ J : Fin d → ι, (∏ a, P (I (σ a)) (J a)) * ∏ a, P (J (τ a)) (K a) =
        ∏ a, P (I ((σ * τ) a)) (K a) := by
    have h1 (J : Fin d → ι) : (∏ a, P (I (σ a)) (J a)) * ∏ a, P (J (τ a)) (K a) =
        ∏ a, P (I ((σ * τ) a)) ((J ∘ τ) a) * P ((J ∘ τ) a) (K a) := by
      rw [Finset.prod_mul_distrib]
      exact congrArg (· * _) (Fintype.prod_equiv τ _ _ fun a => rfl).symm
    simp_rw [h1]
    rw [sum_comp_perm fun J : Fin d → ι => ∏ a, P (I ((σ * τ) a)) (J a) * P (J a) (K a),
      sum_prod_eq fun a j => P (I ((σ * τ) a)) j * P j (K a)]
    exact Finset.prod_congr rfl fun a _ => congrFun (congrFun hP _) _
  have h2 : ∑ J : Fin d → ι, (∑ σ : Equiv.Perm (Fin d), ∏ a, P (I (σ a)) (J a)) *
      ∑ τ : Equiv.Perm (Fin d), ∏ a, P (J (τ a)) (K a) =
        ∑ _τ : Equiv.Perm (Fin d), ∑ σ : Equiv.Perm (Fin d), ∏ a, P (I (σ a)) (K a) := by
    rw [sum_mul_sum_comm fun (σ : Equiv.Perm (Fin d)) (J : Fin d → ι) => ∏ a, P (I (σ a)) (J a),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [key]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl
  rw [Matrix.mul_apply]
  simp only [symPower]
  simp_rw [mul_mul_mul_comm]
  rw [← Finset.mul_sum, h2, mul_assoc, inv_factorial_mul]

/-- The polynomial of the image of a tensor under the symmetrized power of a matrix. -/
theorem sum_symPower_mulVec (P : Matrix ι ι ℝ) (T : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    ∑ I, (symPower d P *ᵥ T) I * ∏ a, x (I a) = ∑ J, T J * ∏ a, ∑ i, P i (J a) * x i := by
  have key (σ : Equiv.Perm (Fin d)) (J : Fin d → ι) :
      ∑ I : Fin d → ι, (∏ a, P (I (σ a)) (J a)) * ∏ a, x (I a) = ∏ a, ∑ i, P i (J a) * x i := by
    have h1 (I : Fin d → ι) : (∏ a, P (I (σ a)) (J a)) * ∏ a, x (I a) =
        ∏ a, P ((I ∘ σ) a) (J a) * x ((I ∘ σ) a) := by
      rw [Finset.prod_mul_distrib]
      exact congrArg (_ * ·) (Fintype.prod_equiv σ _ _ fun a => rfl).symm
    simp_rw [h1]
    rw [sum_comp_perm fun I : Fin d → ι => ∏ a, P (I a) (J a) * x (I a),
      sum_prod_eq fun a i => P i (J a) * x i]
  have h2 (J : Fin d → ι) : ∑ I, symPower d P I J * ∏ a, x (I a) =
      ∏ a, ∑ i, P i (J a) * x i := by
    simp only [symPower]
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [key]
    exact inv_factorial_mul d _
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

/-- The image of the symmetrized power consists of symmetric tensors. -/
theorem symPower_mulVec_comp_perm (P : Matrix ι ι ℝ) (T : (Fin d → ι) → ℝ)
    (τ : Equiv.Perm (Fin d)) (I : Fin d → ι) :
    (symPower d P *ᵥ T) (I ∘ τ) = (symPower d P *ᵥ T) I := by
  simp only [Matrix.mulVec, dotProduct, symPower]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 2
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

end Tensors

/-! ### The bundle -/

section Bundle

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (F : ProjectionBundle X V) (d : ℕ)

/-- The matrix of the projection to a fibre, for an orthonormal basis. -/
def prMatrix (b : X) : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
  fun i j => ⟪stdOrthonormalBasis ℝ V i, F.pr b (stdOrthonormalBasis ℝ V j)⟫

theorem continuous_prMatrix : Continuous (prMatrix F) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    continuous_const.inner (F.pr.continuous.clm_apply continuous_const)

theorem sum_prMatrix_mul (b : X) (j : Fin (finrank ℝ V)) (x : V) :
    ∑ i, prMatrix F b i j * (stdOrthonormalBasis ℝ V).repr x i =
      (stdOrthonormalBasis ℝ V).repr (F.pr b x) j := by
  let e := stdOrthonormalBasis ℝ V
  have h1 : ⟪F.pr b (e j), x⟫ = ∑ i, ⟪F.pr b (e j), e i⟫ * ⟪e i, x⟫ :=
    (e.sum_inner_mul_inner _ _).symm
  rw [e.repr_apply_apply, ← F.symm, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prMatrix, e.repr_apply_apply, real_inner_comm]

theorem transpose_prMatrix (b : X) : (prMatrix F b)ᵀ = prMatrix F b := by
  ext i j
  rw [Matrix.transpose_apply, prMatrix, prMatrix, ← F.symm, real_inner_comm]

theorem prMatrix_mul_self (b : X) : prMatrix F b * prMatrix F b = prMatrix F b := by
  ext i k
  rw [Matrix.mul_apply]
  have h1 := sum_prMatrix_mul F b i (F.pr b (stdOrthonormalBasis ℝ V k))
  rw [F.idem, OrthonormalBasis.repr_apply_apply] at h1
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
  rw [OrthonormalBasis.repr_apply_apply]
  exact congrArg (· * _) (congrFun (congrFun (transpose_prMatrix F b) j) i)

/-- **The bundle `P^d(F)` of the homogeneous polynomial functions** of degree `d` on the fibres of
`F`, as the bundle of the symmetric tensors in the tensor powers of the fibres. The tensor `T` with
the coordinates `T I`, `I : Fin d → Fin N`, gives the polynomial `∑ I, T I ∏ a, x (I a)` in the
coordinates for an orthonormal basis of `V`; see `polyBundleFiberEquiv`. -/
def polyBundle : ProjectionBundle X (EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V))) where
  pr := ⟨fun b => Matrix.toEuclideanCLM (𝕜 := ℝ) (symPower d (prMatrix F b)),
    (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (n := Fin d → Fin (finrank ℝ V))).toAlgEquiv.toLinearMap).comp
        (continuous_symPower.comp (continuous_prMatrix F))⟩
  idem b T := by
    refine WithLp.ofLp_injective 2 ?_
    change symPower d (prMatrix F b) *ᵥ (symPower d (prMatrix F b) *ᵥ T.ofLp) =
      symPower d (prMatrix F b) *ᵥ T.ofLp
    rw [Matrix.mulVec_mulVec, symPower_mul_self (prMatrix_mul_self F b)]
  symm b S T := by
    have h1 : star (Matrix.toEuclideanCLM (𝕜 := ℝ) (symPower d (prMatrix F b))) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (symPower d (prMatrix F b)) := by
      rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        transpose_symPower (transpose_prMatrix F b)]
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (symPower d (prMatrix F b)) S, T⟫ =
      ⟪S, Matrix.toEuclideanCLM (𝕜 := ℝ) (symPower d (prMatrix F b)) T⟫
    nth_rw 1 [← h1]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem ofLp_polyBundle_pr (b : X) (T : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V))) :
    ((polyBundle F d).pr b T).ofLp = symPower d (prMatrix F b) *ᵥ T.ofLp := rfl

variable (V) in
/-- The homogeneous polynomial function on `V` given by a tensor. -/
def tensorPoly : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V)) →ₗ[ℝ] homPoly V d where
  toFun T := ⟨fun x => ∑ I, T I * ∏ a, (stdOrthonormalBasis ℝ V).repr x (I a), by
    refine ⟨∑ I, T I • (MultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compLinearMap fun a =>
      (stdOrthonormalBasis ℝ V).toBasis.coord (I a), fun x => ?_⟩
    simp [OrthonormalBasis.repr_apply_apply]⟩
  map_add' S T := Subtype.ext (funext fun x => by simp [add_mul, Finset.sum_add_distrib])
  map_smul' c T := Subtype.ext (funext fun x => by simp [Finset.mul_sum, mul_assoc])

variable {d}

theorem tensorPoly_apply (T : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V))) (x : V) :
    (tensorPoly V d T : V → ℝ) x = ∑ I, T I * ∏ a, (stdOrthonormalBasis ℝ V).repr x (I a) := rfl

/-- The polynomial of the projection of a tensor is the composition with the projection. -/
theorem tensorPoly_pr (b : X) (T : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V))) (x : V) :
    (tensorPoly V d ((polyBundle F d).pr b T) : V → ℝ) x =
      (tensorPoly V d T : V → ℝ) (F.pr b x) := by
  rw [tensorPoly_apply, tensorPoly_apply]
  refine (sum_symPower_mulVec _ _ _).trans (Finset.sum_congr rfl fun J _ => ?_)
  exact congrArg _ (Finset.prod_congr rfl fun a _ => sum_prMatrix_mul F b (J a) x)

/-- A tensor of the fibre over `b` is determined by the values of its polynomial on `F_b`. -/
theorem eq_zero_of_mem_polyBundle {b : X} {T : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V))}
    (hT : T ∈ (polyBundle F d).fiber b)
    (h : ∀ x ∈ F.fiber b, (tensorPoly V d T : V → ℝ) x = 0) : T = 0 := by
  have hT' := (polyBundle F d).mem_fiber.1 hT
  have hsym (σ : Equiv.Perm (Fin d)) (I : Fin d → Fin (finrank ℝ V)) :
      T.ofLp (I ∘ σ) = T.ofLp I := by
    rw [← hT', ofLp_polyBundle_pr]
    exact symPower_mulVec_comp_perm _ _ σ I
  refine WithLp.ofLp_injective 2 (eq_zero_of_symmetric hsym fun x => ?_)
  have h1 := h _ (F.pr_mem b ((stdOrthonormalBasis ℝ V).repr.symm (WithLp.toLp 2 x)))
  rw [← tensorPoly_pr, hT', tensorPoly_apply] at h1
  simpa using h1

theorem continuous_tensorPoly :
    Continuous fun z : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V)) × V =>
      (tensorPoly V d z.1 : V → ℝ) z.2 := by
  simp only [tensorPoly_apply]
  have h (i) : Continuous fun x : V => (stdOrthonormalBasis ℝ V).repr x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (stdOrthonormalBasis ℝ V).repr.continuous
  refine continuous_finsetSum _ fun I _ => Continuous.mul ?_ ?_
  · exact (EuclideanSpace.proj (𝕜 := ℝ) I).continuous.comp continuous_fst
  · exact continuous_finsetProd _ fun a _ => (h (I a)).comp continuous_snd

/-- **The fibres of `P^d(F)`.** The fibre over `b` of the bundle `polyBundle F d` is the space of
the homogeneous polynomial functions of degree `d` on the fibre `F_b`. -/
def polyBundleFiberEquiv (b : X) :
    (polyBundle F d).fiber b ≃ₗ[ℝ] homPoly (F.fiber b) d := by
  refine LinearEquiv.ofBijective
    { toFun (T : (polyBundle F d).fiber b) :=
        ⟨fun x : F.fiber b => (tensorPoly V d T.1 : V → ℝ) x,
          homPoly_comp (tensorPoly V d T.1).2 (F.fiber b).subtype⟩
      map_add' S T := Subtype.ext (funext fun x => by simp)
      map_smul' c T := Subtype.ext (funext fun x => by simp) } ⟨?_, fun f => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun T hT => Subtype.ext ?_
    exact eq_zero_of_mem_polyBundle F T.2 fun x hx =>
      congrFun (congrArg Subtype.val hT) (⟨x, hx⟩ : F.fiber b)
  · -- The composition with the projection to the fibre is a polynomial function on `V`.
    let L : V →ₗ[ℝ] F.fiber b := (F.pr b).toLinearMap.codRestrict (F.fiber b) (F.pr_mem b)
    obtain ⟨B, hB⟩ := homPoly_comp f.2 L
    let e := (stdOrthonormalBasis ℝ V).toBasis
    let T : EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V)) :=
      WithLp.toLp 2 fun I => B fun a => e (I a)
    have hT (x : V) : (tensorPoly V d T : V → ℝ) x = (f : F.fiber b → ℝ) (L x) := by
      have h1 : (fun _ : Fin d => x) = fun _ => ∑ i, e.repr x i • e i := by rw [e.sum_repr]
      refine Eq.trans ?_ (hB x).symm
      rw [h1, B.map_sum, tensorPoly_apply]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [B.map_smul_univ (fun a => e.repr x (I a)) fun a => e (I a), smul_eq_mul, mul_comm]
      rfl
    refine ⟨⟨(polyBundle F d).pr b T, (polyBundle F d).pr_mem b T⟩,
      Subtype.ext (funext fun x => ?_)⟩
    change (tensorPoly V d ((polyBundle F d).pr b T) : V → ℝ) x = (f : F.fiber b → ℝ) x
    rw [tensorPoly_pr, hT]
    refine congrArg _ (Subtype.ext ?_)
    change F.pr b (F.pr b x) = x
    rw [F.idem, F.mem_fiber.1 x.2]

@[simp] theorem polyBundleFiberEquiv_apply (b : X) (T : (polyBundle F d).fiber b)
    (x : F.fiber b) :
    (polyBundleFiberEquiv F b T : F.fiber b → ℝ) x = (tensorPoly V d T.1 : V → ℝ) x := rfl

/-- **The rank of `P^d(F)`** is `(n + d - 1).choose d` if `F` has the rank `n`. -/
theorem hasRank_polyBundle {n : ℕ} (hF : F.HasRank n) :
    (polyBundle F d).HasRank ((n + d - 1).choose d) := fun b => by
  rw [(polyBundleFiberEquiv F b).finrank_eq, finrank_homPoly, hF b]

end Bundle

section Embedding

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : ProjectionBundle X V} {d : ℕ}

/-- **Subbundles of `P^d(F)`.** The inclusion of a subbundle of the bundle of homogeneous polynomial
functions as an embedding in the sense of `PolynomialEmbedding`. -/
def polyBundleEmbedding {E : ProjectionBundle X (EuclideanSpace ℝ (Fin d → Fin (finrank ℝ V)))}
    (hE : ∀ b, E.fiber b ≤ (polyBundle F d).fiber b) : PolynomialEmbedding F E d where
  toFun _ := tensorPoly V d
  continuous_toFun := continuous_tensorPoly.comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  injective b _ hw h := eq_zero_of_mem_polyBundle F (hE b hw) h

variable [MeasurableSpace V] [BorelSpace V] {κ : Type} [Fintype κ] [DecidableEq κ] {δ : κ → ℕ}
  {E : ∀ r, ProjectionBundle X (EuclideanSpace ℝ (Fin (δ r) → Fin (finrank ℝ V)))}
  {ι : Type*} [Fintype ι] {Y : Type} [TopologicalSpace Y]

/-- **Equipartitions by polynomials from subbundles of `P^d(F)`.** Let `E r`, `r ∈ κ`, be finitely
many subbundles of the bundles `P^{δ r}(F)` of homogeneous polynomial functions, let `φ i`, `i ∈ ι`,
be continuous functions on the sphere bundle `S(F)`, and let `Y` be a space with maps `f : Y → X`
and `g r : Y → P(E r)` over `X`, for instance the fibre product of the projective bundles `P(E r)`.
If the power `|ι|` of the product `∏_{S ≠ ∅} ∑_{r ∈ S} x r` of the pulled back classes is not zero
in `H*(Y; 𝔽₂)`, then for some `y` and nonzero polynomials that span the lines `g r y` the
`2 ^ |κ|` integrals of each `φ i` over the parts of `S(F_{f y})` are equal.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.1. -/
theorem exists_regionIntegral_eq_of_le_polyBundle
    (hE : ∀ r b, (E r).fiber b ≤ (polyBundle F (δ r)).fiber b) (φ : ι → C(F.Sph, ℝ)) (f : C(Y, X))
    (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, Height.pullRing (g r) (E r).tautRing) ^ Fintype.card ι ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧ ∀ i (ε : κ → ℤˣ),
      regionIntegral (φ i) (f y) (fun r z => (tensorPoly V (δ r) (u r).vec : V → ℝ) z.vec) ε =
        1 / 2 ^ Fintype.card κ * sphereIntegral (φ i) (f y) :=
  exists_polynomial_regionIntegral_eq (fun r => polyBundleEmbedding (hE r)) φ f g hg hne

/-- **Partitions of measures by polynomials from subbundles of `P^d(F)`.** The statement for weakly
continuous families of finite measures on the spheres `S(F_b)`, considered as measures on the unit
sphere of `V`: each of the `2 ^ |κ|` parts has at most the part `2 ^ (-|κ|)` of each measure.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.3. -/
theorem exists_measure_le_of_le_polyBundle
    (hE : ∀ r b, (E r).fiber b ≤ (polyBundle F (δ r)).fiber b)
    (μ : ι → X → MeasureTheory.Measure (Metric.sphere (0 : V) 1))
    [∀ i b, MeasureTheory.IsFiniteMeasure (μ i b)]
    (hμ : ∀ i (φ : C(Metric.sphere (0 : V) 1, ℝ)), Continuous fun b => ∫ z, φ z ∂μ i b)
    (f : C(Y, X)) (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, Height.pullRing (g r) (E r).tautRing) ^ Fintype.card ι ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧ (∀ r, (u r).pt = f y) ∧
      ∀ i (ε : κ → ℤˣ),
        μ i (f y) {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * (tensorPoly V (δ r) (u r).vec : V → ℝ) z} ≤
          μ i (f y) univ / 2 ^ Fintype.card κ :=
  exists_polynomial_measure_le (fun r => polyBundleEmbedding (hE r)) μ hμ f g hg hne

end Embedding

end TopComb.MassAssignments
