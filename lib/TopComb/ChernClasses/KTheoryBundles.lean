module

public import TopComb.ChernClasses.PowerSums
public import TopComb.KTheory.Pull

/-!
# Power sums on the K-theory of a space

A continuous family `P` of projection matrices, as in `TopComb.KTheory`, defines a complex vector
bundle in the sense of `ComplexProjectionBundle`: the fibre over `x` is the range of `P x`. The
power sums of these bundles are additive, and they define homomorphisms `K(X) → H^{2k}(X; R)` for a
connected space `X`.

* `KTheory.Proj.toBundle`: the bundle of a family of projection matrices;
* `KTheory.MvNEquiv.fiberMap`: equivalent families have isomorphic bundles;
* `ComplexProjectionBundle.toProj`, `ComplexProjectionBundle.toProjMap`: every bundle is isomorphic
  to the bundle of a family of projection matrices;
* `KTheory.kPowerSum R k`: **the power sum** `s_k : K(X) → H^{2k}(X; R)`, with
  `KTheory.kPowerSum_toK` and naturality `KTheory.kPowerSum_pull`;
* `ComplexProjectionBundle.exists_stable_trivialization`: a bundle whose class in `K(X)` is an
  integer is stably trivial.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix Module
open scoped Kronecker

namespace TopComb

/-! ### Matrices as operators -/

/-- The operator `ℂ^n → ℂ^m` of a matrix. -/
def matrixOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Matrix m n ℂ →ₗ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m) :=
  LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ toEuclideanLin.toLinearMap

section MatrixOp

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]

omit [DecidableEq m] in
theorem ofLp_matrixOp (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    WithLp.ofLp (matrixOp A v) = A *ᵥ WithLp.ofLp v := rfl

omit [DecidableEq m] in
theorem continuous_matrixOp : Continuous (matrixOp (m := m) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional _

theorem matrixOp_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    matrixOp (A * B) v = matrixOp A (matrixOp B v) :=
  WithLp.ofLp_injective 2 (by rw [ofLp_matrixOp, ofLp_matrixOp, ofLp_matrixOp, mulVec_mulVec])

theorem inner_matrixOp (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) (w : EuclideanSpace ℂ m) :
    inner ℂ (matrixOp A v) w = inner ℂ v (matrixOp Aᴴ w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_matrixOp, ofLp_matrixOp, star_mulVec, dotProduct_comm, ← dotProduct_mulVec,
    dotProduct_comm]

end MatrixOp

namespace KTheory

open ComplexProjectionBundle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N M : ℕ}

/-! ### The bundle of a family of projection matrices -/

/-- **The complex vector bundle of a family of projection matrices.** -/
def Proj.toBundle (P : Proj X N) : ComplexProjectionBundle X (EuclideanSpace ℂ (Fin N)) where
  pr := ⟨fun x ↦ matrixOp (P x), continuous_matrixOp.comp P.continuous⟩
  idem x v := by
    change matrixOp (P x) (matrixOp (P x) v) = matrixOp (P x) v
    rw [← matrixOp_mul, P.mul_self]
  symm x v w := by
    change inner ℂ (matrixOp (P x) v) w = inner ℂ v (matrixOp (P x) w)
    rw [inner_matrixOp, P.conjTranspose_eq]

theorem Proj.mem_fiber_toBundle (P : Proj X N) {x : X} {v : EuclideanSpace ℂ (Fin N)} :
    v ∈ P.toBundle.fiber x ↔ matrixOp (P x) v = v := ComplexProjectionBundle.mem_fiber _

/-- Equivalent families of projection matrices have isomorphic bundles. -/
theorem MvNEquiv.fiberMap {P : Proj X N} {Q : Proj X M} (h : MvNEquiv P Q) :
    Nonempty (FiberMap (.id X) P.toBundle Q.toBundle) := by
  obtain ⟨-, -, v, hv, h₁, h₂⟩ := h
  refine ⟨⟨⟨fun x ↦ matrixOp (v x), continuous_matrixOp.comp hv⟩, fun x w hw ↦ ?_,
    fun x w hw h0 ↦ ?_⟩⟩
  · refine (Q.mem_fiber_toBundle).2 ?_
    change matrixOp (Q x) (matrixOp (v x) w) = matrixOp (v x) w
    rw [← h₂, ← matrixOp_mul, Matrix.mul_assoc, matrixOp_mul, h₁, P.mem_fiber_toBundle.1 hw]
  · change matrixOp (v x) w = 0 at h0
    rw [← P.mem_fiber_toBundle.1 hw, ← h₁, matrixOp_mul, h0, map_zero]

/-- The rank of the bundle is the rank of the matrices. -/
theorem Proj.finrank_fiber_toBundle (P : Proj X N) (x : X) :
    finrank ℂ (P.toBundle.fiber x) = (P x).rank := by
  rw [Matrix.rank_eq_finrank_range_toLin (P x) (PiLp.basisFun 2 ℂ (Fin N))
    (PiLp.basisFun 2 ℂ (Fin N)), ← toLpLin_eq_toLin]
  rfl

/-! ### Direct sums and tensor products -/

/-- The juxtaposition `ℂ^N ⊕ ℂ^M → ℂ^{N + M}`. -/
def appendOp (N M : ℕ) : WithLp 2 (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin M)) →L[ℂ]
    EuclideanSpace ℂ (Fin (N + M)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦
        Sum.elim (WithLp.ofLp v.fst) (WithLp.ofLp v.snd) (finSumFinEquiv.symm i)
      map_add' := fun v w ↦ by
        have h (j : Fin N ⊕ Fin M) :
            Sum.elim (WithLp.ofLp (v + w).fst) (WithLp.ofLp (v + w).snd) j =
              Sum.elim (WithLp.ofLp v.fst) (WithLp.ofLp v.snd) j +
                Sum.elim (WithLp.ofLp w.fst) (WithLp.ofLp w.snd) j := by rcases j <;> rfl
        exact PiLp.ext fun i ↦ h _
      map_smul' := fun c v ↦ by
        have h (j : Fin N ⊕ Fin M) :
            Sum.elim (WithLp.ofLp (c • v).fst) (WithLp.ofLp (c • v).snd) j =
              c • Sum.elim (WithLp.ofLp v.fst) (WithLp.ofLp v.snd) j := by rcases j <;> rfl
        exact PiLp.ext fun i ↦ h _ }

theorem appendOp_apply (v : WithLp 2 (EuclideanSpace ℂ (Fin N) × EuclideanSpace ℂ (Fin M)))
    (i : Fin N ⊕ Fin M) : appendOp N M v (finSumFinEquiv i) =
      Sum.elim (WithLp.ofLp v.fst) (WithLp.ofLp v.snd) i :=
  congrArg (Sum.elim _ _) (finSumFinEquiv.symm_apply_apply i)

/-- The bundle of a block sum is the direct sum of the bundles. -/
def Proj.sumMap (P : Proj X N) (Q : Proj X M) :
    FiberMap (.id X) (P.toBundle.sum Q.toBundle) (P.blockSum Q).toBundle where
  op := .const X (appendOp N M)
  mem x v hv := by
    obtain ⟨h₁, h₂⟩ := P.toBundle.mem_fiber_sum.1 hv
    refine (Proj.mem_fiber_toBundle _).2 (PiLp.ext fun i ↦ ?_)
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    have h : (fun j ↦ appendOp N M v (finSumFinEquiv j)) =
        Sum.elim (WithLp.ofLp v.fst) (WithLp.ofLp v.snd) := funext (appendOp_apply v)
    change ((P.blockSum Q x) *ᵥ WithLp.ofLp (appendOp N M v)) (finSumFinEquiv i) =
      appendOp N M v (finSumFinEquiv i)
    rw [appendOp_apply, Proj.blockSum_apply, reindex_apply, submatrix_mulVec_equiv]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
    change (Matrix.fromBlocks (P x) 0 0 (Q x) *ᵥ fun j ↦ appendOp N M v (finSumFinEquiv j)) i = _
    rw [h, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    exact congrFun (congrArg₂ Sum.elim (congrArg WithLp.ofLp (P.mem_fiber_toBundle.1 h₁))
      (congrArg WithLp.ofLp (Q.mem_fiber_toBundle.1 h₂))) i
  inj x v _ h := by
    have h' (i) := (appendOp_apply v i).symm.trans (congrArg (fun w ↦ w (finSumFinEquiv i)) h)
    exact WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i ↦ h' (.inl i))
      (PiLp.ext fun i ↦ h' (.inr i)))

/-- The bilinear map `ℂ^N × ℂ^M → ℂ^{NM}`. -/
def kronOp (N M : ℕ) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin M) →L[ℂ]
    EuclideanSpace ℂ (Fin (N * M)) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun v w ↦ WithLp.toLp 2 fun i ↦
      v (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2)
      (fun _ _ _ ↦ by ext i; exact add_mul _ _ _) (fun _ _ _ ↦ by ext i; exact mul_assoc _ _ _)
      (fun _ _ _ ↦ by ext i; exact mul_add _ _ _) (fun _ _ _ ↦ by ext i; exact mul_left_comm _ _ _))

theorem kronOp_apply (v : EuclideanSpace ℂ (Fin N)) (w : EuclideanSpace ℂ (Fin M))
    (i : Fin N × Fin M) : kronOp N M v w (finProdFinEquiv i) = v i.1 * w i.2 :=
  congrArg (fun j : Fin N × Fin M ↦ v j.1 * w j.2) (finProdFinEquiv.symm_apply_apply i)

/-- The bundle of a Kronecker product is the tensor product of the bundles. -/
def Proj.kronTwisting (P : Proj X N) (Q : Proj X M) :
    Twisting P.toBundle Q.toBundle (P.kron Q).toBundle where
  op := .const X (kronOp N M)
  mem x v hv w hw := by
    refine (Proj.mem_fiber_toBundle _).2 (PiLp.ext fun i ↦ ?_)
    obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
    have h : (fun j ↦ kronOp N M v w (finProdFinEquiv j)) =
        fun j : Fin N × Fin M ↦ v j.1 * w j.2 := funext (kronOp_apply v w)
    change ((P.kron Q x) *ᵥ WithLp.ofLp (kronOp N M v w)) (finProdFinEquiv i) =
      kronOp N M v w (finProdFinEquiv i)
    rw [kronOp_apply, Proj.kron_apply, reindex_apply, submatrix_mulVec_equiv]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
    change ((P x ⊗ₖ Q x) *ᵥ fun j ↦ kronOp N M v w (finProdFinEquiv j)) i = _
    have h₁ : (P x *ᵥ WithLp.ofLp v) i.1 = v i.1 :=
      congrFun (congrArg WithLp.ofLp (P.mem_fiber_toBundle.1 hv)) i.1
    have h₂ : (Q x *ᵥ WithLp.ofLp w) i.2 = w i.2 :=
      congrFun (congrArg WithLp.ofLp (Q.mem_fiber_toBundle.1 hw)) i.2
    rw [h, ← h₁, ← h₂, mulVec, mulVec, mulVec, dotProduct, dotProduct, dotProduct,
      Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_mul_mul_comm _ _ _ _
  inj x v _ w _ h := by
    by_contra h'
    obtain ⟨hv, hw⟩ := not_or.1 h'
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h0
      exact hv (PiLp.ext h0)
    refine hw (PiLp.ext fun j ↦ (mul_eq_zero.1 ?_).resolve_left hi)
    exact (kronOp_apply v w (i, j)).symm.trans (congrArg (fun u ↦ u (finProdFinEquiv (i, j))) h)

/-! ### The power sums on K-theory -/

section PowerSum

variable (R : Type) [CommRing R]

/-- The power sums do not depend on the name of the rank. -/
theorem _root_.TopComb.ComplexProjectionBundle.HasRank.powerSum_congr [Nonempty X] {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {E : ComplexProjectionBundle X V} {r s : ℕ} (hr : E.HasRank r) (hs : E.HasRank s) (k : ℕ) :
    hr.powerSum R k = hs.powerSum R k := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain rfl : r = s := (hr x).symm.trans (hs x)
  rfl

variable [ConnectedSpace X] [ConnectedSpace Y]

/-- The power sum of the bundle of a family of projection matrices over a connected space. -/
def Proj.powerSum (P : Proj X N) (k : ℕ) : CohomologyGroup R (TopCat.of X) (2 * k) :=
  P.toBundle.exists_hasRank.choose_spec.powerSum R k

theorem Proj.powerSum_eq (P : Proj X N) {r : ℕ} (hr : P.toBundle.HasRank r) (k : ℕ) :
    P.powerSum R k = hr.powerSum R k := HasRank.powerSum_congr R _ hr k

variable (X) in
/-- The power sum on the monoid of the classes of families of projection matrices. -/
def vectPowerSum {k : ℕ} (hk : 0 < k) : Vect X →+ CohomologyGroup R (TopCat.of X) (2 * k) where
  toFun := Quotient.lift (fun a ↦ a.2.powerSum R k) fun a b h ↦ by
    obtain ⟨φ⟩ := MvNEquiv.fiberMap h
    obtain ⟨r, hr⟩ := a.2.toBundle.exists_hasRank
    have hr' : b.2.toBundle.HasRank r := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, ← Proj.rank_eq_of_mvnEquiv h x,
        ← Proj.finrank_fiber_toBundle, hr x]
    change a.2.powerSum R k = b.2.powerSum R k
    rw [Proj.powerSum_eq R _ hr, Proj.powerSum_eq R _ hr', φ.powerSum_eq R hr hr' k]
    exact cohomologyMap_id _ _
  map_zero' := by
    have h : (Proj.one X 0).toBundle.HasRank 0 := fun x ↦
      Nat.le_zero.1 ((Submodule.finrank_le _).trans (finrank_euclideanSpace_fin (𝕜 := ℂ)).le)
    refine (Proj.powerSum_eq R (Proj.one X 0) h k).trans ?_
    rw [HasRank.powerSum, h.evenPowerSum_eq_zero R (fun i hi ↦ ?_) hk]
    · rfl
    · exact h.chernClass_of_lt R (Nat.pos_of_ne_zero hi)
  map_add' a b := by
    induction a using Vect.ind with | h N P => ?_
    induction b using Vect.ind with | h M Q => ?_
    obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
    obtain ⟨s, hs⟩ := Q.toBundle.exists_hasRank
    have h : (P.blockSum Q).toBundle.HasRank (r + s) := fun x ↦ by
      rw [Proj.finrank_fiber_toBundle, Proj.rank_blockSum, ← Proj.finrank_fiber_toBundle,
        ← Proj.finrank_fiber_toBundle, hr x, hs x]
    change (P.blockSum Q).powerSum R k = P.powerSum R k + Q.powerSum R k
    rw [Proj.powerSum_eq R _ hr, Proj.powerSum_eq R _ hs, Proj.powerSum_eq R _ h,
      ← hr.powerSum_sum R hs, (P.sumMap Q).powerSum_eq R (hr.sum hs) h k]
    exact (cohomologyMap_id _ _).symm

variable (X) in
/-- **The power sum on K-theory**, the homomorphism `s_k : K(X) → H^{2k}(X; R)`, `k > 0`, of a
connected space `X`. -/
def kPowerSum {k : ℕ} (hk : 0 < k) : K X →+ CohomologyGroup R (TopCat.of X) (2 * k) :=
  Algebra.GrothendieckAddGroup.lift (vectPowerSum X R hk)

theorem kPowerSum_vect {k : ℕ} (hk : 0 < k) (a : Vect X) :
    kPowerSum X R hk (Vect.toK a) = vectPowerSum X R hk a := by
  rw [Vect.toK_apply]
  exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
    (vectPowerSum X R hk)) a

/-- The value on the class of a family of projection matrices. -/
theorem kPowerSum_toK {k : ℕ} (hk : 0 < k) (P : Proj X N) {r : ℕ} (hr : P.toBundle.HasRank r) :
    kPowerSum X R hk P.toK = hr.powerSum R k :=
  (kPowerSum_vect R hk P.toVect).trans (P.powerSum_eq R hr k)

/-- **Naturality** of the power sums on K-theory. -/
theorem kPowerSum_pull {k : ℕ} (hk : 0 < k) (f : C(X, Y)) (a : K Y) :
    kPowerSum X R hk (pull f a) =
      cohomologyMap (TopCat.ofHom f) (2 * k) (kPowerSum Y R hk a) := by
  refine DFunLike.congr_fun (f := (kPowerSum X R hk).comp (pull f).toAddMonoidHom)
    (g := (cohomologyMap (TopCat.ofHom f) (2 * k)).toAddMonoidHom.comp (kPowerSum Y R hk))
    (K.addMonoidHom_ext fun P ↦ ?_) a
  obtain ⟨r, hr⟩ := P.toBundle.exists_hasRank
  have hr' : (P.comp f).toBundle.HasRank r := fun x ↦ hr (f x)
  change kPowerSum X R hk (pull f P.toK) = cohomologyMap _ _ (kPowerSum Y R hk P.toK)
  rw [pull_toK, kPowerSum_toK R hk _ hr', kPowerSum_toK R hk _ hr]
  exact hr.powerSum_pullback R f k

/-- The power sums of integers vanish. -/
theorem kPowerSum_natCast {k : ℕ} (hk : 0 < k) (n : ℕ) : kPowerSum X R hk (n : K X) = 0 := by
  have h : (Proj.one X 1).toBundle.HasRank 1 := fun x ↦ by
    rw [Proj.finrank_fiber_toBundle, Proj.rank_one]
  have h1 : kPowerSum X R hk (1 : K X) = 0 := by
    rw [← Nat.cast_one, ← Proj.toK_one, kPowerSum_toK R hk _ h, HasRank.powerSum,
      h.evenPowerSum_eq_zero R (fun i hi ↦ ?_) hk]
    · rfl
    · refine h.chernClass_of_trivialization R (FiberMap.toTrivial _ (.const X (.id ℂ _))
        fun _ _ _ h ↦ h) (finrank_euclideanSpace_fin (𝕜 := ℂ)) hi
  rw [← nsmul_one, map_nsmul, h1, smul_zero]

end PowerSum

end KTheory

/-! ### Bundles and families of projection matrices -/

namespace ComplexProjectionBundle

open KTheory

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (E : ComplexProjectionBundle X V) {N : ℕ} (b : OrthonormalBasis (Fin N) ℂ V)

/-- The operator of the matrix of a linear map in an orthonormal basis. -/
theorem matrixOp_toMatrix (T : V →L[ℂ] V) (v : V) :
    matrixOp (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap) (b.repr v) = b.repr (T v) :=
  WithLp.ofLp_injective 2 (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T.toLinearMap v)

/-- The family of the matrices of the projections of a bundle in an orthonormal basis of the
surrounding space. -/
def toProj : Proj X N where
  toFun := ⟨fun x ↦ LinearMap.toMatrix b.toBasis b.toBasis (E.pr x).toLinearMap, by
    have := b.toBasis.finiteDimensional_of_finite
    exact (LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toMatrix b.toBasis b.toBasis).toLinearMap ∘ₗ
        ContinuousLinearMap.coeLM ℂ)).comp E.pr.continuous⟩
  mul_self x := by
    change LinearMap.toMatrix _ _ _ * LinearMap.toMatrix _ _ _ = LinearMap.toMatrix _ _ _
    rw [← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext (E.idem x))
  conjTranspose_eq x := by
    ext i j
    change star (LinearMap.toMatrix b.toBasis b.toBasis (E.pr x).toLinearMap j i) =
      LinearMap.toMatrix b.toBasis b.toBasis (E.pr x).toLinearMap i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    exact (inner_conj_symm _ _).trans (E.symm x _ _)

/-- **Every bundle is isomorphic to the bundle of a family of projection matrices.** -/
def toProjMap : FiberMap (.id X) E (E.toProj b).toBundle where
  op := .const X b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  mem x v hv := (Proj.mem_fiber_toBundle _).2
    ((matrixOp_toMatrix b (E.pr x) v).trans (congrArg b.repr (E.mem_fiber.1 hv)))
  inj _ _ _ h := b.repr.map_eq_zero_iff.1 h

variable {E} in
theorem HasRank.toProj {r : ℕ} (hr : E.HasRank r) : (E.toProj b).toBundle.HasRank r := fun x ↦ by
  have h : (E.toProj b).toBundle.fiber x =
      (E.fiber x).map (b.repr.toLinearEquiv : V →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := by
    ext w
    obtain ⟨v, rfl⟩ := b.repr.surjective w
    refine (Proj.mem_fiber_toBundle _).trans (Iff.trans ?_
      (Submodule.mem_map_equiv (e := b.repr.toLinearEquiv) (E.fiber x)).symm)
    have h₁ : matrixOp (E.toProj b x) (b.repr v) = b.repr (E.pr x v) :=
      matrixOp_toMatrix b (E.pr x) v
    have h₂ : b.repr.toLinearEquiv.symm (b.repr v) = v := b.repr.symm_apply_apply v
    rw [h₁, h₂, E.mem_fiber, b.repr.injective.eq_iff]
  rw [h, LinearEquiv.finrank_map_eq]
  exact hr x

/-- **A bundle whose class in `K(X)` is an integer is stably trivial.** -/
theorem exists_stable_trivialization {r : ℕ}
    (h : (E.toProj b).toK = (r : K X)) : ∃ n : ℕ, Nonempty (FiberMap (.id X)
      (E.sum (trivial X (EuclideanSpace ℂ (Fin n))))
        (trivial X (EuclideanSpace ℂ (Fin (r + n))))) := by
  rw [← Proj.toK_one, Proj.toK_eq_toK_iff] at h
  obtain ⟨n, h⟩ := h
  obtain ⟨φ⟩ := MvNEquiv.fiberMap h
  let α : FiberMap (.id X) (trivial X (EuclideanSpace ℂ (Fin n))) (Proj.one X n).toBundle :=
    ⟨.const X (.id ℂ _), fun x v _ ↦ (Proj.mem_fiber_toBundle _).2
      (WithLp.ofLp_injective 2 (Matrix.one_mulVec _)), fun _ _ _ h ↦ h⟩
  let β := (φ.comp ((Proj.sumMap (E.toProj b) (Proj.one X n)).comp ((E.toProjMap b).sum α)))
  exact ⟨n, ⟨FiberMap.toTrivial _ β.op β.inj⟩⟩

end ComplexProjectionBundle

end TopComb
