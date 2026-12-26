module

public import TopComb.ChernClasses.Complexification
public import TopComb.ChernClasses.KTheoryBundles
public import TopComb.KTheory.UnitaryHomotopySuspension
public import TopComb.RealSphereBundles.SuspensionStep

/-!
# Complexifications of real vector bundles over spheres of dimension `4r`, `r` odd

Let `E` be a real vector bundle over a sphere `S⁴ʳ` with an odd number `r`. Then the class
`[E ⊗ ℂ] - rk E` in the reduced K-group of the sphere is divisible by two:

* `TopComb.RealSphereBundles.exists_complexify_toK_eq`: for a bundle given by a continuous family of
  orthogonal projections of a Euclidean space;
* `TopComb.RealSphereBundles.exists_realProj_toK_eq`: for a continuous family of idempotent
  symmetric real matrices;
* `TopComb.RealSphereBundles.exists_toK_eq_of_struct`: more generally, for a complex bundle over
  `S⁴ʳ`, given by a family of projections which commute with a conjugate-linear map `J` with
  `J² = (-1)ʳ⁺¹`. For even `r` these are the complex bundles which underlie quaternionic bundles.

The last statement is the parity condition of `TopComb.RealSphereBundles.structuredEven_onePoint`,
which is proved with the index of families along the quaternionic Hopf map.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module Matrix
open Metric (sphere)
open scoped Classical ComplexConjugate

namespace TopComb.RealSphereBundles

open BurnsideRing ContinuousBundle KTheory PointedGSpace

/-! ### Families of projections as bundles -/

section Families

/-- A bundle for the group with one element as a bundle for the unit group. -/
def unitRes (Y : Type) [TopologicalSpace Y] [MulAction OneElementGroup Y] :
    ContinuousBundle OneElementGroup Y ⥤ PlainBundle Y :=
  resPull (unitMap OneElementGroup Y) continuous_id

/-- The class in the K-group of families of projections of a bundle for the group with one element,
if the matrices of the idempotents in a basis are given by a family of projections. -/
theorem unitKEquiv_eq_toK {Y : Type} [TopologicalSpace Y] [MulAction OneElementGroup Y]
    [CompactSpace Y] {N : ℕ} (E : ContinuousBundle OneElementGroup Y)
    (b : Module.Basis (Fin N) ℂ E.ambient.V) (P : Proj Y N)
    (h : ∀ y, homMatrix b b (idemFun E y) = P y) :
    unitKEquiv OneElementGroup Y (bundleCls E) = P.toK := by
  let E' : PlainBundle Y := (unitRes Y).obj E
  have h1 : unitKEquiv OneElementGroup Y (bundleCls E) = complexKEquiv Y (SplitK0.of.{1} E') :=
    congrArg (complexKEquiv Y) (resK_of (unitMap OneElementGroup Y) continuous_id E)
  have h2 : idemFamily E' b = IdemFamily.ofProj P := IdemFamily.ext h
  exact h1.trans ((complexKEquiv_of (E := E') b).trans
    ((congrArg _ h2).trans (IdemFamily.toK_ofProj P)))

variable {X : Type} [TopologicalSpace X] {N : ℕ} (P : Proj X N)

/-- The bundle of a family of projection matrices, for the group with one element. -/
def projBundle : ContinuousBundle OneElementGroup (TrivialGSpace OneElementGroup X) :=
  opBundle (1 : Representation ℂ OneElementGroup (EuclideanSpace ℂ (Fin N)))
    (fun x ↦ matrixOp (P x)) (continuous_matrixOp.comp P.continuous)
    (fun x v ↦ (matrixOp_mul _ _ v).symm.trans
      (congrArg (fun M ↦ matrixOp M v) (P.mul_self x))) fun _ _ _ ↦ rfl

variable [CompactSpace X]

/-- The class of the bundle of a family of projection matrices. -/
theorem unitKEquiv_projBundle :
    unitKEquiv OneElementGroup (TrivialGSpace OneElementGroup X) (bundleCls (projBundle P)) =
      P.toK := by
  let T := TrivialGSpace OneElementGroup X
  let P' : Proj T N := P
  let b : Module.Basis (Fin N) ℂ (projBundle P).ambient.V := PiLp.basisFun 2 ℂ (Fin N)
  have h (x : T) : homMatrix b b (idemFun (projBundle P) x) = P' x :=
    (congrArg (homMatrix b b) (idemFun_opBundle _ _ _ _ _ x)).trans
      (LinearMap.toMatrix_toLin _ _ (P x))
  exact unitKEquiv_eq_toK (projBundle P) b P' h

/-- The parity condition for a family of projection matrices which commute with a conjugate-linear
map. -/
theorem exists_toK_eq_of_structuredEven {ε : ℂ}
    (h : StructuredEven OneElementGroup ε (TrivialGSpace OneElementGroup X))
    (J : EuclideanSpace ℂ (Fin N) →L⋆[ℂ] EuclideanSpace ℂ (Fin N)) (hJ : ∀ v, J (J v) = ε • v)
    (hP : ∀ x v, J (matrixOp (P x) v) = matrixOp (P x) (J v)) :
    ∃ (z : ℤ) (u : K X), P.toK = z + 2 * u := by
  obtain ⟨z, u, hu⟩ := h (projBundle P) (isStructured_opBundle _ _ _ _ _ J hJ hP)
  refine ⟨z, unitKEquiv OneElementGroup (TrivialGSpace OneElementGroup X) u, ?_⟩
  rw [← unitKEquiv_projBundle P, hu, map_add, map_mul, map_intCast, map_ofNat]
  rfl

end Families

/-! ### Spheres -/

section Spheres

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {r : ℕ} {N : ℕ}

/-- **Bundles with a structure of type `(-1)ʳ⁺¹` over the sphere `S⁴ʳ`.** Let `P` be a continuous
family of projection matrices of rank `k` over `S⁴ʳ` which commute with a conjugate-linear map `J`
with `J² = (-1)ʳ⁺¹`. Then `[P] = k + 2 u` for an element `u` of rank zero of the K-group. -/
theorem exists_toK_eq_of_struct (e : X ≃ₜ sphere (0 : F) 1) (hF : finrank ℝ F = 4 * r + 1)
    (P : Proj X N) (J : EuclideanSpace ℂ (Fin N) →L⋆[ℂ] EuclideanSpace ℂ (Fin N))
    (hJ : ∀ v, J (J v) = (-1 : ℂ) ^ (r + 1) • v)
    (hP : ∀ x v, J (matrixOp (P x) v) = matrixOp (P x) (J v)) {k : ℕ}
    (hk : ∀ x, (P x).rank = k) :
    ∃ u : K X, (∀ x, K.rankAt x u = 0) ∧ P.toK = k + 2 * u := by
  have : CompactSpace X := e.symm.compactSpace
  have hT : finrank ℝ (TrivialRep OneElementGroup (4 * r)) = 4 * r :=
    finrank_fin_fun ℝ (n := 4 * r)
  obtain ⟨f⟩ := nonempty_onePoint_homeomorph_sphere
    (V := TrivialRep OneElementGroup (4 * r)) (E := F) (by rw [hT, hF])
  let g : OnePoint (TrivialRep OneElementGroup (4 * r)) ≃ₜ TrivialGSpace OneElementGroup X :=
    f.trans e.symm
  have h := (structuredEven_onePoint r).of_homeomorph g fun a x ↦ by
    rw [subsingleton_smul, subsingleton_smul]
  obtain ⟨z, u, hu⟩ := exists_toK_eq_of_structuredEven P h J hJ hP
  let x₀ : X := g OnePoint.infty
  have h1 (x : X) : (k : ℤ) = z + 2 * K.rankAt x u := by
    have h2 := congrArg (K.rankAt x) hu
    rwa [K.rankAt_toK, hk, map_add, map_mul, map_intCast, map_ofNat] at h2
  refine ⟨u - K.rankAt x₀ u, fun x ↦ ?_, ?_⟩
  · have h2 := h1 x
    have h3 := h1 x₀
    rw [map_sub, map_intCast, Int.cast_id]
    omega
  · have h2 : (k : K X) = z + 2 * (K.rankAt x₀ u : ℤ) := by exact_mod_cast congrArg Int.cast (h1 x₀)
    rw [hu, h2]
    ring

/-- The conjugate-linear map of the complexification of a Euclidean space, in the coordinates of an
orthonormal basis. -/
def conjCoord {ι : Type} [Fintype ι] (c : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ ι)) :
    EuclideanSpace ℂ (Fin N) →L⋆[ℂ] EuclideanSpace ℂ (Fin N) :=
  (c.repr.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℂ] _).comp
    ((⟨Complexify.conjLin, Complexify.continuous_conjLin⟩ :
      EuclideanSpace ℂ ι →L⋆[ℂ] EuclideanSpace ℂ ι).comp
        (c.repr.symm.toContinuousLinearEquiv : _ →L[ℂ] EuclideanSpace ℂ ι))

theorem conjCoord_repr {ι : Type} [Fintype ι]
    (c : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ ι)) (v : EuclideanSpace ℂ ι) :
    conjCoord c (c.repr v) = c.repr (Complexify.conjLin v) :=
  congrArg (fun w ↦ c.repr (Complexify.conjLin w)) (c.repr.symm_apply_apply v)

/-- **Complexifications of real bundles over `S⁴ʳ`, `r` odd.** Let `E` be a real vector bundle of
rank `k` over the sphere `S⁴ʳ` with an odd number `r`. Then `[E ⊗ ℂ] = k + 2 u` for an element `u`
of rank zero of the K-group: the class `[E ⊗ ℂ] - rk E` of the reduced K-group is twice another
class. -/
theorem exists_complexify_toK_eq (e : X ≃ₜ sphere (0 : F) 1) (hF : finrank ℝ F = 4 * r + 1)
    (hr : Odd r) {V ι : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : ProjectionBundle X V} {k : ℕ} (hk : E.HasRank k) (b : OrthonormalBasis ι ℝ V)
    (c : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ ι)) :
    ∃ u : K X, (∀ x, K.rankAt x u = 0) ∧ ((E.complexify b).toProj c).toK = k + 2 * u := by
  refine exists_toK_eq_of_struct e hF _ (conjCoord c) (fun v ↦ ?_) (fun x v ↦ ?_) fun x ↦ ?_
  · obtain ⟨v, rfl⟩ := c.repr.surjective v
    rw [conjCoord_repr, conjCoord_repr, hr.add_one.neg_one_pow, one_smul]
    exact congrArg c.repr (PiLp.ext fun i ↦ Complex.conj_conj (v i))
  · obtain ⟨v, rfl⟩ := c.repr.surjective v
    have h1 (v : EuclideanSpace ℂ ι) : matrixOp ((E.complexify b).toProj c x) (c.repr v) =
        c.repr ((E.complexify b).pr x v) :=
      ComplexProjectionBundle.matrixOp_toMatrix c ((E.complexify b).pr x) v
    rw [h1, conjCoord_repr, conjCoord_repr, h1]
    congr 1
    refine Complexify.ext_parts b ?_ ?_
    · rw [Complexify.re_conjLin, E.re_complexify_pr, E.re_complexify_pr, Complexify.re_conjLin]
    · rw [Complexify.im_conjLin, E.im_complexify_pr, E.im_complexify_pr, Complexify.im_conjLin,
        map_neg]
  · rw [← Proj.finrank_fiber_toBundle]
    exact (hk.complexify b).toProj c x

/-- The family of projection matrices of a continuous family of idempotent symmetric real
matrices. -/
def realProj (A : C(X, Matrix (Fin N) (Fin N) ℝ)) (hA : ∀ x, A x * A x = A x)
    (hA' : ∀ x, (A x)ᵀ = A x) : Proj X N :=
  ⟨⟨fun x ↦ (A x).map Complex.ofReal, A.continuous.matrix_map Complex.continuous_ofReal⟩,
    fun x ↦ (Matrix.map_mul (f := Complex.ofRealHom)).symm.trans
      (congrArg (Matrix.map · Complex.ofRealHom) (hA x)),
    fun x ↦ by
      ext i j
      exact (Complex.conj_ofReal _).trans
        (congrArg Complex.ofReal (congrFun (congrFun (hA' x) i) j))⟩

theorem rank_map_ofReal {A : Matrix (Fin N) (Fin N) ℝ} (hA : A * A = A) :
    (A.map Complex.ofReal).rank = A.rank := by
  have h1 : A.trace = A.rank := by
    have h2 : IsIdempotentElem (Matrix.toLin' A) := by
      change Matrix.toLin' A ∘ₗ Matrix.toLin' A = Matrix.toLin' A
      rw [← Matrix.toLin'_mul, hA]
    rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h2).trace]
    rfl
  have h3 := trace_eq_rank (p := A.map Complex.ofReal)
    ((Matrix.map_mul (f := Complex.ofRealHom)).symm.trans
      (congrArg (Matrix.map · Complex.ofRealHom) hA))
  have h4 : (A.map Complex.ofReal).trace = (A.trace : ℂ) := (Complex.ofReal_sum _ _).symm
  rw [h4, h1] at h3
  exact_mod_cast h3.symm

/-- **Families of real projections over `S⁴ʳ`, `r` odd.** Let `A` be a continuous family of
idempotent symmetric real matrices over the sphere `S⁴ʳ` with an odd number `r`. Then the class of
the family of the same matrices with complex entries is `k + 2 u` with an integer `k` and an element
`u` of rank zero of the K-group. -/
theorem exists_realProj_toK_eq (e : X ≃ₜ sphere (0 : F) 1) (hF : finrank ℝ F = 4 * r + 1)
    (hr : Odd r) (A : C(X, Matrix (Fin N) (Fin N) ℝ)) (hA : ∀ x, A x * A x = A x)
    (hA' : ∀ x, (A x)ᵀ = A x) {k : ℕ} (hk : ∀ x, (A x).rank = k) :
    ∃ u : K X, (∀ x, K.rankAt x u = 0) ∧ (realProj A hA hA').toK = k + 2 * u := by
  let J : EuclideanSpace ℂ (Fin N) →L⋆[ℂ] EuclideanSpace ℂ (Fin N) :=
    ⟨Complexify.conjLin, Complexify.continuous_conjLin⟩
  refine exists_toK_eq_of_struct e hF _ J (fun v ↦ ?_) (fun x v ↦ PiLp.ext fun i ↦ ?_) fun x ↦ ?_
  · rw [hr.add_one.neg_one_pow, one_smul]
    exact PiLp.ext fun i ↦ Complex.conj_conj (v i)
  · change conj (∑ j, ((A x i j : ℝ) : ℂ) * v j) = ∑ j, ((A x i j : ℝ) : ℂ) * conj (v j)
    simp
  · exact (rank_map_ofReal (hA x)).trans (hk x)

end Spheres

end TopComb.RealSphereBundles
