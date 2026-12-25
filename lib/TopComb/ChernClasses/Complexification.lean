module

public import TopComb.ChernClasses.Conjugate
public import TopComb.StiefelWhitney.FamilyMaps
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The complexification of a real vector bundle

Let `E` be a real vector bundle, a family of orthogonal projections of a Euclidean space `V`, and
let `b` be an orthonormal basis of `V` with index set `ι`. The complexification of `V` is realized
as `ℂ^ι`: a vector `u` has a real part and an imaginary part in `V`.

* `ProjectionBundle.complexify b`: **the complexification** `E ⊗ ℂ`, a complex bundle in `ℂ^ι`; a
  vector lies in the fibre if and only if its real and imaginary parts lie in the fibre of `E`;
* `ProjectionBundle.HasRank.complexify`: the complex rank of `E ⊗ ℂ` is the real rank of `E`;
* `ProjectionBundle.complexifyConj`: the conjugation of `E ⊗ ℂ`, a conjugate linear map onto itself;
* `ProjectionBundle.FiberMap.complexify`: naturality; in particular the bundle does not depend on
  the basis up to isomorphism;
* `ProjectionBundle.complexifySum`: the complexification of a direct sum;
* `ProjectionBundle.HasRank.chernClass_complexify_eq_zero`: **the odd Chern classes of a
  complexification vanish** if two is invertible in the coefficients.
-/

@[expose] public section

noncomputable section

open Module
open scoped ComplexConjugate RealInnerProductSpace

namespace TopComb

namespace Complexify

variable {ι κ V W : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis κ ℝ W)

/-! ### Real and imaginary parts -/

/-- The inclusion of `V` into its complexification `ℂ^ι`. -/
def incl : V →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun v := WithLp.toLp 2 fun i ↦ ((b.repr v i : ℝ) : ℂ)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

/-- The real part of a vector of the complexification. -/
def re : EuclideanSpace ℂ ι →ₗ[ℝ] V where
  toFun u := b.repr.symm (WithLp.toLp 2 fun i ↦ (u i).re)
  map_add' v w := by rw [← map_add]; congr 1
  map_smul' c v := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext i; simp

/-- The imaginary part of a vector of the complexification. -/
def im : EuclideanSpace ℂ ι →ₗ[ℝ] V where
  toFun u := b.repr.symm (WithLp.toLp 2 fun i ↦ (u i).im)
  map_add' v w := by rw [← map_add]; congr 1
  map_smul' c v := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext i; simp

theorem repr_re (u : EuclideanSpace ℂ ι) (i : ι) : b.repr (re b u) i = (u i).re := by simp [re]

theorem repr_im (u : EuclideanSpace ℂ ι) (i : ι) : b.repr (im b u) i = (u i).im := by simp [im]

/-- A vector is determined by its real and imaginary parts. -/
theorem ext_parts {u w : EuclideanSpace ℂ ι} (h : re b u = re b w) (h' : im b u = im b w) :
    u = w := by
  ext i
  refine Complex.ext ?_ ?_
  · rw [← repr_re b, h, repr_re]
  · rw [← repr_im b, h', repr_im]

theorem re_smul (c : ℂ) (u : EuclideanSpace ℂ ι) :
    re b (c • u) = c.re • re b u - c.im • im b u := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  simp [repr_re, repr_im]

theorem im_smul (c : ℂ) (u : EuclideanSpace ℂ ι) :
    im b (c • u) = c.re • im b u + c.im • re b u := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  simp [repr_re, repr_im]

theorem re_incl (v : V) : re b (incl b v) = v := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  simp [repr_re, incl]

theorem im_incl (v : V) : im b (incl b v) = 0 := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  simp [repr_im, incl]

/-- The vector `v + i w`. -/
def mkVec (v w : V) : EuclideanSpace ℂ ι := incl b v + Complex.I • incl b w

theorem re_mkVec (v w : V) : re b (mkVec b v w) = v := by
  rw [mkVec, map_add, re_smul, re_incl, re_incl, im_incl]
  simp

theorem im_mkVec (v w : V) : im b (mkVec b v w) = w := by
  rw [mkVec, map_add, im_smul, re_incl, im_incl, im_incl]
  simp

/-- The inner product of the complexification. -/
theorem inner_eq (u w : EuclideanSpace ℂ ι) :
    inner ℂ u w = ((⟪re b u, re b w⟫ + ⟪im b u, im b w⟫ : ℝ) : ℂ) +
      ((⟪re b u, im b w⟫ - ⟪im b u, re b w⟫ : ℝ) : ℂ) * Complex.I := by
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, ← b.repr.inner_map_map,
    ← b.repr.inner_map_map, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [repr_re, repr_im]
  apply Complex.ext
  · simp [← Finset.sum_add_distrib, mul_comm]
  · simp [Finset.sum_add_distrib, mul_comm, sub_eq_add_neg, add_comm]

/-! ### Linear maps -/

/-- The complexification `T ⊗ ℂ` of a real linear map. -/
def mapLin (T : V →ₗ[ℝ] W) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun u := mkVec b' (T (re b u)) (T (im b u))
  map_add' u w := by
    apply ext_parts b' <;> simp only [map_add, re_mkVec, im_mkVec]
  map_smul' c u := by
    apply ext_parts b' <;>
      simp only [RingHom.id_apply, re_smul, im_smul, re_mkVec, im_mkVec, map_add, map_sub, map_smul]

theorem re_mapLin (T : V →ₗ[ℝ] W) (u : EuclideanSpace ℂ ι) :
    re b' (mapLin b b' T u) = T (re b u) := re_mkVec _ _ _

theorem im_mapLin (T : V →ₗ[ℝ] W) (u : EuclideanSpace ℂ ι) :
    im b' (mapLin b b' T u) = T (im b u) := im_mkVec _ _ _

/-- The complexification of continuous linear maps depends continuously on the map. -/
def mapCLM : (V →L[ℝ] W) →L[ℝ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :=
  haveI := b.toBasis.finiteDimensional_of_finite
  haveI := b'.toBasis.finiteDimensional_of_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun T ↦ LinearMap.toContinuousLinearMap (mapLin b b' T.toLinearMap)
      map_add' := fun S T ↦ ContinuousLinearMap.ext fun u ↦ by
        refine ext_parts b' ?_ ?_
        · exact (re_mapLin b b' _ u).trans (((map_add (re b') _ _).trans
            (congrArg₂ _ (re_mapLin b b' _ u) (re_mapLin b b' _ u))).symm)
        · exact (im_mapLin b b' _ u).trans (((map_add (im b') _ _).trans
            (congrArg₂ _ (im_mapLin b b' _ u) (im_mapLin b b' _ u))).symm)
      map_smul' := fun c T ↦ ContinuousLinearMap.ext fun u ↦ by
        refine ext_parts b' ?_ ?_
        · exact (re_mapLin b b' _ u).trans (((map_smul (re b') c _).trans
            (congrArg _ (re_mapLin b b' _ u))).symm)
        · exact (im_mapLin b b' _ u).trans (((map_smul (im b') c _).trans
            (congrArg _ (im_mapLin b b' _ u))).symm) }

theorem re_mapCLM (T : V →L[ℝ] W) (u : EuclideanSpace ℂ ι) :
    re b' (mapCLM b b' T u) = T (re b u) := re_mkVec _ _ _

theorem im_mapCLM (T : V →L[ℝ] W) (u : EuclideanSpace ℂ ι) :
    im b' (mapCLM b b' T u) = T (im b u) := im_mkVec _ _ _

/-- The conjugation `v + i w ↦ v - i w` of the complexification. -/
def conjLin : EuclideanSpace ℂ ι →ₗ⋆[ℂ] EuclideanSpace ℂ ι where
  toFun u := WithLp.toLp 2 fun i ↦ conj (u i)
  map_add' u w := by ext i; simp
  map_smul' c u := by ext i; simp

omit [Fintype ι] in
theorem conjLin_apply (u : EuclideanSpace ℂ ι) (i : ι) : conjLin u i = conj (u i) := rfl

omit [Fintype ι] in
theorem continuous_conjLin : Continuous (conjLin (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i))

theorem re_conjLin (u : EuclideanSpace ℂ ι) : re b (conjLin u) = re b u :=
  b.repr.injective (PiLp.ext fun i ↦ by
    rw [repr_re, repr_re, conjLin_apply, Complex.conj_re])

theorem im_conjLin (u : EuclideanSpace ℂ ι) : im b (conjLin u) = -im b u :=
  b.repr.injective (PiLp.ext fun i ↦ by
    rw [map_neg, repr_im, conjLin_apply, Complex.conj_im, ← repr_im b]; rfl)

end Complexify

namespace ProjectionBundle

open Complexify

variable {ι κ X Y V W : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (E : ProjectionBundle X V) (b : OrthonormalBasis ι ℝ V)

/-- **The complexification** `E ⊗ ℂ` of a real vector bundle, in the complexification `ℂ^ι` of the
surrounding space given by an orthonormal basis. -/
def complexify : ComplexProjectionBundle X (EuclideanSpace ℂ ι) where
  pr := ⟨fun x ↦ mapCLM b b (E.pr x), (mapCLM b b).continuous.comp E.pr.continuous⟩
  idem x u := by
    refine ext_parts b ?_ ?_
    · exact (re_mapCLM b b _ _).trans ((congrArg (E.pr x) (re_mapCLM b b _ _)).trans
        ((E.idem x _).trans (re_mapCLM b b _ _).symm))
    · exact (im_mapCLM b b _ _).trans ((congrArg (E.pr x) (im_mapCLM b b _ _)).trans
        ((E.idem x _).trans (im_mapCLM b b _ _).symm))
  symm x u w := by
    change inner ℂ (mapCLM b b (E.pr x) u) w = inner ℂ u (mapCLM b b (E.pr x) w)
    simp only [inner_eq b, re_mapCLM, im_mapCLM, E.symm]

theorem re_complexify_pr (x : X) (u : EuclideanSpace ℂ ι) :
    re b ((E.complexify b).pr x u) = E.pr x (re b u) := re_mapCLM b b _ u

theorem im_complexify_pr (x : X) (u : EuclideanSpace ℂ ι) :
    im b ((E.complexify b).pr x u) = E.pr x (im b u) := im_mapCLM b b _ u

/-- A vector lies in the fibre of `E ⊗ ℂ` if and only if its real and imaginary parts lie in the
fibre of `E`. -/
theorem mem_fiber_complexify {x : X} {u : EuclideanSpace ℂ ι} :
    u ∈ (E.complexify b).fiber x ↔ re b u ∈ E.fiber x ∧ im b u ∈ E.fiber x := by
  rw [ComplexProjectionBundle.mem_fiber, mem_fiber, mem_fiber, ← re_complexify_pr,
    ← im_complexify_pr]
  exact ⟨fun h ↦ ⟨congrArg _ h, congrArg _ h⟩, fun h ↦ ext_parts b h.1 h.2⟩

/-- The complexification commutes with pullbacks. -/
theorem complexify_pullback (g : C(Y, X)) :
    (E.pullback g).complexify b = (E.complexify b).pullback g := rfl

/-- The fibre of `E ⊗ ℂ` is the sum of two copies of the fibre of `E`, as a real vector space. -/
def fiberComplexifyEquiv (x : X) :
    (E.complexify b).fiber x ≃ₗ[ℝ] E.fiber x × E.fiber x where
  toFun u := (⟨re b u, ((E.mem_fiber_complexify b).1 u.2).1⟩,
    ⟨im b u, ((E.mem_fiber_complexify b).1 u.2).2⟩)
  map_add' u w := Prod.ext (Subtype.ext (map_add (re b) u.1 w.1))
    (Subtype.ext (map_add (im b) u.1 w.1))
  map_smul' c u := Prod.ext (Subtype.ext (map_smul (re b) c u.1))
    (Subtype.ext (map_smul (im b) c u.1))
  invFun v := ⟨mkVec b v.1 v.2, (E.mem_fiber_complexify b).2
    ⟨(re_mkVec b _ _).symm ▸ v.1.2, (im_mkVec b _ _).symm ▸ v.2.2⟩⟩
  left_inv _ := Subtype.ext (ext_parts b (re_mkVec b _ _) (im_mkVec b _ _))
  right_inv _ := Prod.ext (Subtype.ext (re_mkVec b _ _)) (Subtype.ext (im_mkVec b _ _))

variable {E} in
/-- **The complex rank of `E ⊗ ℂ` is the real rank of `E`.** -/
theorem HasRank.complexify {r : ℕ} (hr : E.HasRank r) : (E.complexify b).HasRank r := fun x ↦ by
  have := b.toBasis.finiteDimensional_of_finite
  have h := (E.fiberComplexifyEquiv b x).finrank_eq
  rw [finrank_prod, hr x, finrank_real_of_complex] at h
  omega

/-- The map of the complexifications given by a fibrewise injective real linear map. In
particular, complexifications for two bases are isomorphic. -/
def FiberMap.complexify {g : C(X, Y)} {E : ProjectionBundle X V} {E' : ProjectionBundle Y W}
    (φ : FiberMap g E E') (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis κ ℝ W) :
    ComplexProjectionBundle.FiberMap g (E.complexify b) (E'.complexify b') where
  op := ⟨fun x ↦ mapCLM b b' (φ.op x), (mapCLM b b').continuous.comp φ.op.continuous⟩
  mem x u hu := by
    obtain ⟨h₁, h₂⟩ := (E.mem_fiber_complexify b).1 hu
    exact (E'.mem_fiber_complexify b').2 ⟨(re_mapCLM b b' _ u).symm ▸ φ.mem x _ h₁,
      (im_mapCLM b b' _ u).symm ▸ φ.mem x _ h₂⟩
  inj x u hu h := by
    obtain ⟨h₁, h₂⟩ := (E.mem_fiber_complexify b).1 hu
    refine ext_parts b ?_ ?_
    · exact (φ.inj x _ h₁ ((re_mapCLM b b' _ u).symm.trans ((congrArg (re b') h).trans
        (map_zero _)))).trans (map_zero _).symm
    · exact (φ.inj x _ h₂ ((im_mapCLM b b' _ u).symm.trans ((congrArg (im b') h).trans
        (map_zero _)))).trans (map_zero _).symm

section Sum

variable {μ : Type*} [Fintype μ] (F : ProjectionBundle X W) (b' : OrthonormalBasis κ ℝ W)
  (c : OrthonormalBasis μ ℝ (WithLp 2 (V × W)))

/-- The map `V ⊗ ℂ ⊕ W ⊗ ℂ → (V ⊕ W) ⊗ ℂ`. -/
def sumOp : WithLp 2 (EuclideanSpace ℂ ι × EuclideanSpace ℂ κ) →L[ℂ] EuclideanSpace ℂ μ :=
  ((mapCLM b c ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
      (.inl ℝ V W))).comp (.fst ℂ _ _) +
    (mapCLM b' c ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
      (.inr ℝ V W))).comp (.snd ℂ _ _)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap

theorem re_sumOp (u : WithLp 2 (EuclideanSpace ℂ ι × EuclideanSpace ℂ κ)) :
    re c (sumOp b b' c u) = WithLp.toLp 2 (re b u.fst, re b' u.snd) := by
  refine (map_add (re c) _ _).trans ((congrArg₂ _ (re_mapCLM b c _ _)
    (re_mapCLM b' c _ _)).trans (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
  · exact add_zero _
  · exact zero_add _

theorem im_sumOp (u : WithLp 2 (EuclideanSpace ℂ ι × EuclideanSpace ℂ κ)) :
    im c (sumOp b b' c u) = WithLp.toLp 2 (im b u.fst, im b' u.snd) := by
  refine (map_add (im c) _ _).trans ((congrArg₂ _ (im_mapCLM b c _ _)
    (im_mapCLM b' c _ _)).trans (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
  · exact add_zero _
  · exact zero_add _

/-- **The complexification of a direct sum**: the isomorphism `E ⊗ ℂ ⊕ F ⊗ ℂ → (E ⊕ F) ⊗ ℂ`. -/
def complexifySum : ComplexProjectionBundle.FiberMap (.id X)
    ((E.complexify b).sum (F.complexify b')) ((E.sum F).complexify c) where
  op := .const X (sumOp b b' c)
  mem x u hu := by
    obtain ⟨h₁, h₂⟩ := (E.complexify b).mem_fiber_sum.1 hu
    rw [mem_fiber_complexify] at h₁ h₂
    refine (mem_fiber_complexify _ c).2 ⟨?_, ?_⟩
    · exact (re_sumOp b b' c u).symm ▸ E.mem_fiber_sum.2 ⟨h₁.1, h₂.1⟩
    · exact (im_sumOp b b' c u).symm ▸ E.mem_fiber_sum.2 ⟨h₁.2, h₂.2⟩
  inj x u hu h := by
    have h₁ := (re_sumOp b b' c u).symm.trans ((congrArg (re c) h).trans (map_zero _))
    have h₂ := (im_sumOp b b' c u).symm.trans ((congrArg (im c) h).trans (map_zero _))
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact ext_parts b ((congrArg WithLp.fst h₁).trans (map_zero _).symm)
        ((congrArg WithLp.fst h₂).trans (map_zero _).symm)
    · exact ext_parts b' ((congrArg WithLp.snd h₁).trans (map_zero _).symm)
        ((congrArg WithLp.snd h₂).trans (map_zero _).symm)

end Sum

/-! ### The conjugation -/

section Classes

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} [Fintype ι] (E : ProjectionBundle X V) (b : OrthonormalBasis ι ℝ V)

/-- **The conjugation** `v + i w ↦ v - i w` of `E ⊗ ℂ`. -/
def complexifyConj : ComplexProjectionBundle.Conjugation (E.complexify b) (E.complexify b) where
  op _ := conjLin
  continuous_op := continuous_conjLin.comp continuous_snd
  mem x u hu := by
    obtain ⟨h₁, h₂⟩ := (E.mem_fiber_complexify b).1 hu
    exact (E.mem_fiber_complexify b).2 ⟨(re_conjLin b u).symm ▸ h₁,
      (im_conjLin b u).symm ▸ (E.fiber x).neg_mem h₂⟩
  inj x u _ h := ext_parts b ((re_conjLin b u).symm.trans (congrArg _ h))
    ((neg_eq_zero.1 ((im_conjLin b u).symm.trans ((congrArg _ h).trans (map_zero _)))).trans
      (map_zero _).symm)

variable {E} {r : ℕ} (hr : E.HasRank r) (K : Type) [CommRing K]

/-- The odd Chern classes of a complexification are annihilated by two. -/
theorem HasRank.two_smul_chernClass_complexify {i : ℕ} (hi : Odd i) :
    (2 : ℤ) • (hr.complexify b).chernClass K i = 0 :=
  (E.complexifyConj b).two_smul_chernClass K _ hi

/-- **The odd Chern classes of the complexification of a real vector bundle vanish** if two is
invertible in the coefficients. -/
theorem HasRank.chernClass_complexify_eq_zero (h2 : IsUnit (2 : K)) {i : ℕ} (hi : Odd i) :
    (hr.complexify b).chernClass K i = 0 :=
  (E.complexifyConj b).chernClass_eq_zero K _ h2 hi

/-- The Chern classes of `E ⊗ ℂ` do not depend on the orthonormal basis. -/
theorem HasRank.chernClass_complexify_eq {κ : Type} [Fintype κ] (b' : OrthonormalBasis κ ℝ V)
    (i : ℕ) : (hr.complexify b).chernClass K i = (hr.complexify b').chernClass K i := by
  have := b.toBasis.finiteDimensional_of_finite
  refine (((FiberMap.id E).complexify b b').chernClass_eq K (hr.complexify b)
    (hr.complexify b') i).trans ?_
  exact cohomologyMap_id _ _

end Classes

end ProjectionBundle

end TopComb
