module

public import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Calculus.SecondDerivative
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
public import TauCeti.Geometry.Manifold.Morse.Submersion
public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# A Morse function on `G/T`

For a maximal torus `T` of a compact Lie group `G`, an `Ad`-invariant inner product `B` on the Lie
algebra `𝔤` and an element `X ∈ Lie(T)` with `exp X` a topological generator of `T`, the function
`gT ↦ B (Ad g X, X)` on the homogeneous space `G ⧸ T` (`TopComb.weylHeight`) is a Morse function
(`TopComb.isMorse_weylHeight`). Its critical points are the cosets `nT` with `n ∈ N(T)`
(`TopComb.mk_mem_criticalPoints_weylHeight_iff`) and all its Morse indices are even
(`TopComb.even_manifoldMorseIndex_weylHeight`). This is the Morse-theoretic input of the
computation `χ(G/T) = ord(N(T)/T)` in `TopComb.CompactLie.WeylEuler`.

The computation takes place along the maps `Z ↦ g exp(Z) T` from the Lie algebra to `G ⧸ T`
(`TopComb.cosetExp`), which are submersions at `0` (`TopComb.isRegularPoint_cosetExp`).
There the height function is `Z ↦ B (Ad g (exp (ad Z) X), X)`, with differential
`W ↦ B (⁅W, X⁆, X')` and Hessian `(W, V) ↦ -B (⁅W, X⁆, ⁅V, X'⁆)` at `0`, where `X' = Ad g⁻¹ X`.
The differential vanishes exactly when `⁅X, X'⁆ = 0`, that is when `X' ∈ Lie(T)` (`X` being
generic), that is when `g ∈ N(T)`. At such a point the kernel of the Hessian is `Lie(T)`, the
kernel of the differential of `Z ↦ g exp(Z) T` at `0`, so the critical point is nondegenerate, and
the Hessian is the quadratic form `W ↦ B (ad X' (ad X W), W)` of commuting operators `ad X`,
`ad X'` skew-adjoint for `B`, whose negative index is even (`TopComb.even_sigNeg_of_skew_comp`): its
negative eigenspaces are stable under the injective skew-adjoint operator `ad X`.
-/

@[expose] public section

open Module

namespace TopComb

section EvenIndex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **An injective skew endomorphism forces even dimension.** On a finite-dimensional real inner
product space, a skew-adjoint injective endomorphism exists only in even dimension: its
determinant is unchanged by the adjoint and changes by `(-1)^dim` under negation. -/
theorem even_finrank_of_skew_of_injective {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] W)
    (hA : ∀ v w, inner ℝ (A v) w = -inner ℝ v (A w)) (hinj : Function.Injective A) :
    Even (finrank ℝ W) := by
  have hadj : -A = LinearMap.adjoint A :=
    (LinearMap.eq_adjoint_iff (-A) A).2 fun v w ↦ by
      rw [LinearMap.neg_apply, inner_neg_left, hA, neg_neg]
  have hdet : LinearMap.det A ≠ 0 := fun h ↦
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h (LinearMap.ker_eq_bot.2 hinj)
  have h := congrArg LinearMap.det hadj
  rw [LinearMap.det_adjoint, star_trivial, ← neg_one_smul ℝ A, LinearMap.det_smul] at h
  have h1 : ((-1 : ℝ) ^ finrank ℝ W - 1) * LinearMap.det A = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1
    (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hdet))

/-- **Even negative index.** Let `B` be an inner product on a finite-dimensional real vector space
`V`, and `A`, `C` commuting endomorphisms, skew for `B`. Then the quadratic form
`v ↦ B (C (A v)) v` has even negative index: its negative spectral subspace is invariant under `A`,
on which `A` is injective and skew. -/
theorem even_sigNeg_of_skew_comp (B : LinearMap.BilinForm ℝ V) (hBs : B.IsSymm)
    (hBp : ∀ v, v ≠ 0 → 0 < B v v) (A C : V →ₗ[ℝ] V)
    (hA : ∀ v w, B (A v) w = -B v (A w)) (hC : ∀ v w, B (C v) w = -B v (C w))
    (hAC : A ∘ₗ C = C ∘ₗ A) (Q : QuadraticForm ℝ V) (hQ : ∀ v, Q v = B (C (A v)) v) :
    Even (sigNeg Q) := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner x y := B x y
      conj_inner_symm x y := by simp [hBs.eq y x]
      re_inner_nonneg x := by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (hBp x hx).le
      add_left x y z := by simp
      smul_left x y r := by simp
      definite x hx := by
        by_contra h
        exact (hBp x h).ne' hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hinner (x y : V) : inner ℝ x y = B x y := rfl
  let S : V →ₗ[ℝ] V := C ∘ₗ A
  have hS : S.IsSymmetric := fun x y ↦ by
    simp only [S, LinearMap.comp_apply, hinner]
    rw [hC, hA, neg_neg, ← LinearMap.comp_apply A C, hAC, LinearMap.comp_apply]
  have hcomm : Commute S A := by
    change (C ∘ₗ A) ∘ₗ A = A ∘ₗ (C ∘ₗ A)
    rw [← LinearMap.comp_assoc, hAC, LinearMap.comp_assoc]
  rw [hS.sigNeg_eq_finrank_pointSpectralSubspace fun x ↦ by rw [hQ]; rfl]
  set W := Module.End.pointSpectralSubspace S (Set.Iio 0)
  have hW : ∀ x ∈ W, A x ∈ W := fun x hx ↦
    Module.End.map_pointSpectralSubspace_le_of_commute hcomm (Submodule.mem_map_of_mem hx)
  refine even_finrank_of_skew_of_injective (A.restrict hW) (fun v w ↦ ?_) fun v w hvw ↦ ?_
  · simp only [Submodule.coe_inner, LinearMap.coe_restrict_apply, hinner]
    exact hA _ _
  · rw [← sub_eq_zero, ← map_sub] at hvw
    rw [← sub_eq_zero]
    by_contra h0
    have hzero : A ((v - w : W) : V) = 0 := congrArg Subtype.val hvw
    have hlt := hS.re_inner_apply_self_lt_zero_of_mem_pointSpectralSubspace
      subset_rfl (v - w).2 (fun h ↦ h0 (Subtype.ext h))
    rw [show S ((v - w : W) : V) = 0 by simp only [S, LinearMap.comp_apply, hzero, map_zero],
      inner_zero_left, RCLike.zero_re] at hlt
    exact hlt.false

end EvenIndex

section ExpCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (M : V →L[ℝ] V →L[ℝ] V) (ℓ : V →L[ℝ] ℝ) (X : V)

omit [CompleteSpace V] in
/-- The function `Z ↦ ℓ (exp (M Z) X)`, for `M` linear in `Z`, as a composite of continuous linear
maps and the exponential. -/
private theorem expOrbit_eq :
    (fun Z ↦ ℓ (NormedSpace.exp (M Z) X)) =
      (ℓ.comp (ContinuousLinearMap.apply ℝ V X)) ∘ NormedSpace.exp ∘ M :=
  rfl

/-- **Smoothness of an exponential orbit**: `Z ↦ ℓ (exp (M Z) X)` is smooth. -/
private theorem contDiff_expOrbit : ContDiff ℝ ⊤ fun Z ↦ ℓ (NormedSpace.exp (M Z) X) := by
  rw [expOrbit_eq]
  refine (ℓ.comp (ContinuousLinearMap.apply ℝ V X)).contDiff.comp
    (ContDiff.comp ?_ M.contDiff)
  exact contDiff_iff_contDiffAt.2 fun A ↦ (NormedSpace.exp_analytic A).contDiffAt

/-- **The first derivative of an exponential orbit at `0`** is `W ↦ ℓ (M W X)`. -/
private theorem hasFDerivAt_expOrbit_zero :
    HasFDerivAt (fun Z ↦ ℓ (NormedSpace.exp (M Z) X))
      ((ℓ.comp (ContinuousLinearMap.apply ℝ V X)).comp M) 0 := by
  rw [expOrbit_eq]
  have hexp := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := V →L[ℝ] V))
  rw [← map_zero M] at hexp
  have h := (ℓ.comp (ContinuousLinearMap.apply ℝ V X)).hasFDerivAt.comp 0
    (hexp.comp 0 M.hasFDerivAt)
  convert h using 1
  ext
  simp

/-- The derivative along a line of `t ↦ ℓ (exp (t • A) Y)`. -/
private theorem hasDerivAt_expLine (A : V →L[ℝ] V) (Y : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ℓ (NormedSpace.exp (u • A) Y))
      (ℓ (NormedSpace.exp (t • A) (A Y))) t := by
  have h := (ℓ.comp (ContinuousLinearMap.apply ℝ V Y)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)
  exact h

/-- **The second derivative of an exponential orbit at `0`** on the diagonal:
`D² (ℓ (exp (M ·) X)) (0) (W, W) = ℓ (M W (M W X))`. -/
private theorem fderiv_fderiv_expOrbit_zero_apply_self (W : V) :
    fderiv ℝ (fderiv ℝ fun Z ↦ ℓ (NormedSpace.exp (M Z) X)) 0 W W = ℓ (M W (M W X)) := by
  set F := fun Z ↦ ℓ (NormedSpace.exp (M Z) X)
  have hF : ContDiffAt ℝ 2 F ((fun t : ℝ ↦ t • W) 0) :=
    ((contDiff_expOrbit M ℓ X).of_le le_top).contDiffAt
  have hγ : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • W) 0 :=
    (contDiff_id.smul contDiff_const).contDiffAt
  have h := TauCeti.iteratedDeriv_two_comp hF hγ
  have hd : deriv (fun t : ℝ ↦ t • W) = fun _ ↦ W := by
    funext t
    simpa using ((hasDerivAt_id t).smul_const W).deriv
  have hdd : iteratedDeriv 2 (fun t : ℝ ↦ t • W) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]
  rw [hdd, map_zero, add_zero, hd, zero_smul] at h
  rw [← h]
  have hline : F ∘ (fun t : ℝ ↦ t • W) = fun u : ℝ ↦ ℓ (NormedSpace.exp (u • M W) X) := by
    funext u
    simp [F]
  have hder : deriv (fun u : ℝ ↦ ℓ (NormedSpace.exp (u • M W) X)) =
      fun t ↦ ℓ (NormedSpace.exp (t • M W) (M W X)) :=
    funext fun t ↦ (hasDerivAt_expLine ℓ (M W) X t).deriv
  rw [hline, iteratedDeriv_succ, iteratedDeriv_one, hder,
    (hasDerivAt_expLine ℓ (M W) (M W X) 0).deriv, zero_smul, NormedSpace.exp_zero]
  rfl

end ExpCalculus

section Generic

open TauCeti TauCeti.Lie
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Generic elements of the Lie algebra of a maximal torus.** For a maximal torus `T` of a
compact Lie group there is `X ∈ Lie(T)` such that everything commuting with `exp X` centralizes
`T`: take `exp X` a topological generator of `T`. -/
theorem exists_forall_commute_lieExp [CompactSpace G] {T : Subgroup G}
    (hT : IsMaximalTorus T) :
    ∃ X ∈ lieSubalgebraOfSubgroup (I := I) T, ∀ h : G, Commute h (lieExp (I := I) X) →
      h ∈ Subgroup.centralizer (T : Set G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨t, htT, hcl⟩ := hT.isTorus.exists_closedZpowers_eq I
  have htT' : t ∈ lieExp (I := I) '' (lieSubalgebraOfSubgroup (I := I) T :
      Set (LeftInvariantDerivation I G)) := by
    rw [hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup]
    exact htT
  obtain ⟨X, hX, rfl⟩ := htT'
  refine ⟨X, hX, fun h hh ↦ ?_⟩
  -- The centralizer of `h` is a closed subgroup containing `exp X`, hence `T`.
  have hle : closedZpowers (lieExp (I := I) X) ≤ Subgroup.centralizer ({h} : Set G) := by
    rw [closedZpowers_def]
    exact Subgroup.topologicalClosure_minimal _
      ((Subgroup.zpowers_le).2 (Subgroup.mem_centralizer_singleton_iff.2 hh.symm.eq))
      (Set.isClosed_centralizer _)
  rw [hcl] at hle
  exact Subgroup.mem_centralizer_iff.2 fun x hx ↦
    (Subgroup.mem_centralizer_singleton_iff.1 (hle hx)).symm.eq.symm

variable {T : Subgroup G} {X : LeftInvariantDerivation I G}

/-- **Generic elements are regular**: the centralizer of a generic `X` in the Lie algebra is the
Lie algebra of the maximal torus. -/
theorem mem_of_lie_eq_zero [CompactSpace G] (hT : IsMaximalTorus T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    {Z : LeftInvariantDerivation I G} (hZ : ⁅X, Z⁆ = 0) :
    Z ∈ lieSubalgebraOfSubgroup (I := I) T := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [← hT.lieSubalgebraOfSubgroup_centralizer,
    mem_lieSubalgebraOfSubgroup (Set.isClosed_centralizer _)]
  exact fun s ↦ hgen _ (commute_lieExp_of_lie_eq_zero (by rw [lie_smul, hZ, smul_zero])).symm

/-- An element fixing a generic `X` under `Ad` normalizes the maximal torus. -/
theorem mem_normalizer_of_Ad_eq
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    {h : G} (hh : Ad (I := I) h X = X) : h ∈ Subgroup.normalizer (T : Set G) := by
  refine Subgroup.centralizer_le_normalizer _ (hgen h ?_)
  have hc := conj_lieExp (I := I) h X
  rw [hh, mul_inv_eq_iff_eq_mul] at hc
  exact hc

/-- **The elements moving a generic `X` into `Lie(T)` normalize `T`.** If `Ad g⁻¹ X` lies in the
Lie algebra of the maximal torus `T`, for a generic `X ∈ Lie(T)`, then `g ∈ N(T)`. -/
theorem mem_normalizer_of_Ad_inv_mem [CompactSpace G] (hT : IsMaximalTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    {g : G} (hg : Ad (I := I) g⁻¹ X ∈ lieSubalgebraOfSubgroup (I := I) T) :
    g ∈ Subgroup.normalizer (T : Set G) := by
  obtain ⟨n, hn, hnX⟩ := hT.exists_mem_normalizer_Ad_eq hX hg rfl
  have hgn : g * n ∈ Subgroup.normalizer (T : Set G) := by
    refine mem_normalizer_of_Ad_eq hgen ?_
    rw [Ad_mul, LieEquiv.trans_apply, hnX, ← LieEquiv.trans_apply, ← Ad_mul, mul_inv_cancel,
      Ad_one]
    rfl
  simpa using mul_mem hgn (inv_mem hn)

/-- **Weyl translates of a generic element are regular.** For `n ∈ N(T)` and a generic `X`, the
centralizer of `Ad n X` in the Lie algebra is `Lie(T)`. -/
theorem mem_of_lie_Ad_eq_zero [CompactSpace G] (hT : IsMaximalTorus T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    {n : G} (hn : n ∈ Subgroup.normalizer (T : Set G)) {Z : LeftInvariantDerivation I G}
    (hZ : ⁅Ad (I := I) n X, Z⁆ = 0) : Z ∈ lieSubalgebraOfSubgroup (I := I) T := by
  have h : ⁅X, Ad (I := I) n⁻¹ Z⁆ = 0 := by
    have := congrArg (Ad (I := I) n⁻¹) hZ
    rwa [LieEquiv.map_lie, Ad_inv, LieEquiv.symm_apply_apply, ← Ad_inv, map_zero] at this
  have hm := Ad_mem_lieSubalgebraOfSubgroup hn (mem_of_lie_eq_zero hT hgen h)
  rwa [Ad_inv, LieEquiv.apply_symm_apply] at hm

end Generic

section HessianForm

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  {B : LinearMap.BilinForm ℝ L} {X X' : L}

/-- The Hessian form `(W, V) ↦ -B ⁅W, X⁆ ⁅V, X'⁆` is symmetric when `X` and `X'` commute and `B`
is symmetric and invariant. -/
private theorem neg_lie_lie_symm (hBs : B.IsSymm) (hB : LinearMap.BilinForm.lieInvariant L B)
    (hXX' : ⁅X, X'⁆ = 0)
    (W V : L) : -B ⁅W, X⁆ ⁅V, X'⁆ = -B ⁅V, X⁆ ⁅W, X'⁆ := by
  have h1 : B ⁅W, X⁆ ⁅V, X'⁆ = B W ⁅X, ⁅V, X'⁆⁆ := by
    rw [← lie_skew W X, map_neg, LinearMap.neg_apply, hB, neg_neg]
  have h2 : B ⁅V, X⁆ ⁅W, X'⁆ = B ⁅X', ⁅V, X⁆⁆ W := by
    rw [hB X' ⁅V, X⁆ W, ← lie_skew W X', map_neg]
  have key : ⁅X, ⁅V, X'⁆⁆ = ⁅X', ⁅V, X⁆⁆ := by
    rw [leibniz_lie, hXX', lie_zero, add_zero, ← lie_skew ⁅X, V⁆ X', ← lie_skew X V, lie_neg,
      neg_neg]
  rw [h1, h2, key, hBs.eq]

/-- **Nondegeneracy of the Hessian form.** Let `X`, `X'` be regular for a set `𝔞` (their
centralizers lie in `𝔞`), with `X` centralizing `𝔞`. If `-B ⁅W, X⁆ ⁅V, X'⁆ = 0` for all `V`, for an
invariant inner product `B`, then `W ∈ 𝔞`. -/
private theorem mem_of_forall_neg_lie_lie_eq_zero (hBp : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : LinearMap.BilinForm.lieInvariant L B) {𝔞 : Set L} (h𝔞 : ∀ Z ∈ 𝔞, ⁅X, Z⁆ = 0)
    (hX : ∀ Z : L, ⁅X, Z⁆ = 0 → Z ∈ 𝔞) (hX' : ∀ Z : L, ⁅X', Z⁆ = 0 → Z ∈ 𝔞) {W : L}
    (hW : ∀ V : L, -B ⁅W, X⁆ ⁅V, X'⁆ = 0) : W ∈ 𝔞 := by
  have hdef : ∀ c, B c c = 0 → c = 0 := fun c hc ↦ by
    by_contra h
    exact (hBp c h).ne' hc
  have h1 : ⁅X', ⁅W, X⁆⁆ = 0 := by
    refine hdef _ ?_
    have h := hW ⁅X', ⁅W, X⁆⁆
    rw [← lie_skew ⁅X', ⁅W, X⁆⁆ X', map_neg, neg_neg] at h
    rw [hB, h, neg_zero]
  have ha := hX' _ h1
  have h2 : ⁅W, X⁆ = 0 := by
    refine hdef _ ?_
    nth_rewrite 1 [← lie_skew W X]
    rw [map_neg, LinearMap.neg_apply, hB, h𝔞 _ ha, map_zero, neg_neg]
  exact hX W (by rw [← lie_skew, h2, neg_zero])

/-- **Even index of the Hessian form.** For commuting `X`, `X'` and an invariant inner product `B`
on a finite-dimensional Lie algebra, the quadratic form `W ↦ -B ⁅W, X⁆ ⁅W, X'⁆` has even negative
index. -/
theorem even_sigNeg_neg_lie_lie [FiniteDimensional ℝ L] (hBs : B.IsSymm)
    (hBp : ∀ v, v ≠ 0 → 0 < B v v) (hB : LinearMap.BilinForm.lieInvariant L B)
    (hXX' : ⁅X, X'⁆ = 0) (Q : QuadraticForm ℝ L) (hQ : ∀ W, Q W = -B ⁅W, X⁆ ⁅W, X'⁆) :
    Even (sigNeg Q) := by
  refine even_sigNeg_of_skew_comp B hBs hBp (LieAlgebra.ad ℝ L X) (LieAlgebra.ad ℝ L X')
    (fun v w ↦ hB X v w) (fun v w ↦ hB X' v w) (LinearMap.ext fun v ↦ ?_) Q fun v ↦ ?_
  · simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    rw [leibniz_lie, hXX', zero_lie, zero_add]
  · simp only [LieAlgebra.ad_apply]
    rw [hQ, hB X' ⁅X, v⁆ v, ← lie_skew v X, ← lie_skew v X']
    simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- For an invariant positive definite form, `B ⁅W, X⁆ X'` vanishes for all `W` exactly when
`⁅X, X'⁆ = 0`. -/
private theorem forall_lie_apply_eq_zero_iff (hBp : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : LinearMap.BilinForm.lieInvariant L B) :
    (∀ W : L, B ⁅W, X⁆ X' = 0) ↔ ⁅X, X'⁆ = 0 := by
  have h : ∀ W : L, B ⁅W, X⁆ X' = B W ⁅X, X'⁆ := fun W ↦ by
    rw [← lie_skew W X, map_neg, LinearMap.neg_apply, hB X W X', neg_neg]
  refine ⟨fun hW ↦ ?_, fun hXX' W ↦ by rw [h, hXX', map_zero]⟩
  by_contra hne
  have := hBp _ hne
  rw [← h, hW] at this
  exact this.false

/-- **Polarization of the Hessian form.** A symmetric bilinear form `H` whose diagonal is
`W ↦ -B ⁅W, X⁆ ⁅W, X'⁆` is `(W, V) ↦ -B ⁅W, X⁆ ⁅V, X'⁆`, for `B` symmetric and invariant and
`⁅X, X'⁆ = 0`. -/
private theorem apply_eq_neg_lie_lie_of_apply_self (hBs : B.IsSymm)
    (hB : LinearMap.BilinForm.lieInvariant L B) (hXX' : ⁅X, X'⁆ = 0)
    (H : LinearMap.BilinForm ℝ L) (hHs : ∀ W V, H W V = H V W)
    (hH : ∀ W, H W W = -B ⁅W, X⁆ ⁅W, X'⁆) (W V : L) : H W V = -B ⁅W, X⁆ ⁅V, X'⁆ := by
  have h := hH (W + V)
  have hs := neg_lie_lie_symm hBs hB hXX' W V
  simp only [map_add, LinearMap.add_apply, add_lie] at h
  rw [hH W, hH V, hHs V W] at h
  linarith

end HessianForm

section Height

open TauCeti TauCeti.Lie Function
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [I.Boundaryless] in
/-- The Lie algebra of a finite-dimensional Lie group is finite-dimensional. -/
theorem finiteDimensional_lieAlgebra : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

attribute [local instance] finiteDimensional_lieAlgebra

/-- The Lie algebra adjoint `Z ↦ ad Z = ⁅Z, ·⁆` as a continuous linear map into the bounded
operators. -/
private noncomputable def adCLM : LeftInvariantDerivation I G →L[ℝ]
    (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (LeftInvariantDerivation I G →ₗ[ℝ]
      LeftInvariantDerivation I G) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun Z W : LeftInvariantDerivation I G ↦ ⁅Z, W⁆) add_lie smul_lie lie_add
        lie_smul)

omit [I.Boundaryless] in
private theorem adCLM_apply (Z W : LeftInvariantDerivation I G) : adCLM Z W = ⁅Z, W⁆ :=
  rfl

/-- **The left translates of the exponential**, `Z ↦ g exp Z` followed by the projection to
`G ⧸ K`: smooth maps from the Lie algebra which are submersions at `0`
(`TopComb.isRegularPoint_cosetExp`), used to compute derivatives on `G ⧸ K`. -/
noncomputable def cosetExp (K : Subgroup G) (g : G) (Z : LeftInvariantDerivation I G) : G ⧸ K :=
  ((g * lieExp (I := I) Z : G) : G ⧸ K)

omit [I.Boundaryless] in
/-- The map `Z ↦ g exp Z K` sends `0` to `gK`. -/
theorem cosetExp_zero (K : Subgroup G) (g : G) :
    cosetExp K g (0 : LeftInvariantDerivation I G) = (g : G ⧸ K) := by
  rw [cosetExp, lieExp_zero, mul_one]

/-- The maps `Z ↦ g exp Z K` are smooth. -/
theorem contMDiff_cosetExp {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    ContMDiff 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ∞
      (cosetExp (I := I) K g) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  exact (Subgroup.contMDiff_quotientMk hK).comp (contMDiff_mul_left.comp contMDiff_lieExp)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] in
/-- Left translations have surjective differentials. -/
private theorem surjective_mfderiv_mul_left (g x : G) : Surjective (mfderiv I I (g * ·) x) := by
  intro v
  have hd : ∀ a y : G, MDifferentiableAt I I (a * ·) y := fun a y ↦
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (g * x) (hd g (g⁻¹ * (g * x))) (hd g⁻¹ (g * x))
  have hid : ((g * ·) ∘ (g⁻¹ * ·) : G → G) = id := funext fun y ↦ by simp
  rw [hid, mfderiv_id] at h
  refine ⟨mfderiv I I (g⁻¹ * ·) (g * x) v, ?_⟩
  have h' := congrArg (fun L ↦ L v) h
  simp only [ContinuousLinearMap.id_apply] at h'
  rw [inv_mul_cancel_left] at h'
  exact h'.symm

/-- **The maps `Z ↦ g exp Z K` are submersions at `0`.** -/
theorem isRegularPoint_cosetExp {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    IsRegularPoint 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (cosetExp (I := I) K g) 0 := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have hπ := Subgroup.isSubmersion_quotientMk (I := I) hK
  have hexp := (isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)).isInvertible_mfderiv
    (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, LeftInvariantDerivation I G) I
      (fun Z ↦ g * lieExp (I := I) Z) 0 :=
    (contMDiff_mul_left.comp contMDiff_lieExp).mdifferentiableAt (by simp)
  rw [isRegularPoint_iff]
  change Surjective (mfderiv _ _ ((QuotientGroup.mk : G → G ⧸ K) ∘
    (fun Z ↦ g * lieExp (I := I) Z)) 0)
  rw [mfderiv_comp 0 (hπ.contMDiff.mdifferentiableAt (by simp)) hd]
  refine (hπ.surjective_mfderiv (by simp) _).comp ?_
  change Surjective (mfderiv _ _ ((g * ·) ∘ lieExp (I := I) (G := G)) 0)
  rw [mfderiv_comp 0 ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_lieExp (I := I) (G := G)).mdifferentiableAt (by simp))]
  exact (surjective_mfderiv_mul_left g _).comp hexp.surjective

/-- **The maps `Z ↦ g exp Z K` are constant along `Lie(K)`**: their differential at
`0` vanishes on the Lie algebra of `K`. -/
theorem mfderiv_cosetExp_apply_eq_zero {K : Subgroup G} (hK : IsClosed (K : Set G)) (g : G)
    {W : LeftInvariantDerivation I G} (hW : W ∈ lieSubalgebraOfSubgroup (I := I) K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (cosetExp (I := I) K g) 0 W = 0 := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have hγ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, LeftInvariantDerivation I G) (fun c : ℝ ↦ c • W) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight W) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).smul_const W)
  suffices h : ∀ z, (fun c : ℝ ↦ c • W) 0 = z →
      mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        (cosetExp (I := I) K g) z W = 0 from h 0 (zero_smul ℝ W)
  rintro z rfl
  have hφ : HasMFDerivAt 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (cosetExp (I := I) K g) ((fun c : ℝ ↦ c • W) 0)
      (mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        (cosetExp (I := I) K g) ((fun c : ℝ ↦ c • W) 0)) :=
    ((contMDiff_cosetExp hK g).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hφ.comp (0 : ℝ) hγ
  have hconst : (cosetExp (I := I) K g ∘ fun c : ℝ ↦ c • W) = fun _ ↦ (g : G ⧸ K) := by
    funext c
    refine QuotientGroup.eq.2 ?_
    simpa using lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hK hW c
  rw [hconst] at h1
  have h2 := congrArg (· (1 : ℝ)) (hasMFDerivAt_unique h1 (hasMFDerivAt_const _ _))
  change mfderiv 𝓘(ℝ, LeftInvariantDerivation I G) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
    (cosetExp (I := I) K g) ((fun c : ℝ ↦ c • W) 0) ((1 : ℝ) • W) = 0 at h2
  rwa [one_smul] at h2

/-- **The height function** `gK ↦ B (Ad g X) X` on `G ⧸ K`, for a bilinear form `B` on the Lie
algebra and an element `X` of it. It is well defined when `Ad` of `K` fixes `X`
(`TopComb.weylHeight_mk`); for `K` a maximal torus and `X` generic in its Lie algebra it is a Morse
function whose critical points are the Weyl group (`TopComb.isMorse_weylHeight`). -/
noncomputable def weylHeight (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (X : LeftInvariantDerivation I G) (K : Subgroup G) (q : G ⧸ K) : ℝ :=
  B (Ad (I := I) q.out X) X

variable {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {X : LeftInvariantDerivation I G} {K : Subgroup G}

omit [I.Boundaryless] [T2Space G] in
/-- The height function at `gK` is `B (Ad g X) X`. -/
theorem weylHeight_mk (hKX : ∀ k ∈ K, Ad (I := I) k X = X) (g : G) :
    weylHeight B X K (g : G ⧸ K) = B (Ad (I := I) g X) X := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [weylHeight, hk, Ad_mul, LieEquiv.trans_apply, hKX k k.2]

/-- The height function is smooth. -/
theorem contMDiff_weylHeight (hK : IsClosed (K : Set G)) (hKX : ∀ k ∈ K, Ad (I := I) k X = X) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hK
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ) ∞ (weylHeight B X K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  refine ((Subgroup.isSubmersion_quotientMk (I := I) hK).contMDiff_comp_iff
    QuotientGroup.mk_surjective le_rfl).1 ?_
  have hc : weylHeight B X K ∘ (QuotientGroup.mk : G → G ⧸ K) =
      fun g ↦ LinearMap.toContinuousLinearMap (B.flip X)
        (continuousAdjointRepresentation (I := I) g X) := by
    funext g
    simp [weylHeight_mk hKX, continuousAdjointRepresentation_apply]
  rw [hc]
  exact (LinearMap.toContinuousLinearMap (B.flip X)).contDiff.comp_contMDiff
    ((contMDiff_continuousAdjointRepresentation (I := I) (G := G)).clm_apply contMDiff_const)

/-- The linear functional `Y ↦ B (Ad g Y) X`. -/
private noncomputable def heightFunctional (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (X : LeftInvariantDerivation I G) (g : G) : LeftInvariantDerivation I G →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (B.flip X)).comp (continuousAdjointRepresentation (I := I) g)

omit [I.Boundaryless] in
private theorem heightFunctional_apply (g : G) (Y : LeftInvariantDerivation I G) :
    heightFunctional B X g Y = B (Ad (I := I) g Y) X := by
  simp [heightFunctional, continuousAdjointRepresentation_apply]

omit [I.Boundaryless] in
/-- Along the map `Z ↦ g exp Z K`, the height function is an exponential orbit. -/
private theorem weylHeight_comp_cosetExp (hKX : ∀ k ∈ K, Ad (I := I) k X = X) (g : G) :
    weylHeight B X K ∘ cosetExp (I := I) K g =
      fun Z ↦ heightFunctional B X g (NormedSpace.exp (adCLM Z) X) := by
  funext Z
  rw [comp_apply, cosetExp, weylHeight_mk hKX, Ad_mul, LieEquiv.trans_apply,
    LeftInvariantDerivation.Ad_lieExp_apply, heightFunctional_apply]
  rfl

omit [I.Boundaryless] in
private theorem fderiv_weylHeight_comp_cosetExp_apply (hKX : ∀ k ∈ K, Ad (I := I) k X = X) (g : G)
    (W : LeftInvariantDerivation I G) :
    fderiv ℝ (weylHeight B X K ∘ cosetExp (I := I) K g) 0 W = B (Ad (I := I) g ⁅W, X⁆) X := by
  rw [weylHeight_comp_cosetExp hKX, (hasFDerivAt_expOrbit_zero adCLM _ X).fderiv]
  simp [adCLM_apply, heightFunctional_apply]

omit [I.Boundaryless] in
private theorem fderiv_fderiv_weylHeight_comp_cosetExp_apply_self
    (hKX : ∀ k ∈ K, Ad (I := I) k X = X) (g : G) (W : LeftInvariantDerivation I G) :
    fderiv ℝ (fderiv ℝ (weylHeight B X K ∘ cosetExp (I := I) K g)) 0 W W =
      B (Ad (I := I) g ⁅W, ⁅W, X⁆⁆) X := by
  rw [weylHeight_comp_cosetExp hKX, fderiv_fderiv_expOrbit_zero_apply_self, adCLM_apply,
    adCLM_apply, heightFunctional_apply]

omit [I.Boundaryless] [T2Space G] in
/-- Moving `Ad g` across an `Ad`-invariant form. -/
private theorem apply_Ad_eq (hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
    B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z) (g : G) (Y : LeftInvariantDerivation I G) :
    B (Ad (I := I) g Y) X = B Y (Ad (I := I) g⁻¹ X) := by
  rw [← hBAd g Y (Ad (I := I) g⁻¹ X), ← LieEquiv.trans_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
  rfl

end Height

section Morse

open TauCeti TauCeti.Lie Function
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {T : Subgroup G} {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {X : LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] finiteDimensional_lieAlgebra

omit [I.Boundaryless] [CompactSpace G] in
private theorem Ad_eq_of_mem_isTorus (hT : IsTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T) :
    ∀ k ∈ T, Ad (I := I) k X = X := fun _ hk ↦ by
  have := hT.isMulCommutative
  exact Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup hk hX

/-- **The critical points of the height function** on `G ⧸ T` are the cosets of the normalizer
of the maximal torus `T`, for a generic `X ∈ Lie(T)` and an invariant inner product `B`. -/
theorem mk_mem_criticalPoints_weylHeight_iff (hT : IsMaximalTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    (hBp : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : LinearMap.BilinForm.lieInvariant (LeftInvariantDerivation I G) B)
    (hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z) (g : G) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
    (g : G ⧸ T) ∈ criticalPoints 𝓘(ℝ, Subgroup.QuotientModelSpace I T) (weylHeight B X T) ↔
      g ∈ Subgroup.normalizer (T : Set G) := by
  have hK := hT.isTorus.isClosed
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have hKX := Ad_eq_of_mem_isTorus hT.isTorus hX
  have h := (isRegularPoint_cosetExp hK g).mem_criticalPoints_comp_iff
    ((contMDiff_cosetExp hK g).mdifferentiableAt (by simp))
    ((contMDiff_weylHeight (B := B) hK hKX).mdifferentiableAt (by simp))
  rw [cosetExp_zero] at h
  rw [← h, mem_criticalPoints_iff_fderiv_eq_zero]
  have hiff : fderiv ℝ (weylHeight B X T ∘ cosetExp (I := I) T g) 0 = 0 ↔
      ∀ W : LeftInvariantDerivation I G, B ⁅W, X⁆ (Ad (I := I) g⁻¹ X) = 0 := by
    refine ⟨fun h0 W ↦ ?_, fun hW ↦ ContinuousLinearMap.ext fun W ↦ ?_⟩
    · have := congrArg (· W) h0
      simp only [fderiv_weylHeight_comp_cosetExp_apply hKX, apply_Ad_eq hBAd] at this
      simpa using this
    · rw [fderiv_weylHeight_comp_cosetExp_apply hKX, apply_Ad_eq hBAd, hW]
      rfl
  rw [hiff, forall_lie_apply_eq_zero_iff hBp hB]
  refine ⟨fun h0 ↦ mem_normalizer_of_Ad_inv_mem hT hX hgen (mem_of_lie_eq_zero hT hgen h0),
    fun hg ↦ ?_⟩
  have := hT.isTorus.isMulCommutative
  exact lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX
    (Ad_mem_lieSubalgebraOfSubgroup (inv_mem hg) hX)

omit [I.Boundaryless] [CompactSpace G] in
/-- **The Hessian of the height function along the map `Z ↦ n exp Z T`** at a point of
the normalizer: `(W, V) ↦ -B ⁅W, X⁆ ⁅V, Ad n⁻¹ X⁆`. -/
private theorem fderiv_fderiv_weylHeight_comp_cosetExp_apply (hT : IsMaximalTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T) (hBs : B.IsSymm)
    (hB : LinearMap.BilinForm.lieInvariant (LeftInvariantDerivation I G) B)
    (hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z)
    {n : G} (hn : n ∈ Subgroup.normalizer (T : Set G)) (W V : LeftInvariantDerivation I G) :
    fderiv ℝ (fderiv ℝ (weylHeight B X T ∘ cosetExp (I := I) T n)) 0 W V =
      -B ⁅W, X⁆ ⁅V, Ad (I := I) n⁻¹ X⁆ := by
  have hKX := Ad_eq_of_mem_isTorus hT.isTorus hX
  have := hT.isTorus.isMulCommutative
  have hXX' : ⁅X, Ad (I := I) n⁻¹ X⁆ = 0 := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX
    (Ad_mem_lieSubalgebraOfSubgroup (inv_mem hn) hX)
  have hF : ContDiff ℝ ⊤ (weylHeight B X T ∘ cosetExp (I := I) T n) := by
    rw [weylHeight_comp_cosetExp hKX]
    exact contDiff_expOrbit _ _ _
  have hsymm := hF.contDiffAt (x := 0).isSymmSndFDerivAt (by simp)
  have h := apply_eq_neg_lie_lie_of_apply_self hBs hB hXX'
    (fderiv ℝ (fderiv ℝ (weylHeight B X T ∘ cosetExp (I := I) T n)) 0).toBilinForm
    (fun W V ↦ by simpa using hsymm W V) (fun W ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply,
        fderiv_fderiv_weylHeight_comp_cosetExp_apply_self hKX, apply_Ad_eq hBAd, hB W ⁅W, X⁆])
    W V
  simpa using h

/-- **The critical points of the height function are nondegenerate.** -/
theorem isManifoldNondegenerateCriticalPoint_weylHeight (hT : IsMaximalTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    (hBs : B.IsSymm) (hBp : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : LinearMap.BilinForm.lieInvariant (LeftInvariantDerivation I G) B)
    (hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z)
    {n : G} (hn : n ∈ Subgroup.normalizer (T : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Subgroup.QuotientModelSpace I T)
      (weylHeight B X T) (n : G ⧸ T) := by
  have hK := hT.isTorus.isClosed
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have hKX := Ad_eq_of_mem_isTorus hT.isTorus hX
  have := hT.isTorus.isMulCommutative
  have hf := contMDiff_weylHeight (B := B) hK hKX
  have hcrit := (mk_mem_criticalPoints_weylHeight_iff hT hX hgen hBp hB hBAd n).2 hn
  have hreg := isRegularPoint_cosetExp (I := I) hK n
  rw [← cosetExp_zero (I := I) T n] at hcrit ⊢
  rw [isManifoldNondegenerateCriticalPoint_iff_criticalHessian]
  refine ⟨hf.contMDiffAt.of_le (by simp), mem_criticalPoints.1 hcrit,
    criticalHessian_isInvertible_of_injective ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)⟩
  obtain ⟨W, rfl⟩ := isRegularPoint_iff.1 hreg v
  have hker := hreg.ker_criticalHessian_comp (hf.contMDiffAt.of_le (by simp))
    ((contMDiff_cosetExp hK n).contMDiffAt.of_le (by simp)) hcrit
  have hW : W ∈ (criticalHessian 𝓘(ℝ, LeftInvariantDerivation I G)
      (weylHeight B X T ∘ cosetExp (I := I) T n) 0).ker := by
    rw [hker]
    exact hv
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, criticalHessian_modelSpace] at hW
  have hmem : W ∈ (lieSubalgebraOfSubgroup (I := I) T : Set (LeftInvariantDerivation I G)) :=
    mem_of_forall_neg_lie_lie_eq_zero hBp hB
      (fun Z hZ ↦ lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX hZ)
      (fun Z hZ ↦ mem_of_lie_eq_zero hT hgen hZ)
      (fun Z hZ ↦ mem_of_lie_Ad_eq_zero hT hgen (inv_mem hn) hZ) fun V ↦ by
        have h := fderiv_fderiv_weylHeight_comp_cosetExp_apply hT hX hBs hB hBAd hn W V
        have hW' : fderiv ℝ (fderiv ℝ (weylHeight B X T ∘ cosetExp (I := I) T n)) 0
            (W : LeftInvariantDerivation I G) = 0 := hW
        rw [hW'] at h
        exact h.symm
  exact mfderiv_cosetExp_apply_eq_zero hK n hmem

/-- **The Morse indices of the height function are even.** -/
theorem even_manifoldMorseIndex_weylHeight (hT : IsMaximalTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    (hBs : B.IsSymm) (hBp : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : LinearMap.BilinForm.lieInvariant (LeftInvariantDerivation I G) B)
    (hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z)
    {n : G} (hn : n ∈ Subgroup.normalizer (T : Set G)) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
    Even (manifoldMorseIndex 𝓘(ℝ, Subgroup.QuotientModelSpace I T) (weylHeight B X T)
      (n : G ⧸ T)) := by
  have hK := hT.isTorus.isClosed
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have hKX := Ad_eq_of_mem_isTorus hT.isTorus hX
  have := hT.isTorus.isMulCommutative
  have hf := contMDiff_weylHeight (B := B) hK hKX
  have hcrit := (mk_mem_criticalPoints_weylHeight_iff hT hX hgen hBp hB hBAd n).2 hn
  have hreg := isRegularPoint_cosetExp (I := I) hK n
  rw [← cosetExp_zero (I := I) T n] at hcrit ⊢
  rw [← hreg.manifoldMorseIndex_comp (hf.contMDiffAt.of_le (by simp))
    ((contMDiff_cosetExp hK n).contMDiffAt.of_le (by simp)) hcrit,
    manifoldMorseIndex_modelSpace, morseIndex_def]
  have hXX' : ⁅X, Ad (I := I) n⁻¹ X⁆ = 0 := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX
    (Ad_mem_lieSubalgebraOfSubgroup (inv_mem hn) hX)
  exact even_sigNeg_neg_lie_lie hBs hBp hB hXX' _ fun W ↦ by
    rw [hessianQuadraticForm_apply,
      fderiv_fderiv_weylHeight_comp_cosetExp_apply hT hX hBs hB hBAd hn]

/-- **The height function is a Morse function** on `G ⧸ T`, for a maximal torus `T` of a compact
Lie group, a generic `X ∈ Lie(T)` and an invariant inner product `B` on the Lie algebra. -/
theorem isMorse_weylHeight (hT : IsMaximalTorus T)
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T)
    (hgen : ∀ h : G, Commute h (lieExp (I := I) X) → h ∈ Subgroup.centralizer (T : Set G))
    (hBs : B.IsSymm) (hBp : ∀ v, v ≠ 0 → 0 < B v v)
    (hB : LinearMap.BilinForm.lieInvariant (LeftInvariantDerivation I G) B)
    (hBAd : ∀ (g : G) (Y Z : LeftInvariantDerivation I G),
      B (Ad (I := I) g Y) (Ad (I := I) g Z) = B Y Z) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I hT.isTorus.isClosed
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I T) (weylHeight B X T) := by
  have hK := hT.isTorus.isClosed
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hK
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
  refine ⟨(contMDiff_weylHeight hK (Ad_eq_of_mem_isTorus hT.isTorus hX)).contMDiffOn,
    fun q _ hq ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact isManifoldNondegenerateCriticalPoint_weylHeight hT hX hgen hBs hBp hB hBAd
    ((mk_mem_criticalPoints_weylHeight_iff hT hX hgen hBp hB hBAd g).1 hq)

end Morse

end TopComb
