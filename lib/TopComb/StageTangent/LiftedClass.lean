module

public import TopComb.StageTangent.LocalClass
public import TopComb.StageTangent.PolynomialGrading

/-!
# The restriction of the local class to the fixed point components

Let `w` act trivially on `X`, let `E` be an equivariant bundle over `X` with a conjugation, and let
`ι : F → X` be an equivariant map, where the circle acts trivially on the connected space `F`. The
even cohomology of the stage `F_N = ℂℙᴺ × F` is an algebra over `A = H^{ev}(F; ℂ)` with the element
`u` of degree `2`. The restriction of the local class to `F_N` is, up to a sign, the image under
`U ↦ u` of the lifted class

`f_1(E_0)^{1/2} ∏_{m ≥ 1} f_{ν(wᵐ)}(C_{E_m}(T + m U))`

over the polynomial ring `A[U]`. The map `U ↦ 2` sends the lifted class to the product of
`f_1(E_0)^{1/2}` and the classes `TopComb.CircleSigns.weightClass` of the `E_m`. The element `2 ∈ ℂ`
is not homogeneous, so there is no homomorphism from the cohomology of the stage with `u ↦ 2`.

* `TopComb.StageTangent.tangentSeries`: the class `f_1(E)^{1/2}`;
* `TopComb.StageTangent.CircleBundle.liftedClass`: the lifted class;
* `TopComb.StageTangent.CircleBundle.coeff_liftedClass_mem`: it is homogeneous;
* `TopComb.StageTangent.CircleBundle.map_liftedClass_unit`,
  `TopComb.StageTangent.CircleBundle.map_liftedClass_two`: its images for `U ↦ u` and `U ↦ 2`;
* `TopComb.StageTangent.RealStructure.map_localClass`: **the restriction of the local class**;
* `TopComb.StageTangent.CircleBundle.map_fiberIncl_localClass_one`: the restriction to the fibre `X`
  of the local class for `w = 1`;
* `TopComb.StageTangent.exists_gradedHom_eq`: a homogeneous power series is given by a class if the
  cohomology vanishes in large degrees.
-/

@[expose] public section

noncomputable section

open Set Function Module PowerSeries

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization CircleSigns

/-! ### The class of the fixed part -/

section TangentSeries

variable {X : Type} [TopologicalSpace X] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- **The class** `f_1(E)^{1/2}` with `f_1(x) = (x/2) / sinh(x/2)`. For `E = TM ⊗ ℂ` it is the power
series given by the parts of the `Â`-class of `M`. -/
def tangentSeries (E : ComplexProjectionBundle X V) : (EvenCohomology ℂ (TopCat.of X))⟦X⟧ :=
  halfClass (localSeries (1 : ℂˣ)) (polyOf ℂ E)

theorem coeff_tangentSeries_mem [ConnectedSpace X] (E : ComplexProjectionBundle X V) (j : ℕ) :
    coeff j (tangentSeries E) ∈ evenDegree ℂ (TopCat.of X) j :=
  coeff_halfClass_mem _ (constantCoeff_localSeries_ne_zero _ (.inl rfl)) (monic_polyOf E)
    (hasHomogeneousCoeff_polyOf E) j

end TangentSeries

/-- **Homogeneous power series are given by one class** if the graded algebra vanishes in large
degrees. -/
theorem exists_gradedHom_eq {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {M : ℕ} (hM : ∀ j, M ≤ j → 𝒜 j = ⊥) {f : A⟦X⟧}
    (hf : ∀ j, coeff j f ∈ 𝒜 j) : ∃ t : A, gradedHom 𝒜 t = f := by
  refine ⟨∑ j ∈ Finset.range M, coeff j f, ?_⟩
  rw [map_sum]
  ext i
  rw [map_sum, Finset.sum_congr rfl fun j _ ↦ by rw [gradedHom_of_mem 𝒜 (hf j), coeff_monomial],
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h₁ := hf i
    rw [hM i (not_lt.1 fun h' ↦ h (Finset.mem_range.2 h')), Submodule.mem_bot] at h₁
    exact h₁.symm

/-- If the coefficients of `P(T)` are homogeneous, then this is the case for `P(T + y)` with `y` of
degree `1`. -/
theorem hasHomogeneousCoeff_comp {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {P : Polynomial A} (h : HasHomogeneousCoeff 𝒜 P)
    {y : A} (hy : y ∈ 𝒜 1) :
    HasHomogeneousCoeff 𝒜 (P.comp (Polynomial.X + Polynomial.C y)) := by
  have hd : (P.comp (Polynomial.X + Polynomial.C y)).natDegree = P.natDegree :=
    (congrArg _ (Polynomial.taylor_apply y P).symm).trans (Polynomial.natDegree_taylor P y)
  intro i hi
  rw [hd] at hi ⊢
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  have hs' : s ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  by_cases h₁ : s < P.natDegree - i
  · rw [Nat.choose_eq_zero_of_lt h₁, Nat.cast_zero, mul_zero, mul_zero]
    exact Submodule.zero_mem _
  · have h₂ := h (P.natDegree - s) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hs'] at h₂
    have h₃ := SetLike.pow_mem_graded (s - (P.natDegree - i)) hy
    rw [smul_eq_mul, mul_one] at h₃
    have h₄ := SetLike.mul_mem_graded h₂ h₃
    rw [show P.natDegree - s + (s - (P.natDegree - i)) = i by omega] at h₄
    rw [← mul_assoc, mul_comm, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ h₄

namespace CircleBundle

variable {n : ℕ} {F : Type} [TopologicalSpace F] [MulAction Circle F]
  (hF : ∀ (g : Circle) (x : F), g • x = x) (E : CircleBundle F n) (w : Circle) (M : ℕ)

/-- The Chern polynomial `C_{E_m}(T + m U)` over `A[U]`. -/
def liftedPoly (m : ℕ) : Polynomial (Polynomial (EvenCohomology ℂ (TopCat.of F))) :=
  ((polyOf ℂ (E.weightPart hF m).bundle).map Polynomial.C).comp
    (Polynomial.X + Polynomial.C (m • Polynomial.X))

/-- **The lifted class** `f_1(E_0)^{1/2} ∏_{m = 1}^M f_{ν(wᵐ)}(C_{E_m}(T + m U))` over the
polynomial ring `A[U]` over `A = H^{ev}(F; ℂ)`. -/
def liftedClass : (Polynomial (EvenCohomology ℂ (TopCat.of F)))⟦X⟧ :=
  PowerSeries.map Polynomial.C (tangentSeries (E.weightPart hF 0).bundle) *
    ∏ i : Fin M, fieldClass (localSeries (rootOf (w ^ ((i : ℕ) + 1))))
      (E.liftedPoly hF ((i : ℕ) + 1))

omit [MulAction Circle F] in
/-- The class `f_1(P)^{1/2}` is natural for the homomorphisms of continuous maps. -/
theorem map_halfClass_evenMap {Y : Type} [TopologicalSpace Y] (g : C(Y, F))
    {P : Polynomial (EvenCohomology ℂ (TopCat.of F))} (hP : P.Monic) :
    PowerSeries.map (evenMap (TopCat.ofHom g)).toRingHom (halfClass (localSeries (1 : ℂˣ)) P) =
      halfClass (localSeries (1 : ℂˣ)) (P.map (evenMap (TopCat.ofHom g)).toRingHom) := by
  generalize evenMap (K := ℂ) (TopCat.ofHom g) = φ
  exact map_halfClass φ (constantCoeff_localSeries_ne_zero _ (.inl rfl)) hP

variable [ConnectedSpace F]

theorem monic_liftedPoly (m : ℕ) : (E.liftedPoly hF m).Monic :=
  ((monic_polyOf _).map _).comp_X_add_C _

/-- **The coefficient of `xʲ` of the lifted class is homogeneous** of degree `j` in `A[U]`, where
the classes in `H^{2i}(F; ℂ)` have degree `i` and `U` has degree `1`. -/
theorem coeff_liftedClass_mem (j : ℕ) : coeff j (E.liftedClass hF w M) ∈
    polynomialDegree (evenDegree ℂ (TopCat.of F)) j := by
  refine coeff_mul_mem _ (fun j ↦ ?_) (coeff_prod_mem _ _ fun i _ ↦ coeff_fieldClass_mem _
    (constantCoeff_localSeries_rootOf _) (E.monic_liftedPoly hF _) ?_) j
  · rw [coeff_map]
    exact C_mem_polynomialDegree (coeff_tangentSeries_mem _ j)
  · refine hasHomogeneousCoeff_comp _ (fun l hl ↦ ?_)
      (Submodule.smul_of_tower_mem _ _ (X_mem_polynomialDegree _))
    rcases subsingleton_or_nontrivial
      (Polynomial (EvenCohomology ℂ (TopCat.of F))) with h | h
    · convert Submodule.zero_mem (polynomialDegree (evenDegree ℂ (TopCat.of F)) l)
    · rw [(monic_polyOf _).natDegree_map] at hl ⊢
      rw [Polynomial.coeff_map]
      exact C_mem_polynomialDegree (hasHomogeneousCoeff_polyOf _ l hl)

variable {E}

theorem map_liftedClass {B : Type} [CommRing B] [Algebra ℂ B]
    (φ : Polynomial (EvenCohomology ℂ (TopCat.of F)) →ₐ[ℂ] B) :
    PowerSeries.map φ.toRingHom (E.liftedClass hF w M) =
      PowerSeries.map (φ.toRingHom.comp Polynomial.C) (tangentSeries (E.weightPart hF 0).bundle) *
        ∏ i : Fin M, fieldClass (localSeries (rootOf (w ^ ((i : ℕ) + 1))))
          (((polyOf ℂ (E.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle).map
            (φ.toRingHom.comp Polynomial.C)).comp
              (Polynomial.X + Polynomial.C (((i : ℕ) + 1) • φ Polynomial.X))) := by
  rw [liftedClass, map_mul, map_prod, ← RingHom.comp_apply, ← PowerSeries.map_comp]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  refine (map_fieldClass φ (constantCoeff_localSeries_rootOf _) (E.monic_liftedPoly hF _)).trans
    (congrArg _ ?_)
  change Polynomial.map φ.toRingHom _ = _
  rw [liftedPoly, Polynomial.map_comp, Polynomial.map_map, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, map_nsmul]
  rfl

/-- **The image of the lifted class for** `U ↦ 2`: the product of `f_1(E_0)^{1/2}` and the classes
of the `E_m` with the weights `m`. -/
theorem map_liftedClass_two :
    PowerSeries.map (Polynomial.evalRingHom 2) (E.liftedClass hF w M) =
      tangentSeries (E.weightPart hF 0).bundle *
        ∏ i : Fin M, weightClass (rootOf (w ^ ((i : ℕ) + 1))) ((i : ℕ) + 1 : ℕ)
          (polyOf ℂ (E.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle) := by
  let φ : Polynomial (EvenCohomology ℂ (TopCat.of F)) →ₐ[ℂ] EvenCohomology ℂ (TopCat.of F) :=
    { Polynomial.evalRingHom 2 with commutes' := fun c ↦ Polynomial.eval_C }
  have h : φ.toRingHom.comp Polynomial.C = .id _ := RingHom.ext fun a ↦ Polynomial.eval_C
  refine (map_liftedClass hF w M φ).trans ?_
  rw [h, PowerSeries.map_id]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [Polynomial.map_id, weightClass, Polynomial.taylor_apply]
  have h₁ : (((i : ℕ) + 1) • φ Polynomial.X : EvenCohomology ℂ (TopCat.of F)) =
      algebraMap ℂ _ (2 * (((i : ℕ) + 1 : ℕ) : ℤ)) := by
    have h₂ : φ Polynomial.X = 2 := Polynomial.eval_X
    rw [h₂, nsmul_eq_mul, map_mul, map_ofNat, Int.cast_natCast, map_natCast, mul_comm]
  rw [h₁]
  rfl

/-- The homomorphism `A[U] → H^{ev}(F_N; ℂ)` with `U ↦ u`. -/
def stageEval (N : ℕ) : Polynomial (EvenCohomology ℂ (TopCat.of F)) →+*
    EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) F)) :=
  Polynomial.eval₂RingHom (stageCoeff hF ℂ N) (evenClass even_two (stageUnit F N ℂ))

/-- **The image of the lifted class for** `U ↦ u`. -/
theorem map_liftedClass_unit (N : ℕ) :
    PowerSeries.map (stageEval hF N) (E.liftedClass hF w M) =
      halfClass (localSeries (1 : ℂˣ)) (E.weightPoly N hF 0) *
        ∏ i : Fin M, fieldClass (localSeries (rootOf (w ^ ((i : ℕ) + 1))))
          (E.weightPoly N hF ((i : ℕ) + 1 : ℕ)) := by
  let φ : Polynomial (EvenCohomology ℂ (TopCat.of F)) →ₐ[ℂ]
      EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) F)) :=
    { stageEval hF N with
      commutes' := fun c ↦ (Polynomial.eval₂_C _ _).trans (AlgHom.commutes _ c) }
  have h : φ.toRingHom.comp Polynomial.C = stageCoeff hF ℂ N :=
    RingHom.ext fun a ↦ Polynomial.eval₂_C _ _
  have hu : φ Polynomial.X = evenClass even_two (stageUnit F N ℂ) := Polynomial.eval₂_X _ _
  have hp (m : ℕ) : E.weightPoly N hF m =
      ((polyOf ℂ (E.weightPart hF m).bundle).map (stageCoeff hF ℂ N)).comp
        (Polynomial.X + Polynomial.C (m • evenClass even_two (stageUnit F N ℂ))) := by
    obtain ⟨r, hr⟩ := (E.weightPart hF m).bundle.exists_hasRank
    exact polyOf_stage_weightPart ℂ hF hr N
  refine (map_liftedClass hF w M φ).trans ?_
  rw [h, hu]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun i _ ↦ by rw [hp])
  refine (map_halfClass_evenMap (stageFixedProj hF (ScalarSphere N)) (monic_polyOf _)).trans
    (congrArg _ ?_)
  have h₀ := hp 0
  rw [zero_smul, map_zero, add_zero, Polynomial.comp_X] at h₀
  exact h₀.symm

end CircleBundle

/-! ### The case `w = 1` -/

section One

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ConnectedSpace X]
  (E : CircleBundle X n) (N : ℕ)

/-- **The local class for** `w = 1` is the class `f_1(E_N)^{1/2}` over the stage. -/
theorem CircleBundle.localClass_one :
    E.localClass 1 (fun x ↦ one_smul _ x) N = tangentSeries (E.stage N) := by
  have h₁ : E.eigenPoly 1 (fun x ↦ one_smul _ x) N 1 = polyOf ℂ (E.stage N) := by
    refine congrArg (fun B ↦ polyOf ℂ B) (ext_fiber fun z ↦ ?_)
    induction z using Quotient.inductionOn with | _ z
    ext v
    refine mem_fiber_stage.trans (Iff.trans ?_ mem_fiber_stage.symm)
    refine exists_congr fun v ↦ and_congr_left fun _ ↦ mem_fiber_part.trans (and_iff_left ?_)
    exact coordProj_eq_self_iff.2 fun i hi ↦ absurd (one_zpow _) hi
  have hone := circle_one_ne_neg_one
  have h₂ : E.eigenPoly 1 (fun x ↦ one_smul _ x) N (-1) = 1 :=
    polyOf_stage_of_rank_zero N (hasRank_part_zero _ fun i hi ↦ hone ((one_zpow _).symm.trans hi))
  have h₃ : E.upperValues 1 = ∅ := by
    classical
    refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
    obtain ⟨h, h'⟩ := Finset.mem_filter.1 hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rw [one_zpow, Circle.coe_one, Complex.one_im] at h'
    exact lt_irrefl _ h'
  rw [localClass, h₁, h₂, h₃, Finset.prod_empty, mul_one,
    halfClass_one (constantCoeff_localSeries_rootOf _), mul_one, rootOf_one]
  rfl

/-- **The restriction to the fibre** `X` of the local class for `w = 1` is `f_1(E)^{1/2}`. -/
theorem CircleBundle.map_fiberIncl_localClass_one (z : ScalarSphere N) :
    PowerSeries.map (evenMap (TopCat.ofHom (fiberIncl X z))).toRingHom
      (E.localClass 1 (fun x ↦ one_smul _ x) N) = tangentSeries E.bundle := by
  obtain ⟨r, hr⟩ := E.bundle.exists_hasRank
  rw [localClass_one]
  refine (CircleBundle.map_halfClass_evenMap (fiberIncl X z) (E.monic_polyOf_stage N)).trans
    (congrArg _ ?_)
  exact (polyOf_fiberMap ℂ (E.fiberInclMap z) hr (hasRank_stage hr N)).symm

end One

namespace RealStructure

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MulAction Circle X] [ConnectedSpace X]
  {E : CircleBundle X n} (J : RealStructure E) {w : Circle} (hw : ∀ x : X, w • x = x) {F : Type}
  [TopologicalSpace F] [MulAction Circle F] [ConnectedSpace F]
  (hF : ∀ (g : Circle) (x : F), g • x = x) (f : C(F, X))
  (hf : ∀ (g : Circle) x, f (g • x) = g • f x)

include J in
/-- **The restriction of the local class to a fixed point component.** Let `f : F → X` be
equivariant, where the circle acts trivially on `F`, let `M` be a bound for the absolute values of
the weights of `E`, and let `r_m` be the rank of the part `E_m` of `f^*E`. The restriction of the
local class to the stage of `F` is `(-1)^s` times the image of the lifted class under `U ↦ u`, where
`s` is the sum of the `r_m` for the `m = 1, …, M` with `Im wᵐ < 0`. -/
theorem map_localClass (N : ℕ) {M : ℕ} (hM : ∀ i, |E.weight i| ≤ M) {r : Fin M → ℕ}
    (hr : ∀ i : Fin M, ((E.pullback f hf).weightPart hF ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i)) :
    PowerSeries.map (evenMap (TopCat.ofHom (stageMap (ScalarSphere N) f hf))).toRingHom
      (E.localClass w hw N) =
        (-1) ^ (∑ i : Fin M, if ((w ^ ((i : ℕ) + 1) : Circle) : ℂ).im < 0 then r i else 0) *
          PowerSeries.map (CircleBundle.stageEval hF N)
            ((E.pullback f hf).liftedClass hF w M) := by
  rw [CircleBundle.map_localClass_pullback hw f hf (hF w), CircleBundle.map_liftedClass_unit,
    ← mul_assoc]
  exact (J.pullback f hf).localClass_of_trivial hF N w hM hr

end RealStructure

end TopComb.StageTangent
