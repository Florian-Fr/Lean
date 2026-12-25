module

public import TopComb.GenusLocalization.FixedIntegrals
public import TopComb.StageLocalization.NormalTubes

/-!
# The contribution of a fixed point component as an integral over a stage

Let `F` be a component of the fixed set of the circle in `M` with an equivariant tube whose normal
bundle is the sum of the parts `ν_i` of the weights `i = 1, …, m` of a bundle `E`, and let `w` be an
element of the circle. The contribution of `F` to a coefficient of the localization formula is the
value `∫_F E_w⁻¹ G` for the product `E_w` of the Euler classes of the `ν_i` with `wⁱ = 1` and for a
coefficient `G` of the total class, both with `u` replaced by `2`. It is the integral of a class `b`
of the stage with `b E_w = G (u / 2)^q`.

* `TopComb.GenusLocalization.liftedEuler`: the Euler class `C_{ν_i}(i U)` over `H^{ev}(F)[U]`;
* `TopComb.GenusLocalization.fixedComponent`: the data of `F` for the theorem on the vanishing of
  the sum of the contributions;
* `TopComb.GenusLocalization.exists_integral_eq`: the class `b`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction TauCeti Module Topology Polynomial

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

theorem rootOf_eq_one_iff {c : Circle} : rootOf c = 1 ↔ c = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rootOf_one⟩
  by_contra hc
  exact rootOf_sq_ne_one hc (by rw [h, one_pow])

theorem isHomogeneousPoly_iff {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {𝒜 : ℕ → Submodule K A} {d : ℕ} {P : A[X]} :
    IsHomogeneousPoly 𝒜 d P ↔ P ∈ polynomialDegree 𝒜 d :=
  ⟨fun h q ↦ ⟨h.coeff_mem q, h.coeff_eq_zero q⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

section Stage

variable {F : Type} [TopologicalSpace F] [MulAction Circle F]
  (hF : ∀ (g : Circle) (x : F), g • x = x) (N : ℕ)

/-- The image of a homogeneous polynomial of degree `d` is a class of degree `2d`. -/
theorem stageEval_mem {d : ℕ} {P : (EvenCohomology ℂ (TopCat.of F))[X]}
    (hP : IsHomogeneousPoly (evenDegree ℂ (TopCat.of F)) d P) :
    CircleBundle.stageEval hF N P ∈
      evenDegree ℂ (TopCat.of (Stage (ScalarSphere N) F)) d := by
  change P.eval₂ _ _ ∈ _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.natDegree_le)]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hi : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  obtain ⟨a, ha⟩ := hP.coeff_mem i hi
  have h₁ : stageCoeff hF ℂ N (P.coeff i) ∈
      evenDegree ℂ (TopCat.of (Stage (ScalarSphere N) F)) (d - i) :=
    ⟨_, (evenMap_evenClass _ _ a).symm.trans (congrArg _ ha)⟩
  have h₂ : evenClass even_two (stageUnit F N ℂ) ∈
      evenDegree ℂ (TopCat.of (Stage (ScalarSphere N) F)) 1 := ⟨_, rfl⟩
  have h₃ := SetLike.mul_mem_graded h₁ (SetLike.pow_mem_graded i h₂)
  rwa [smul_eq_mul, mul_one, Nat.sub_add_cancel hi] at h₃

/-- The restriction to the fibre `F` is the coefficient of `U⁰`. -/
theorem evenMap_fiberIncl_stageEval (z : ScalarSphere N)
    (P : (EvenCohomology ℂ (TopCat.of F))[X]) :
    evenMap (TopCat.ofHom (fiberIncl F z)) (CircleBundle.stageEval hF N P) = P.coeff 0 := by
  have h : ((evenMap (K := ℂ) (TopCat.ofHom (fiberIncl F z))).toRingHom.comp
      (CircleBundle.stageEval hF N)) = constantCoeff := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · refine (congrArg (evenMap (TopCat.ofHom (fiberIncl F z)))
        (eval₂_C (stageCoeff hF ℂ N) _)).trans (Eq.trans ?_ (coeff_C_zero (a := a)).symm)
      exact ((evenMap_comp _ _ a).symm.trans (evenMap_id a))
    · refine (congrArg (evenMap (TopCat.ofHom (fiberIncl F z)))
        (eval₂_X (stageCoeff hF ℂ N) _)).trans (Eq.trans ?_ (coeff_X_zero).symm)
      refine (evenMap_evenClass _ _ _).trans ?_
      exact (congrArg _ (pull_fiberIncl_pull_stageProj _ _ z two_ne_zero _)).trans (map_zero _)
  exact DFunLike.congr_fun h P

end Stage

variable {n m : ℕ} {F : Type} [TopologicalSpace F] [MulAction Circle F]
  (hF : ∀ (g : Circle) (x : F), g • x = x) (S : CircleBundle F n)

/-- **The Euler class** `C_{E_m}(m U)` of the part of the weight `m`, over `H^{ev}(F)[U]`. -/
def liftedEuler (m : ℕ) : (EvenCohomology ℂ (TopCat.of F))[X] :=
  (polyOf ℂ (S.weightPart hF m).bundle).eval₂ C (m • Polynomial.X)

theorem eval_two_liftedEuler (m : ℕ) : (liftedEuler hF S m).eval 2 =
    (polyOf ℂ (S.weightPart hF m).bundle).eval (algebraMap ℂ _ (2 * ((m : ℕ) : ℤ))) := by
  rw [liftedEuler, ← coe_evalRingHom, hom_eval₂]
  have h : (evalRingHom (2 : EvenCohomology ℂ (TopCat.of F))).comp C = .id _ :=
    RingHom.ext fun a ↦ eval_C
  rw [h, Polynomial.eval, coe_evalRingHom, eval_smul, eval_X, nsmul_eq_mul, map_mul, map_ofNat,
    Int.cast_natCast, map_natCast, mul_comm]

variable [ConnectedSpace F]

omit [MulAction Circle F] in
theorem nontrivial_evenCohomology : Nontrivial (EvenCohomology ℂ (TopCat.of F)) :=
  ⟨1, 0, fun h ↦ Volovikov.singularCohomologyZeroOne_ne_zero (F := ℂ) (X := TopCat.of F)
    (Classical.arbitrary F) (evenClass_injective Even.zero (h.trans (map_zero _).symm))⟩

omit [MulAction Circle F] in
theorem natDegree_polyOf {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {G : ComplexProjectionBundle F V} {r : ℕ} (hr : G.HasRank r) :
    (polyOf ℂ G).natDegree = r := by
  have := nontrivial_evenCohomology (F := F)
  rw [polyOf_eq ℂ hr]
  exact (hr.isMonicOfRank_chernPoly ℂ).natDegree_eq

theorem isHomogeneousPoly_liftedEuler {m r : ℕ} (hr : (S.weightPart hF m).bundle.HasRank r) :
    IsHomogeneousPoly (evenDegree ℂ (TopCat.of F)) r (liftedEuler hF S m) := by
  have hd := natDegree_polyOf hr
  rw [liftedEuler, eval₂_eq_sum_range, hd]
  refine .sum _ fun i hi ↦ ?_
  have hi : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h₁ := hasHomogeneousCoeff_polyOf (S.weightPart hF m).bundle (r - i) (by omega)
  rw [hd, Nat.sub_sub_self hi] at h₁
  have h₂ := IsHomogeneousPoly.C_mul_X_pow h₁ (m : ℂ) i
  rw [Nat.sub_add_cancel hi, map_natCast, map_natCast, ← nsmul_eq_mul] at h₂
  exact h₂

theorem stageEval_liftedEuler {k : Fin m → ℕ} {r : Fin m → ℕ}
    (hr : ∀ i, (S.weightPart hF (k i)).bundle.HasRank (r i)) (N : ℕ) (i : Fin m) :
    CircleBundle.stageEval hF N (liftedEuler hF S (k i)) =
      WeightModel.eulerFactor hF hr N ℂ k i := by
  rw [liftedEuler, hom_eval₂, polyOf_eq ℂ (hr i), WeightModel.eulerFactor, map_nsmul]
  refine congrArg₂ (fun f b ↦ eval₂ f (k i • b) _) (RingHom.ext fun a ↦ eval₂_C _ _) (eval₂_X _ _)

omit [MulAction Circle F] in
/-- The coefficients of the Chern polynomials are nilpotent, if the cohomology vanishes in large
degrees. -/
theorem lowerNilpotent_polyOf {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (G : ComplexProjectionBundle F V) {f : ℕ}
    (hlow : ∀ i, f < i → ∀ a ∈ evenDegree ℂ (TopCat.of F) i, a = 0) :
    LowerNilpotent (polyOf ℂ G) := fun i hi ↦ by
  have h := hasHomogeneousCoeff_polyOf G ((polyOf ℂ G).natDegree - i) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hi.le] at h
  refine ⟨f + 1, hlow _ ?_ _ (SetLike.pow_mem_graded (f + 1) h)⟩
  rw [smul_eq_mul]
  exact Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ (by omega))

/-! ### The data of a component -/

section Component

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] {τ : EquivariantTube Y F}
  (W : WeightModel τ (fun i : Fin m ↦ (i : ℕ) + 1)
    fun i ↦ (S.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle) {r : Fin m → ℕ}
  (hr : ∀ i : Fin m, (S.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i)) {f d : ℕ}
  (hd : 2 * f + 2 * ∑ i, r i = d) (ε : CohomologyGroup ℂ (TopCat.of Y) d →ₗ[ℂ] ℂ)
  (hlow : ∀ i, f < i → ∀ a ∈ evenDegree ℂ (TopCat.of F) i, a = 0) (hn : ∃ i, r i ≠ 0)
  (t : EvenCohomology ℂ (TopCat.of F))

/-- The Chern polynomials of the parts of the weights `1, …, m`. -/
def partPoly (m : ℕ) (i : Fin m) : (EvenCohomology ℂ (TopCat.of F))[X] :=
  polyOf ℂ (S.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle

/-- **The data of the component** `F` for the theorem on the vanishing of the sum of the
contributions of the fixed point components. -/
def fixedComponent : FixedComponent ℂ where
  Coh := EvenCohomology ℂ (TopCat.of F)
  grading := evenDegree ℂ (TopCat.of F)
  halfDim := f
  eval := integralForm W ε (hasRank_piSum hr) hd
  eval_eq_zero _ hi _ ha := integralForm_eq_zero W ε (hasRank_piSum hr) hd hi ha
  tangentClass := t
  Index := Fin m
  weight i := ((i : ℕ) + 1 : ℕ)
  weight_ne_zero i := by omega
  poly := partPoly hF S m
  monic i := monic_polyOf _
  lowerNilpotent i := lowerNilpotent_polyOf _ hlow
  homogeneous i := hasHomogeneousCoeff_polyOf _
  exists_normal := hn.imp fun i hi ↦ (natDegree_polyOf (hr i)).trans_ne hi

/-- The factors `ν_i` with `zⁱ = ε_i ν_i` for `w = z²`. -/
def rootFactor (m : ℕ) (w : Circle) (i : Fin m) : ℂˣ := rootOf (w ^ ((i : ℕ) + 1))

/-- The sum of the ranks of the parts of the weights `i` with `wⁱ = 1`. -/
def fixedPartRank (r : Fin m → ℕ) (w : Circle) : ℕ := open Classical in
  ∑ i : Fin m, if w ^ ((i : ℕ) + 1) = 1 then r i else 0

/-- Half the dimension of the component of the fixed set of `w` that contains `F`. -/
def fixedDim (f : ℕ) (r : Fin m → ℕ) (w : Circle) : ℕ := f + fixedPartRank r w

theorem localDim_fixedComponent (w : Circle) :
    (fixedComponent hF S W hr hd ε hlow hn t).localDim (rootFactor m w) = fixedDim f r w := by
  classical
  refine congrArg (f + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact if_congr rootOf_eq_one_iff (natDegree_polyOf (hr i)) rfl

/-- The number `z` with `z² = w` and the numbers `ε_i`, `ν_i` with `zⁱ = ε_i ν_i`. -/
theorem isLocalFactor_fixedComponent (z : Circle) :
    (fixedComponent hF S W hr hd ε hlow hn t).IsLocalFactor (Circle.toUnits z)
      (fun i : Fin m ↦ signOf z ((i : ℕ) + 1)) (rootFactor m (z ^ 2)) where
  sq_eq_one _ := signOf_mul_self _ _
  zpow_eq _ := coe_zpow_eq_signOf_mul z _
  eq_one_or _ := rootOf_eq_one_or _

variable (N : ℕ)

/-- The product `E_w` of the Euler classes of the parts of the weights `i` with `wⁱ = 1`. -/
def fixedStageEuler (w : Circle) : EvenCohomology ℂ (TopCat.of (Stage (ScalarSphere N) F)) :=
  open Classical in ∏ i : Fin m, if w ^ ((i : ℕ) + 1) = 1 then
    WeightModel.eulerFactor hF hr N ℂ (fun i ↦ (i : ℕ) + 1) i else 1

/-- The product `E_w` over `H^{ev}(F)[U]`. -/
def fixedLiftedEuler (m : ℕ) (w : Circle) : (EvenCohomology ℂ (TopCat.of F))[X] :=
  open Classical in ∏ i : Fin m,
    if w ^ ((i : ℕ) + 1) = 1 then liftedEuler hF S ((i : ℕ) + 1) else 1

include hr in
theorem isHomogeneousPoly_fixedLiftedEuler (w : Circle) : IsHomogeneousPoly
    (evenDegree ℂ (TopCat.of F)) (fixedPartRank r w) (fixedLiftedEuler hF S m w) :=
  .prod _ fun i _ ↦ by
    split_ifs
    · exact isHomogeneousPoly_liftedEuler hF S (hr i)
    · exact .one

theorem stageEval_fixedLiftedEuler (w : Circle) :
    CircleBundle.stageEval hF N (fixedLiftedEuler hF S m w) = fixedStageEuler hF S hr N w := by
  classical
  rw [fixedStageEuler, fixedLiftedEuler, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [apply_ite (CircleBundle.stageEval hF N), map_one]
  exact if_congr Iff.rfl (stageEval_liftedEuler hF S (k := fun i ↦ (i : ℕ) + 1) hr N i) rfl

/-- The class `E_w` has the degree `2 ∑_{wⁱ = 1} r_i`. -/
theorem fixedStageEuler_mem (w : Circle) : fixedStageEuler hF S hr N w ∈
    evenDegree ℂ (TopCat.of (Stage (ScalarSphere N) F)) (fixedPartRank r w) := by
  rw [← stageEval_fixedLiftedEuler]
  exact stageEval_mem hF N (isHomogeneousPoly_fixedLiftedEuler hF S hr w)

variable (w : Circle)

include hlow in
/-- **The contribution of a component as an integral.** For `j + q = f + ∑_{wⁱ = 1} r_i` there is a
class `b` of degree `2f` of the stage with `b E_w = G (u / 2)^q`, where `G` is the image under
`U ↦ u` of the coefficient of `xʲ` of the lifted class, and its integral is the corresponding term
of the contribution. -/
theorem exists_integral_eq [ContinuousConstSMul Circle Y]
    (ht : gradedHom (evenDegree ℂ (TopCat.of F)) t = tangentSeries (S.weightPart hF 0).bundle)
    (hG : (stageBundle hF (fun i : Fin m ↦ (S.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle)
      (fun i ↦ (i : ℕ) + 1) N).HasRank (∑ i, r i)) (z : ScalarSphere N) {j q : ℕ}
    (hj : j + q = fixedDim f r w) :
    ∃ b : CohomologyGroup ℂ (TopCat.of (Stage (ScalarSphere N) F)) (2 * f),
      evenClass (even_two_mul f) b * fixedStageEuler hF S hr N w =
        CircleBundle.stageEval hF N (PowerSeries.coeff j (S.liftedClass hF w m)) *
          ((2⁻¹ : ℂ) • evenClass even_two (stageUnit F N ℂ)) ^ q ∧
      τ.integral ε z (W.thom hF N hG ℂ) hd b =
        integralForm W ε (hasRank_piSum hr) hd
          (Ring.inverse (fixedEuler (rootFactor m w) (fun i ↦ ((i : ℕ) + 1 : ℕ))
            (partPoly hF S m)) * PowerSeries.coeff j (totalClass (evenDegree ℂ (TopCat.of F)) t
              (rootFactor m w) (fun i ↦ ((i : ℕ) + 1 : ℕ)) (partPoly hF S m))) := by
  classical
  let G := PowerSeries.coeff j (S.liftedClass hF w m)
  have hP := isHomogeneousPoly_fixedLiftedEuler hF S hr w
  have hGh : IsHomogeneousPoly (evenDegree ℂ (TopCat.of F)) j G :=
    isHomogeneousPoly_iff.2 (CircleBundle.coeff_liftedClass_mem hF S w m j)
  have hP₂ : (fixedLiftedEuler hF S m w).eval 2 = fixedEuler (rootFactor m w)
      (fun i ↦ ((i : ℕ) + 1 : ℕ)) (partPoly hF S m) := by
    rw [fixedEuler, fixedLiftedEuler, eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [apply_ite (Polynomial.eval 2), eval_one]
    exact if_congr rootOf_eq_one_iff.symm (eval_two_liftedEuler hF S _) rfl
  have hG₂ : G.eval 2 = PowerSeries.coeff j (totalClass (evenDegree ℂ (TopCat.of F)) t
      (rootFactor m w) (fun i ↦ ((i : ℕ) + 1 : ℕ)) (partPoly hF S m)) := by
    refine (PowerSeries.coeff_map (evalRingHom 2) j _).symm.trans ?_
    rw [CircleBundle.map_liftedClass_two, ← ht]
    rfl
  have hu : IsUnit ((fixedLiftedEuler hF S m w).eval 2) := by
    rw [hP₂]
    exact isUnit_fixedEuler _ (fun i ↦ by omega) (fun i ↦ monic_polyOf _)
      fun i ↦ lowerNilpotent_polyOf _ hlow
  obtain ⟨B, hB, hBP, hB₀⟩ := exists_quotient (evenDegree ℂ (TopCat.of F)) hlow hP hGh hj.symm hu
  obtain ⟨b, hb⟩ := stageEval_mem hF N hB
  refine ⟨b, ?_, ?_⟩
  · have h₁ := stageEval_fixedLiftedEuler hF S hr N w
    have h₂ : CircleBundle.stageEval hF N (C (algebraMap ℂ _ 2⁻¹) * Polynomial.X) =
        (2⁻¹ : ℂ) • evenClass even_two (stageUnit F N ℂ) := by
      rw [map_mul, Algebra.smul_def]
      exact congrArg₂ (· * ·) ((eval₂_C (stageCoeff hF ℂ N) _).trans (AlgHom.commutes _ _))
        (eval₂_X (stageCoeff hF ℂ N) _)
    rw [hb, ← h₁, ← map_mul, hBP, map_mul, map_pow, h₂]
  · rw [integral_thom W ε (hasRank_piSum hr) hd hF hG z b, hb, evenMap_fiberIncl_stageEval, hB₀,
      integralForm_proj, hP₂, hG₂]

include hlow in
/-- **The coefficients of the contribution as integrals.** The coefficient of `u⁻ʲ` of the
contribution of `F` at `z eᵘ` with `z² = w` is `∏ ε_i^{r_i} ∫_F b` for a class `b` with
`b E_w = G (u / 2)ʲ`. -/
theorem exists_localCoeff_eq [ContinuousConstSMul Circle Y]
    (ht : gradedHom (evenDegree ℂ (TopCat.of F)) t = tangentSeries (S.weightPart hF 0).bundle)
    (hG : (stageBundle hF (fun i : Fin m ↦ (S.weightPart hF ((i : ℕ) + 1 : ℕ)).bundle)
      (fun i ↦ (i : ℕ) + 1) N).HasRank (∑ i, r i)) (z : ScalarSphere N) {j : ℕ}
    (hj : j ≤ fixedDim f r w) :
    ∃ b : CohomologyGroup ℂ (TopCat.of (Stage (ScalarSphere N) F)) (2 * f),
      evenClass (even_two_mul f) b * fixedStageEuler hF S hr N w =
        CircleBundle.stageEval hF N
          (PowerSeries.coeff (fixedDim f r w - j) (S.liftedClass hF w m)) *
            ((2⁻¹ : ℂ) • evenClass even_two (stageUnit F N ℂ)) ^ j ∧
      ∀ e : Fin m → ℂ, (fixedComponent hF S W hr hd ε hlow hn t).localCoeff e
        (rootFactor m w) j = (∏ i, e i ^ r i) * τ.integral ε z (W.thom hF N hG ℂ) hd b := by
  obtain ⟨b, h₁, h₂⟩ := exists_integral_eq hF S W hr hd ε hlow t N w ht hG z
    (Nat.sub_add_cancel hj)
  refine ⟨b, h₁, fun e ↦ ?_⟩
  have h := localDim_fixedComponent hF S W hr hd ε hlow hn t w
  rw [h₂, ← h]
  exact (ite_eq_left (h.symm ▸ hj)).trans (congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦
    congrArg (e i ^ ·) (natDegree_polyOf (hr i))))

theorem localCoeff_eq_zero {j : ℕ} (hj : ¬ j ≤ fixedDim f r w) (e : Fin m → ℂ) :
    (fixedComponent hF S W hr hd ε hlow hn t).localCoeff e (rootFactor m w) j = 0 :=
  ite_eq_right ((localDim_fixedComponent hF S W hr hd ε hlow hn t w).symm ▸ hj)

end Component

end TopComb.GenusLocalization
