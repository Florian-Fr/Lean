module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TopComb.ChernClasses.EvenSpheres
public import TopComb.CircleBoundaryIndex.CollapseCohomology
public import TopComb.FramedManifolds.TopClass
public import TopComb.KTheory.ComplexProjectiveRing
public import TopComb.KTheory.UnitaryHomotopySuspension

/-!
# The power sum of the Bott class is `m!` times an integral generator

Let `X` be a sphere of dimension `2m`, `m > 0`. The class `s_m(x) / m!` in the top cohomology is
integral for every element `x` of `K(X)`, and it is a generator for a generator `x` of the reduced
K-group.

* `TopComb.RealSphereBundles.exists_generator_kPowerSum`: **there are a generator `g` of
  `H²ᵐ(X; ℤ)` and a generator `β` of the reduced K-group of `X` with `s_m(β) = m! g`** in the
  cohomology with coefficients in every field;
* `TopComb.RealSphereBundles.exists_kPowerSum_sphereBottK_eq`: the statement for the Bott class of
  the one-point compactification `S^V` of a complex vector space `V`.

Let `q : ℂPᵐ → S^V` be the collapse of the hyperplane `ℂPᵐ⁻¹`, and let `L` be the tautological line
bundle. The elements of `K(ℂPᵐ)` that vanish on the hyperplane are the multiples of `(L - 1)ᵐ`
(`TopComb.RealSphereBundles.exists_eq_smul_cpY_pow`), and `(L - 1)ᵐ` is itself a pullback along `q`,
so that `q^* β = ± (L - 1)ᵐ`. The power sum of this element is `± m! c₁(L)ᵐ`. The pullback `q^*` is
injective in the degree `2m` for all fields of coefficients
(`TopComb.RealSphereBundles.injective_modelCollapse`). For the fields `ℤ / p` this shows that `q^*`
takes a generator of the integral cohomology to a generator
(`TopComb.RealSphereBundles.exists_isUnit_modelCollapse`).

* `TopComb.RealSphereBundles.exists_eq_smul_of_changeRing_eq_zero`: an integral class is divisible
  by `p` if its reduction modulo `p` vanishes;
* `TopComb.RealSphereBundles.evalInt_changeRing`: the values of integral classes on integral
  homology classes are integers.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Module Matrix Metric Function Topology
open TopComb.KTheory TopComb.BurnsideRing TopComb.SimplexCochains TopComb.FramedManifolds
open scoped OnePoint

namespace TopComb.RealSphereBundles

/-! ### Reduction modulo a prime number -/

section Reduction

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- **Classes with a vanishing reduction**: an integral class whose reduction modulo `p ≠ 0` is zero
is divisible by `p`. -/
theorem exists_eq_smul_of_changeRing_eq_zero {p : ℕ} (hp : p ≠ 0)
    {g : CohomologyGroup ℤ (TopCat.of X) (n + 1)}
    (h : changeRing (Int.castRingHom (ZMod p)) (n + 1) g = 0) :
    ∃ x : CohomologyGroup ℤ (TopCat.of X) (n + 1), g = (p : ℤ) • x := by
  obtain ⟨φ, hφ⟩ := exists_represents g
  obtain ⟨θ, hθ⟩ := (represents_changeRing (Int.castRingHom (ZMod p)) hφ).eq_zero_iff.1 h
  choose s hs using ZMod.intCast_surjective (n := p)
  let β : Sing (TopCat.of X) n → ℤ := fun σ ↦ s (θ σ)
  have h1 (σ) : ((φ σ - coboundary β σ : ℤ) : ZMod p) = 0 := by
    have h2 := coboundary_map (Int.castAddHom (ZMod p)) β σ
    rw [show (fun τ ↦ (Int.castAddHom (ZMod p)) (β τ)) = θ from funext fun τ ↦ hs _, hθ] at h2
    rw [Int.cast_sub, sub_eq_zero]
    exact h2
  have h3 (σ) : ∃ z : ℤ, φ σ - coboundary β σ = p * z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (h1 σ)
  choose γ hγ using h3
  have h4 : φ - (p : ℤ) • γ = coboundary β := funext fun σ ↦ by
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hγ, sub_sub_cancel]
  have hc : IsCocycle γ := fun σ ↦ by
    have h := congrFun (congrArg coboundary (sub_eq_iff_eq_add.1 h4)) σ
    rw [coboundary_add, coboundary_zsmul, coboundary_coboundary, zero_add,
      show coboundary φ σ = 0 from hφ.isCocycle σ] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (Int.natCast_ne_zero.2 hp)
  obtain ⟨x, hx⟩ := hc.exists_represents (M := ModuleCat.of ℤ ℤ)
  exact ⟨x, (hφ.unique ((hx.smul (p : ℤ)).of_isCoboundary (ψ := φ) ⟨β, h4.symm⟩)).trans
    (Int.cast_smul_eq_zsmul ℤ (p : ℤ) x)⟩

/-- The evaluation of an integral class on an integral homology class, after a change of rings. -/
theorem evalInt_changeRing {k : Type} [CommRing k]
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) (g : AbsH ℤ X n) :
    evalInt z (changeRing (Int.castRingHom k) n g) = ((evalInt z g : ℤ) : k) := by
  let c : intCoeff ℤ ⟶ intCoeff k := ModuleCat.ofHom (Int.castAddHom k).toIntLinearMap
  have h : toInt n (changeRing (Int.castRingHom k) n g : AbsH k X n) =
      HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of X)).chainComplex
      (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ c) n (toInt n g) := by
    obtain ⟨φ, h₁, h₂⟩ := sameCochain_toInt g
    exact (sameCochain_toInt _).unique ⟨fun σ ↦ ((φ σ : ℤ) : k),
      represents_changeRing (Int.castRingHom k) h₁, h₂.coefficient c⟩
  rw [evalInt_apply, h]
  exact ConcreteCategory.congr_hom
    ((TopCat.of X).singularKronecker_coefficient_naturality ℤ c n (toInt n g)) z

end Reduction

/-! ### The projective space -/

section Projective

open TauCeti.ComplexProjectiveSpace ComplexProjectionBundle

variable (k : ℕ)

theorem bijective_modelToCP : Bijective (modelToCP k) := by
  constructor
  · intro y y' h
    obtain ⟨z, rfl⟩ := (modelBundle (k + 1)).isOrbitMap_line.surjective y
    obtain ⟨z', rfl⟩ := (modelBundle (k + 1)).isOrbitMap_line.surjective y'
    rw [modelToCP_line, modelToCP_line, mk_eq_mk_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ((modelBundle (k + 1)).isOrbitMap_line.eq_iff _ _).2 ?_
    refine ⟨⟨(c : ℂ), mem_sphere_zero_iff_norm.2 (norm_eq_of_mem_sphere c)⟩, ?_⟩
    exact Sph.ext (Subsingleton.elim _ _) (congrArg Subtype.val hc)
  · intro x
    obtain ⟨w, rfl⟩ := mk_surjective k x
    refine ⟨(modelBundle (k + 1)).line (.of () w.1 (mem_modelBundle _)
      (norm_eq_of_mem_sphere w)), ?_⟩
    rw [modelToCP_line]
    rfl

instance compactSpace_modelProjective : CompactSpace (modelBundle (k + 1)).Projective := by
  let f : sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1 → (modelBundle (k + 1)).Sph := fun w ↦
    .of () w.1 (mem_modelBundle _) (norm_eq_of_mem_sphere w)
  have hf : Continuous f := Sph.continuous_iff.2 ⟨continuous_const, continuous_subtype_val⟩
  have hs : Surjective f := fun z ↦
    ⟨⟨z.vec, mem_sphere_zero_iff_norm.2 z.norm_vec⟩, Sph.ext (Subsingleton.elim _ _) rfl⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hs.compactSpace hf
  exact (modelBundle (k + 1)).isOrbitMap_line.surjective.compactSpace
    (modelBundle (k + 1)).line.continuous

/-- The projective bundle of `ℂᵏ⁺¹` over a point is the projective space. -/
def modelCPHomeomorph : (modelBundle (k + 1)).Projective ≃ₜ TauCeti.ComplexProjectiveSpace k :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_modelToCP k))
    (modelToCP k).continuous

/-- The top power `xᵏ` of the class of the projective space `ℂPᵏ`. -/
def topPower (R : Type) [CommRing R] :
    CohomologyGroup R (TopCat.of (modelBundle (k + 1)).Projective) (2 * k) :=
  degreePow ((modelBundle (k + 1)).taut R) k

theorem changeRing_topPower (R : Type) [CommRing R] :
    changeRing (Int.castRingHom R) (2 * k) (topPower k ℤ) = topPower k R := by
  have h1 : changeRing (Int.castRingHom R) 2 ((modelBundle (k + 1)).taut ℤ) =
      (modelBundle (k + 1)).taut R :=
    (changeRing_cohomologyMap _ _ _).trans (congrArg _ (changeRing_chernGenerator _))
  have h2 (i : ℕ) : changeRing (Int.castRingHom R) (2 * i)
      (degreePow ((modelBundle (k + 1)).taut ℤ) i) =
        degreePow ((modelBundle (k + 1)).taut R) i := by
    induction i with
    | zero => exact changeRing_cohomologyOne _
    | succ i ih =>
      refine (changeRing_cohomologyCup _ _ _ _).trans ?_
      rw [h1, ih]
      rfl
  exact h2 k

theorem smul_topPower_injective (R : Type) [CommRing R] :
    Injective fun a : R ↦ a • topPower k R := (bijective_smul_modelTaut k R le_rfl).1

theorem exists_smul_topPower_eq (R : Type) [CommRing R]
    (x : CohomologyGroup R (TopCat.of (modelBundle (k + 1)).Projective) (2 * k)) :
    ∃ a : R, a • topPower k R = x := (bijective_smul_modelTaut k R le_rfl).2 x

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (hV : finrank ℂ V = k + 1)

/-- The map from the projective bundle of `ℂᵏ⁺²` to the sphere `S^V` that collapses a
hyperplane. -/
def modelCollapse : C((modelBundle (k + 2)).Projective, OnePoint V) :=
  (cellCollapse k hV).comp (modelToCP (k + 1))

/-- An element of `K(ℂPᵏ⁺¹)` that vanishes on the hyperplane is a multiple of `(L - 1)ᵏ⁺¹`. -/
theorem exists_eq_smul_cpY_pow {a : K (TauCeti.ComplexProjectiveSpace (k + 1))}
    (ha : pull (cpHyperplane k) a = 0) : ∃ l : ℤ, a = l • cpY (k + 1) ^ (k + 1) := by
  obtain ⟨p, rfl⟩ := exists_cpEval_eq (k + 1) a
  rw [pull_cpHyperplane_cpEval, cpEval_eq_zero_iff] at ha
  obtain ⟨q, rfl⟩ := ha
  obtain ⟨q', n, rfl⟩ := exists_eq_X_mul_add_intCast q
  refine ⟨n, ?_⟩
  have h : cpY (k + 1) ^ (k + 1) * cpY (k + 1) = 0 := by
    rw [← pow_succ, cpY_pow_eq_zero]
  rw [cpEval, map_mul, map_pow, Polynomial.aeval_X, map_add, map_mul, Polynomial.aeval_X,
    map_intCast, mul_add, ← mul_assoc, h, zero_mul, zero_add, zsmul_eq_mul, mul_comm]

/-- The power sum of the pullback of `(L - 1)ᵏ⁺¹`. -/
theorem cohomologyMap_kPowerSum_cpY_pow (R : Type) [CommRing R] :
    cohomologyMap (TopCat.ofHom (modelToCP (k + 1))) (2 * (k + 1))
      (kPowerSum _ R k.succ_pos (cpY (k + 1) ^ (k + 1))) =
        (((-1) ^ (k + 1) * ((k + 1).factorial : ℤ) : ℤ) : R) • topPower (k + 1) R := by
  refine evenClass_injective (even_two_mul (k + 1)) ?_
  have h1 : evenMap (TopCat.ofHom (modelToCP (k + 1))) ((hasRank_cpLine (k + 1)).evenChern R 1) =
      -evenClass even_two ((modelBundle (k + 1 + 1)).taut R) := by
    refine (evenMap_evenClass _ _ _).trans ?_
    rw [← (tautToCpLine (k + 1)).chernClass_eq R (hasRank_tautLine _) (hasRank_cpLine (k + 1)) 1,
      chernClass_tautLine, map_neg]
  have h2 : evenClass (even_two_mul (k + 1)) (topPower (k + 1) R) =
      evenClass even_two ((modelBundle (k + 1 + 1)).taut R) ^ (k + 1) :=
    Subtype.ext (cohomologyOf_degreePow _ _)
  rw [← evenMap_evenClass, cpY, evenClass_kPowerSum_sub_one_pow R (hasRank_cpLine (k + 1)),
    map_mul, map_pow, map_natCast, h1, Int.cast_smul_eq_zsmul, map_zsmul, h2, neg_pow,
    zsmul_eq_mul]
  push_cast
  ring

theorem cohomologyMap_modelCollapse (R : Type) [CommRing R] (n : ℕ)
    (x : CohomologyGroup R (TopCat.of (OnePoint V)) n) :
    cohomologyMap (TopCat.ofHom (modelCollapse k hV)) n x =
      cohomologyMap (TopCat.ofHom (modelToCP (k + 1))) n
        (cohomologyMap (TopCat.ofHom (cellCollapse k hV)) n x) := by
  rw [← cohomologyMap_comp]
  rfl

/-- **The power sum of the Bott class on the projective space.** There is a sign `l` such that the
pullback of the power sum of the Bott class of `S^V` is `l m!` times the top power, for every
commutative ring of coefficients. -/
theorem exists_modelCollapse_kPowerSum [ConnectedSpace (OnePoint V)] :
    ∃ l : ℤ, l * l = 1 ∧ ∀ (R : Type) [CommRing R],
      cohomologyMap (TopCat.ofHom (modelCollapse k hV)) (2 * (k + 1))
        (kPowerSum (OnePoint V) R k.succ_pos (sphereBottK V)) =
          ((l * (k + 1).factorial : ℤ) : R) • topPower (k + 1) R := by
  have hi : IsClosedEmbedding (cpHyperplane k) :=
    (cpHyperplane k).continuous.isClosedEmbedding (injective_cpHyperplane k)
  have hq := isCollapse_cellCollapse k hV
  have hx : pull (cpHyperplane k) (cpY (k + 1) ^ (k + 1)) = 0 := by
    rw [map_pow, pull_cpHyperplane_cpY, cpY_pow_eq_zero]
  obtain ⟨y, hy, hr⟩ := exists_pull_eq_of_collapse hi hq hx
  obtain ⟨n, rfl⟩ := exists_eq_smul_sphereBottK hr
  have h1 : pull (cpHyperplane k) (pull (cellCollapse k hV) (sphereBottK V)) = 0 := by
    have h2 : (cellCollapse k hV).comp (cpHyperplane k) = .const _ (∞ : OnePoint V) :=
      ContinuousMap.ext fun x ↦ hq.map_eq _ ⟨x, rfl⟩
    let c : C(Unit, OnePoint V) := .const _ ∞
    have h3 : pull c (sphereBottK V) = 0 := by
      rw [K.eq_rankAt_of_contractible () (pull c (sphereBottK V)), K.rankAt_pull]
      exact (congrArg _ rankAt_infty_sphereBottK).trans Int.cast_zero
    have h4 : (cellCollapse k hV).comp (cpHyperplane k) = c.comp (.const _ ()) := h2
    rw [← RingHom.comp_apply, ← pull_comp, h4, pull_comp, RingHom.comp_apply, h3, map_zero]
  obtain ⟨l, hl⟩ := exists_eq_smul_cpY_pow k h1
  have h2 (R : Type) [CommRing R] :
      cohomologyMap (TopCat.ofHom (modelCollapse k hV)) (2 * (k + 1))
        (kPowerSum (OnePoint V) R k.succ_pos (sphereBottK V)) =
          ((l * (-1) ^ (k + 1) * (k + 1).factorial : ℤ) : R) • topPower (k + 1) R := by
    have h3 := congrArg (kPowerSum _ R k.succ_pos) hl
    rw [kPowerSum_pull, map_zsmul] at h3
    have h4 := congrArg (cohomologyMap (TopCat.ofHom (modelToCP (k + 1))) (2 * (k + 1))) h3
    rw [map_zsmul, cohomologyMap_kPowerSum_cpY_pow, ← Int.cast_smul_eq_zsmul R, smul_smul,
      ← Int.cast_mul, ← mul_assoc] at h4
    rw [cohomologyMap_modelCollapse]
    exact h4
  have h5 : n * l = 1 := by
    have h6 := congrArg (kPowerSum _ ℚ k.succ_pos) hy
    rw [map_zsmul, hl, smul_smul, map_zsmul] at h6
    have h7 := congrArg (cohomologyMap (TopCat.ofHom (modelToCP (k + 1))) (2 * (k + 1))) h6
    rw [map_zsmul, cohomologyMap_kPowerSum_cpY_pow, ← Int.cast_smul_eq_zsmul ℚ, smul_smul] at h7
    have h8 := smul_topPower_injective (k + 1) ℚ h7
    have h9 : ((-1) ^ (k + 1) * ((k + 1).factorial : ℤ) : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by decide)) (Int.natCast_ne_zero.2 (Nat.factorial_ne_zero _))
    exact mul_right_cancel₀ h9 ((Int.cast_injective (α := ℚ) (by exact_mod_cast h8)).trans
      (one_mul _).symm)
  refine ⟨l * (-1) ^ (k + 1), ?_, h2⟩
  have h6 : l * l = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n ((mul_comm _ _).trans h5)) with h | h <;>
      rw [h] <;> rfl
  rw [mul_mul_mul_comm, h6, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem bijective_cohomologyMap_modelToCP (R : Type) [CommRing R] (n : ℕ) :
    Bijective (cohomologyMap (K := R) (TopCat.ofHom (modelToCP k)) n) :=
  MooreSpace.bijective_cohomologyMap (modelCPHomeomorph k).toHomotopyEquiv R n

theorem not_subsingleton_cohomology_cp (F : Type) [Field F] :
    ¬Subsingleton (AbsH F (TauCeti.ComplexProjectiveSpace k) (2 * k)) := by
  intro h
  have h1 := (bijective_cohomologyMap_modelToCP k F (2 * k)).2.subsingleton
  exact one_ne_zero (smul_topPower_injective k F (a₁ := 1) (a₂ := 0) (h1.elim _ _))

/-- The complex coordinates of the projective space, as a real model on the vector space `V`. -/
def cpModel : ModelWithCorners ℝ V (Fin (k + 1) → ℂ) :=
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  (modelWithCornersSelf ℝ (Fin (k + 1) → ℂ)).transContinuousLinearEquiv
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by
      rw [finrank_real_of_complex, finrank_real_of_complex, hV, finrank_fin_fun]))

theorem boundaryless_cpModel : (cpModel k hV).Boundaryless := ⟨by
  rw [cpModel, ModelWithCorners.transContinuousLinearEquiv_range]
  simp⟩

theorem injective_cellCollapse (F : Type) [Field F] :
    Injective (cohomologyMap (K := F) (TopCat.ofHom (cellCollapse k hV)) (2 * (k + 1))) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hV' : finrank ℝ V = 2 * (k + 1) := by rw [finrank_real_of_complex, hV]
  have := boundaryless_cpModel k hV
  exact injective_absPull_collapse (k := F) (cpModel k hV) hV' (by omega)
    (isOpenEmbedding_cellMap k hV) (not_subsingleton_cohomology_cp (k + 1) F)

/-- The collapse of a hyperplane is injective in the top cohomology with coefficients in a
field. -/
theorem injective_modelCollapse (F : Type) [Field F] :
    Injective (cohomologyMap (K := F) (TopCat.ofHom (modelCollapse k hV)) (2 * (k + 1))) := by
  intro x y h
  rw [cohomologyMap_modelCollapse, cohomologyMap_modelCollapse] at h
  exact injective_cellCollapse k hV F ((bijective_cohomologyMap_modelToCP (k + 1) F _).1 h)

end Projective

/-! ### The integral generator -/

section Generator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The top integral cohomology of the sphere `S^V` is infinite cyclic. -/
theorem nonempty_topCohomology_equiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hE : finrank ℝ E = d + 1) :
    Nonempty (CohomologyGroup ℤ (TopCat.of (OnePoint E)) (d + 1) ≃+ ℤ) := by
  let e : OnePoint E ≃ₜ TopCat.sphere.{0} (d + 1) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (d + 2)) (by simp [hE])).trans
      (MooreSpace.sphereHomeomorph (d + 1)).symm
  have h1 := MooreSpace.bijective_cohomologyMap e.toHomotopyEquiv ℤ (d + 1)
  exact ⟨((LinearEquiv.ofBijective _ h1).symm.trans
    (singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ ℤ) d)).toAddEquiv⟩

/-- The collapse of a hyperplane takes a class of the top integral cohomology that is not divisible
by a number `p ≠ 1` to a generator. -/
theorem exists_isUnit_modelCollapse {k : ℕ} (hV : finrank ℂ V = k + 1)
    {g : CohomologyGroup ℤ (TopCat.of (OnePoint V)) (2 * (k + 1))}
    (hg : ∀ (p : ℕ) x, g = (p : ℤ) • x → p = 1) :
    ∃ b : ℤ, IsUnit b ∧
      cohomologyMap (TopCat.ofHom (modelCollapse k hV)) _ g = b • topPower (k + 1) ℤ := by
  obtain ⟨b, hb⟩ := exists_smul_topPower_eq (k + 1) ℤ
    (cohomologyMap (TopCat.ofHom (modelCollapse k hV)) _ g)
  refine ⟨b, ?_, hb.symm.trans (Int.cast_smul_eq_zsmul ℤ b _)⟩
  by_contra hu
  obtain ⟨p, hp, c, hc⟩ := Int.exists_prime_and_dvd (n := b) fun h ↦
    hu (Int.isUnit_iff_natAbs_eq.2 h)
  have hp' := Int.prime_iff_natAbs_prime.1 hp
  have : Fact p.natAbs.Prime := ⟨hp'⟩
  have h1 : changeRing (Int.castRingHom (ZMod p.natAbs)) _ g = 0 := by
    refine injective_modelCollapse k hV (ZMod p.natAbs) ?_
    rw [map_zero, ← changeRing_cohomologyMap, ← hb, changeRing_smul]
    have h2 : Int.castRingHom (ZMod p.natAbs) b = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 ⟨c, hc⟩)
    rw [h2, zero_smul]
  obtain ⟨x, hx⟩ := exists_eq_smul_of_changeRing_eq_zero (n := 2 * k + 1) hp'.ne_zero h1
  exact hp'.ne_one (hg _ x hx)

/-- **The power sum of the Bott class is `m!` times an integral generator.** Let `V` be a complex
vector space of dimension `m = k + 1`. There is a generator `g` of `H²ᵐ(S^V; ℤ)` such that
`s_m(β) = m! g` in the cohomology with coefficients in every field, for the Bott class `β`. -/
theorem exists_kPowerSum_sphereBottK_eq [ConnectedSpace (OnePoint V)] {k : ℕ}
    (hV : finrank ℂ V = k + 1) :
    ∃ g : CohomologyGroup ℤ (TopCat.of (OnePoint V)) (2 * (k + 1)),
      (∀ x, ∃ n : ℤ, x = n • g) ∧ (∀ n : ℤ, n • g = 0 → n = 0) ∧ ∀ (F : Type) [Field F],
        kPowerSum (OnePoint V) F k.succ_pos (sphereBottK V) =
          ((k + 1).factorial : ℤ) • changeRing (Int.castRingHom F) _ g := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hV' : finrank ℝ V = 2 * k + 1 + 1 := by rw [finrank_real_of_complex, hV]; ring
  obtain ⟨e⟩ := nonempty_topCohomology_equiv hV'
  let g₀ : CohomologyGroup ℤ (TopCat.of (OnePoint V)) (2 * (k + 1)) := e.symm 1
  have h0 (x : CohomologyGroup ℤ (TopCat.of (OnePoint V)) (2 * (k + 1))) : x = e x • g₀ :=
    e.injective (by rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one])
  obtain ⟨b, hb, hb'⟩ := exists_isUnit_modelCollapse hV (g := g₀) fun p x hx ↦ by
    have h1 := congrArg e hx
    rw [e.apply_symm_apply, map_zsmul, smul_eq_mul] at h1
    exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ h1.symm)
  obtain ⟨l, hl, hl'⟩ := exists_modelCollapse_kPowerSum k hV
  have hbb : b * b = 1 := Int.isUnit_mul_self hb
  refine ⟨(l * b) • g₀, fun x ↦ ⟨e x * (l * b), ?_⟩, fun n hn ↦ ?_, fun F _ ↦ ?_⟩
  · rw [smul_smul, mul_assoc, mul_mul_mul_comm, hl, hbb, mul_one, mul_one]
    exact h0 x
  · have h1 := congrArg e hn
    rw [map_zsmul, map_zsmul, e.apply_symm_apply, map_zero, smul_eq_mul, smul_eq_mul, mul_one] at h1
    refine (mul_eq_zero.1 h1).resolve_right fun h2 ↦ ?_
    have h3 : (l * b) * (l * b) = 1 := by rw [mul_mul_mul_comm, hl, hbb, mul_one]
    rw [h2, mul_zero] at h3
    exact zero_ne_one h3
  · refine injective_modelCollapse k hV F ?_
    have h1 : cohomologyMap (TopCat.ofHom (modelCollapse k hV)) _
        (changeRing (Int.castRingHom F) (2 * (k + 1)) g₀) = b • topPower (k + 1) F := by
      rw [← changeRing_cohomologyMap, hb', map_zsmul, changeRing_topPower]
    have h2 : ((k + 1).factorial : ℤ) * (l * b * b) = l * (k + 1).factorial := by
      rw [mul_assoc l, hbb, mul_one, mul_comm]
    rw [hl' F, map_zsmul, map_zsmul, map_zsmul, h1, Int.cast_smul_eq_zsmul, smul_smul, smul_smul,
      mul_assoc, h2]

end Generator

/-! ### Power sums of bundles over even spheres -/

section Spheres

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- **Integrality of the power sums over even spheres.** Let `X` be a sphere of dimension `2m`,
`m > 0`. There are a generator `g` of the infinite cyclic group `H²ᵐ(X; ℤ)` and an element `β` of
rank zero of `K(X)` such that every element of `K(X)` is the sum of its rank and of a multiple
of `β`, and such that `s_m(β) = m! g` in the cohomology with coefficients in every field. -/
theorem exists_generator_kPowerSum (e : X ≃ₜ sphere (0 : E) 1) (hE : finrank ℝ E = 2 * m + 1)
    (hm : 0 < m) : ∃ g : CohomologyGroup ℤ (TopCat.of X) (2 * m),
      (∀ x, ∃ n : ℤ, x = n • g) ∧ (∀ n : ℤ, n • g = 0 → n = 0) ∧
      ∃ β : K X, (∀ x, K.rankAt x β = 0) ∧ (∀ x (a : K X), ∃ n : ℤ, a = K.rankAt x a + n • β) ∧
        ∀ (F : Type) [Field F], kPowerSum X F hm β =
          (m.factorial : ℤ) • changeRing (Int.castRingHom F) _ g := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let V := EuclideanSpace ℂ (Fin (k + 1))
  have hV : finrank ℂ V = k + 1 := finrank_euclideanSpace_fin
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : ConnectedSpace (OnePoint V) := connectedSpace_onePoint
  obtain ⟨f⟩ := nonempty_onePoint_homeomorph_sphere (V := V) (E := E) (by
    rw [finrank_real_of_complex, hV, hE])
  let q : X ≃ₜ OnePoint V := e.trans f.symm
  let u : C(X, OnePoint V) := ⟨q, q.continuous⟩
  let v : C(OnePoint V, X) := ⟨q.symm, q.symm.continuous⟩
  have huv : v.comp u = .id X := ContinuousMap.ext q.symm_apply_apply
  have hvu : u.comp v = .id _ := ContinuousMap.ext q.apply_symm_apply
  obtain ⟨g, h1, h2, h3⟩ := exists_kPowerSum_sphereBottK_eq hV
  have h4 (x : CohomologyGroup ℤ (TopCat.of X) (2 * (k + 1))) :
      cohomologyMap (TopCat.ofHom u) _ (cohomologyMap (TopCat.ofHom v) _ x) = x := by
    rw [← cohomologyMap_comp, ← TopCat.ofHom_comp, huv]
    exact cohomologyMap_id _ x
  have h5 (x : CohomologyGroup ℤ (TopCat.of (OnePoint V)) (2 * (k + 1))) :
      cohomologyMap (TopCat.ofHom v) _ (cohomologyMap (TopCat.ofHom u) _ x) = x := by
    rw [← cohomologyMap_comp, ← TopCat.ofHom_comp, hvu]
    exact cohomologyMap_id _ x
  refine ⟨cohomologyMap (TopCat.ofHom u) _ g, fun x ↦ ?_, fun n hn ↦ h2 n ?_,
    pull u (sphereBottK V), fun x ↦ ?_, fun x a ↦ ?_, fun F _ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h1 (cohomologyMap (TopCat.ofHom v) _ x)
    exact ⟨n, by rw [← map_zsmul, ← hn, h4]⟩
  · rw [← h5 (n • g), map_zsmul (cohomologyMap (TopCat.ofHom u) _), hn, map_zero]
  · rw [K.rankAt_pull, K.rankAt_eq_rankAt _ ∞]
    exact rankAt_infty_sphereBottK
  · have h6 : K.rankAt (∞ : OnePoint V) (pull v (a - K.rankAt x a)) = 0 := by
      rw [K.rankAt_pull, map_sub, map_intCast, Int.cast_id, K.rankAt_eq_rankAt _ x, sub_self]
    obtain ⟨n, hn⟩ := exists_eq_smul_sphereBottK h6
    refine ⟨n, ?_⟩
    rw [← map_zsmul, ← hn, ← RingHom.comp_apply, ← pull_comp, huv, pull_id, RingHom.id_apply,
      add_sub_cancel]
  · rw [kPowerSum_pull, h3, map_zsmul, changeRing_cohomologyMap]

end Spheres

end TopComb.RealSphereBundles
