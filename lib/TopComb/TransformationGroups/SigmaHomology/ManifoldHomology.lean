module

public import TopComb.TransformationGroups.SigmaHomology.Integral
public import TopComb.TransformationGroups.FixedStratumCohomology
public import TopComb.TransformationGroups.InvolutionCylinderManifold
public import TopComb.TransformationGroups.ComplementaryDimensionSectionOrientation
public import TopComb.TransformationGroups.KnotSpaceBoundary
public import TopComb.TransformationGroups.KnotManifoldThree
public import TopComb.Cohomology.AlexanderDuality.Duality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact

/-!
# Mod 2 cohomology spheres and Poincaré duality for closed manifolds

* `TopComb.finite_and_odd_of_two`: a finitely generated abelian group on which multiplication by 2
  is bijective is finite of odd order.
* `TopComb.Cech.finite_and_odd_cohomology`: the integral cohomology of a closed manifold in a degree
  `i + 1` for which the cohomology mod 2 vanishes in the degrees `i` and `i + 1` is finite of odd
  order.
* `TopComb.IsLinearSlice.exists_isLocallyEuclideanAt`: spaces with a locally smooth action of a
  compact Lie group are locally Euclidean.
* `TopComb.nonempty_cohomology_equiv_integralHomology`: Poincaré duality
  `Ȟᵖ(X; ℤ) ≅ H_q(X; ℤ)`, `p + q = d`, for a closed `d`-manifold `X` with `Ȟ¹(X; ℤ₂) = 0`.

References: G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
p. 170 and pp. 291–292.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Module TauCeti CategoryTheory
open scoped ContDiff Manifold

namespace TopComb

/-! ### Finitely generated groups divisible by 2 -/

/-- **A finitely generated abelian group on which multiplication by 2 is bijective is finite of odd
order.** -/
theorem finite_and_odd_of_two {A : Type*} [AddCommGroup A] (hA : AddGroup.FG A)
    (h₂ : ∀ x : A, ∃ y : A, 2 • y = x) (h₀ : ∀ x : A, 2 • x = 0 → x = 0) :
    Finite A ∧ Odd (Nat.card A) := by
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 hA
  have : Subsingleton (A ⧸ Submodule.torsion ℤ A) := by
    refine Cech.subsingleton_of_two_divisible (Cech.addGroupFG_of_moduleFinite inferInstance)
      (fun x => ?_) fun p hp x hx => ?_
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := h₂ x
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · have hx' : (p : ℤ) • x = 0 := by rw [natCast_zsmul, hx]
      exact (smul_eq_zero.1 hx').resolve_left (Int.natCast_ne_zero.2 hp.ne_zero)
  have htor : Module.IsTorsion ℤ A := by
    have h := Submodule.Quotient.subsingleton_iff.1 this
    intro x
    exact (Submodule.mem_torsion_iff x).1 (h ▸ Submodule.mem_top)
  have hfin : Finite A := Module.finite_of_fg_torsion A htor
  refine ⟨hfin, ?_⟩
  by_contra hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 2
    (Nat.not_odd_iff_even.1 hodd).two_dvd
  have h := h₀ x (hx ▸ addOrderOf_nsmul_eq_zero x)
  rw [h, addOrderOf_zero] at hx
  exact absurd hx (by decide)

namespace Cech

universe u

/-- **The integral cohomology of a closed manifold between vanishing groups mod 2**: let `X` be a
compact Hausdorff space, locally Euclidean of dimension `d`. If `Ȟⁱ(X; ℤ₂) = 0 = Ȟⁱ⁺¹(X; ℤ₂)`, then
`Ȟⁱ⁺¹(X; ℤ)` is finite of odd order. -/
theorem finite_and_odd_cohomology {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℕ} (hX : IsLocallyEuclidean d X) {i : ℕ}
    (h₀ : Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) i))
    (h₁ : Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) (i + 1))) :
    Finite (cohomology PUnit.{1} X ∅ intCoeff.{u} (i + 1)) ∧
      Odd (Nat.card (cohomology PUnit.{1} X ∅ intCoeff.{u} (i + 1))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Module.Finite ℤ (ULift.{u} ℤ) := Module.Finite.equiv ULift.moduleEquiv.symm
  have : Module.Finite ℤ intCoeff.{u} := this
  have h := module_finite_cohomology_of_isLocallyEuclidean hX intCoeff.{u} (i + 1)
  exact finite_and_odd_of_two (addGroupFG_of_moduleFinite h)
    (exists_nsmul_eq_of_subsingleton_mod 2 h₁) (eq_zero_of_subsingleton_mod 2 h₀)

/-- The cohomology mod `p` of a mod `p` cohomology `n`-sphere vanishes in the degrees `≠ 0, n`. -/
theorem IsModCohomologySphere.subsingleton_of_ne {p : ℕ} [Fact p.Prime] {X : Type u}
    [TopologicalSpace X] {n i : ℕ} (h : IsModCohomologySphere p X n) (h₀ : i ≠ 0) (hn : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) :=
  rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 ((h i).trans (by simp [h₀, hn])))

/-- **`Ȟ⁰(X; ℤ) ≅ ℤ`** for a connected space `X`. -/
theorem nonempty_intCohomology_zero_equiv {X : Type u} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] : Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{u} 0 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have : Unique ↥({x₀} : Set X) := Set.uniqueSingleton x₀
  have hr := bijective_cohomologyRestriction_singleton_zero intCoeff.{u} x₀
    (subsingleton_cohomology_zero_of_preconnected (singleton_nonempty x₀) _)
  exact ⟨((LinearEquiv.ofBijective _ hr).trans ((LinearEquiv.ofBijective _
    (bijective_pointCohomologyMap (Y := ↥({x₀} : Set X)) intCoeff.{u} 0)).symm.trans
      (pointEquiv intCoeff.{u}))).trans ULift.moduleEquiv⟩

end Cech

/-! ### Locally smooth actions -/

/-- **A space with a linear slice at `x` is locally Euclidean at `x`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 170): the tube `G ×_{G_x} ℝᵐ` is a bundle over `G/G_x` with
fibre `ℝᵐ`. -/
theorem IsLinearSlice.exists_isLocallyEuclideanAt {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {x : X} {S : Set X}
    (hS : IsLinearSlice G x S) : ∃ d, IsLocallyEuclideanAt x d := by
  obtain ⟨m, ρ, hρ, φ, hφ, hx⟩ := hS.exists_linearTube
  let _ := orthogonalMulAction ρ
  have hK : IsClosed (stabilizer G x : Set G) :=
    TauCeti.isClosed_stabilizer (continuous_id.smul continuous_const)
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG hK
  have := continuousSMul_orthogonalMulAction ρ hρ
  obtain ⟨_, d, _, hL⟩ := hG
  have : LieGroup (𝓡 d) ∞ G := hL
  have hE (v : EuclideanSpace ℝ (Fin m)) : IsLocallyEuclideanAt v m :=
    ⟨id, .id, by simp⟩
  have h := isLocallyEuclideanAt_twistedProduct (𝓡 d) hK hE hc (TwistedProduct.mk 1 0)
  exact ⟨_, hx ▸ h.map hφ.isOpenEmbedding⟩

/-! ### Duality -/

open AlexanderDuality

section Duality

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℕ}
  (hX : Cech.IsLocallyEuclidean d X)

include hX

/-- **Poincaré duality for closed manifolds** `X` of dimension `d` with `Ȟ¹(X; ℤ₂) = 0`:
`Ȟᵖ(X; ℤ) ≅ H_q(X; ℤ)` for `p + q = d`, from Čech cohomology to singular homology. -/
theorem nonempty_cohomology_equiv_integralHomology
    (h₁ : Subsingleton (Cech.cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) 1))
    {p q : ℕ} (hpq : p + q = d) :
    Nonempty (Cech.cohomology PUnit.{1} X ∅ Cech.intCoeff.{0} p ≃+ IntegralHomology q X) := by
  have := hX.secondCountableTopology_of_compactSpace
  let _ := (nonempty_chartedSpace_of_isLocallyEuclidean hX).some
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨o⟩ := nonempty_homologicalOrientation_of_cohomology_one (M := X) hd h₁
  have hb := bijective_duality o hd Cech.intCoeff.{0} (Z := TopCat.of X) (j := 𝟙 _) (C := ∅)
    IsOpenEmbedding.id (by simp) p q hpq
  let e : singularHomology Cech.intCoeff.{0} q (TopCat.of X) ≅
      singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of X) :=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app _
  exact ⟨(AddEquiv.ofBijective _ hb).trans e.toLinearEquiv.toAddEquiv⟩

omit [CompactSpace X] in
/-- The homology of a `d`-manifold vanishes above the degree `d`. -/
theorem subsingleton_integralHomology_of_lt {q : ℕ} (hq : d < q) :
    Subsingleton (IntegralHomology q X) := by
  let _ := (nonempty_chartedSpace_of_isLocallyEuclidean hX).some
  exact ModuleCat.subsingleton_of_isZero (isZero_singularHomology_of_lt
    (E := EuclideanSpace ℝ (Fin d)) (ModuleCat.of ℤ ℤ) finrank_euclideanSpace_fin hq)

end Duality

end TopComb
