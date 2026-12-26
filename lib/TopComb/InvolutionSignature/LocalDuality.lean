module

public import TopComb.InvolutionSignature.RelativeKronecker
public import TopComb.Cohomology.PoincareDuality

@[expose] public section

/-!
# Classes orthogonal to the classes with compact support

Let `X` be an oriented manifold of dimension `n` and `κ ∈ H^q(X; k)`, `k` a field. If all products
of `κ` with classes of `Hᵖ(X, X ∖ K; k)`, `K` compact and `p + q = n`, have the value zero on the
fundamental class along `K`, then `κ = 0` (`TopComb.InvolutionSignature.eq_zero_of_forall_compact`).
This follows from Poincaré duality for integral classes with compact support, applied to the
integral cochains that extend a functional on the cycles of `X`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology HomologicalComplex Module
open TopologicalSpace
open TopComb.SimplexCochains TopComb.FramedManifolds

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.InvolutionSignature

variable {k : Type} [Field k] {n p q : ℕ}

/-- **Detection of cohomology classes**: for a complex `B` of abelian groups and a field `k`, a
class of `H^q(Hom(B, k))` that vanishes on `H_q(k ⊗ B)` is zero. -/
theorem eq_zero_of_kronecker_eq_zero (B : ChainComplex (ModuleCat.{0} ℤ) ℕ) (q : ℕ)
    (β : (B.linearYonedaObj ℤ (intCoeff k)).homology q)
    (hβ : ∀ y : (((tensorLeft (intCoeff k)).mapHomologicalComplex _).obj B).homology q,
      TauCeti.ChainComplex.kronecker ℤ
        (((tensorLeft (intCoeff k)).mapHomologicalComplex _).obj B) (intCoeff k) q
        (homologyMap (B.linearYonedaObjWhiskerLeft ℤ (intCoeff k) (mulPairing k)) q β) y =
          0) : β = 0 := by
  have hnext : (ComplexShape.down ℕ).next q = q - 1 := by cases q <;> simp
  have hprev : (ComplexShape.up ℕ).prev q = q - 1 := by cases q <;> simp
  let D := ((tensorLeft (intCoeff k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj B
  let K := B.linearYonedaObj ℤ (intCoeff k)
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective K q β
  let b : B.X q ⟶ intCoeff k := K.iCycles q z
  let d : TensorProduct ℤ k (B.X q) →ₗ[k] TensorProduct ℤ k (B.X (q - 1)) :=
    LinearMap.baseChange k (B.d q (q - 1)).hom
  let b' : TensorProduct ℤ k (B.X q) →ₗ[k] k :=
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.toSpanSingleton k (B.X q →ₗ[ℤ] k) b.hom))
  have hb' (a : k) (x : B.X q) : b' (TensorProduct.tmul ℤ a x) = a * b x := rfl
  have key (c : TensorProduct ℤ k (B.X q)) :
      b' c = (LinearMap.mul' ℤ k) (LinearMap.lTensor k b.hom c) := by
    have h : (b'.restrictScalars ℤ) = (LinearMap.mul' ℤ k) ∘ₗ (LinearMap.lTensor k b.hom) :=
      TensorProduct.ext' fun a x ↦ rfl
    exact LinearMap.congr_fun h c
  have hker : LinearMap.ker d ≤ LinearMap.ker b' := by
    intro c hc
    have hc' : D.d q (q - 1) c = 0 := hc
    have h₀ := hβ (D.homologyπ q (D.moduleCatCyclesMk c (q - 1) hnext hc'))
    rw [ChainComplex.homologyMap_linearYonedaObjWhiskerLeft_homologyπ_apply] at h₀
    have h₁ := ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_homologyπ (k := ℤ)
      (X := D) (Y := intCoeff k) q (cyclesMap (B.linearYonedaObjWhiskerLeft ℤ (intCoeff k)
        (mulPairing k)) q z)) (D.moduleCatCyclesMk c (q - 1) hnext hc')
    have h₂ := h₁.symm.trans h₀
    rw [ChainComplex.iCycles_cyclesMap_linearYonedaObjWhiskerLeft_apply] at h₂
    have h₃ := D.iCycles_moduleCatCyclesMk q c (q - 1) hnext hc'
    have h₄ : (intCoeff k ◁ b ≫ mulPairing k) c = 0 :=
      (congrArg (intCoeff k ◁ b ≫ mulPairing k) h₃.symm).trans h₂
    exact (key c).trans h₄
  obtain ⟨g, hg⟩ : b' ∈ LinearMap.range d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun c hc ↦ hker hc
  let a : B.X (q - 1) ⟶ intCoeff k := ModuleCat.ofHom
    ((g.restrictScalars ℤ).comp (TensorProduct.mk ℤ k (B.X (q - 1)) 1))
  refine (K.moduleCat_homologyπ_eq_zero_iff (m := q - 1) hprev z).2 ⟨a, ?_⟩
  refine K.moduleCat_iCycles_injective q ?_
  refine (K.moduleCat_iCycles_toCycles_apply _ _ _).trans ?_
  change B.d q (q - 1) ≫ a = b
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact (LinearMap.congr_fun hg (TensorProduct.tmul ℤ 1 x)).trans (one_mul (b x : k))

/-- A class whose evaluation on the homology with coefficients in `k` is zero is
zero. -/
theorem eq_zero_of_evalExtend_eq_zero {X : TopCat.{0}} {q : ℕ}
    (β : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (intCoeff k) q)
    (hβ : ∀ y : IntHomology k X q, evalExtend β y = 0) : β = 0 := by
  refine eq_zero_of_kronecker_eq_zero _ q β fun y ↦ ?_
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap (inv ((TopCat.toSSet.obj
      X).chainComplexPairing (ρ_ (intCoeff k)).hom)) q)).1 inferInstance y
  exact hβ y

/-- **The evaluation of a cap product with a relative class**: `⟨β, x ⌢ α⟩ = ⟨α ⌣ β, x⟩`. -/
theorem relative_cap_evalExtend (P : TopPair.{0}) {R T : ModuleCat.{0} ℤ} (u : T ⟶ R ⊗ 𝟙_ _)
    (h : p + q = n) (α : P.singularCohomology R ℤ (intCoeff k) p)
    (β : P.fst.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (intCoeff k) q) :
    P.singularCap ℤ u (ρ_ (intCoeff k)).hom p q n h α ≫ evalExtend β =
      P.singularKronecker ℤ n (TauCeti.ChainComplex.cup ℤ (P.alexanderWhitneyDiagonal u)
        (mulPairing k) p q n h α β) := by
  rw [← TopPair.singularCap_comp_singularKronecker_of_isIso P ℤ u (ρ_ (intCoeff k)).hom
    (mulPairing k) p q n h α β, TopCat.singularKronecker_def]
  exact congrArg (_ ≫ ·) (TauCeti.ChainComplex.kronecker_naturality _ q _).symm

section Manifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

/-- **Classes orthogonal to the classes with compact support**: on an oriented manifold without
boundary, a class `κ ∈ H^q(M; k)` is zero if `⟨a ⌣ κ, [M]⟩ = 0` for all classes `a` of
complementary degree with compact support. -/
theorem eq_zero_of_forall_compact (o : HomologicalOrientation M E (n + 1))
    (hn : finrank ℝ E = n + 1) (h : p + q = n + 1) (κ : AbsH k M q)
    (hκ : ∀ (K : Compacts M) (a : PairH k M (K : Set M)ᶜ p),
      pairEval (o.fundamentalClassOn hn K.isCompact) (leftCup (K : Set M)ᶜ h a κ) = 0) :
    κ = 0 := by
  refine (injective_iff_map_eq_zero (toInt (k := k) (X := M) q)).1 bijective_toInt.1 κ ?_
  refine eq_zero_of_evalExtend_eq_zero _ fun y ↦ ?_
  obtain ⟨α', rfl⟩ := (bijective_dualityMap o hn (intCoeff k) p q h).2 y
  obtain ⟨K, -, α, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq α' ⊥
  obtain ⟨φ, hφ⟩ := exists_relRepresentsInt α
  obtain ⟨a, ha⟩ := IsCocycle.exists_relRepresents (k := k) (M := ModuleCat.of k k)
    hφ.isCocycle hφ.vanishesOn
  obtain ⟨ψ, hψ, hψ'⟩ := sameCochain_toInt κ
  have h₁ := pairEval_eq_kronecker (relRepresents_leftCup ha hψ h)
    (relRepresentsInt_leftCupInt hφ hψ' h) (o.fundamentalClassOn hn K.isCompact)
  rw [hκ K a] at h₁
  refine Eq.trans ?_ h₁.symm
  refine (congrArg (evalExtend _)
    (o.dualityMap_compactSupportCohomologyι_apply hn (intCoeff k) p q h K α)).trans ?_
  exact ConcreteCategory.congr_hom (relative_cap_evalExtend (TopPair.ofSubset
    (X := TopCat.of M) (K : Set M)ᶜ) (ρ_ intObj).inv h α (toInt q κ)) _

end Manifold

end TopComb.InvolutionSignature
