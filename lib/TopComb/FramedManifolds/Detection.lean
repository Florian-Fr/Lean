module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-!
# Detection of homology classes with coefficients in a field

Let `k` be a field, and regard the homology `H_q(X; k)` and the cohomology `H^q(X; k)` as groups
computed from integral chains. A class `β ∈ H^q(X; k)` has an evaluation `H_q(X; k) → k`, by the
multiplication of `k` (`TopComb.FramedManifolds.evalExtend`). These evaluations detect the homology
classes (`TopComb.FramedManifolds.exists_evalExtend_ne_zero`), they are natural, and they compute
the cup product: `⟨β, x ⌢ α⟩ = ⟨α ⌣ β, x⟩`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti HomologicalComplex

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.FramedManifolds

/-- The additive group of a ring as an abelian group of coefficients. -/
abbrev intCoeff (k : Type) [CommRing k] : ModuleCat.{0} ℤ := ModuleCat.of ℤ k

/-- The multiplication of `k` as a pairing of abelian groups. -/
def mulPairing (k : Type) [CommRing k] : intCoeff k ⊗ intCoeff k ⟶ intCoeff k :=
  ModuleCat.ofHom (LinearMap.mul' ℤ k)

theorem mulPairing_tmul (k : Type) [CommRing k] (a b : k) :
    mulPairing k (TensorProduct.tmul ℤ a b) = a * b := rfl

variable {k : Type} [Field k]

/-- **Detection**: for a complex `B` of abelian groups and a field `k`, every nonzero class of
`H_q(k ⊗ B)` is detected by a class of `H^q(Hom(B, k))`. -/
theorem exists_kronecker_ne_zero (B : ChainComplex (ModuleCat.{0} ℤ) ℕ) (q : ℕ)
    (y : (((tensorLeft (intCoeff k)).mapHomologicalComplex _).obj B).homology q) (hy : y ≠ 0) :
    ∃ β : (B.linearYonedaObj ℤ (intCoeff k)).homology q,
      TauCeti.ChainComplex.kronecker ℤ
        (((tensorLeft (intCoeff k)).mapHomologicalComplex _).obj B) (intCoeff k) q
        (homologyMap (B.linearYonedaObjWhiskerLeft ℤ (intCoeff k) (mulPairing k)) q β) y ≠ 0 := by
  let D := ((tensorLeft (intCoeff k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj B
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective D q y
  let c : TensorProduct ℤ k (B.X q) := D.iCycles q z
  let d : TensorProduct ℤ k (B.X (q + 1)) →ₗ[k] TensorProduct ℤ k (B.X q) :=
    LinearMap.baseChange k (B.d (q + 1) q).hom
  have hd (x : TensorProduct ℤ k (B.X (q + 1))) : D.d (q + 1) q x = d x := rfl
  have hc : c ∉ LinearMap.range d := by
    rintro ⟨x, hx⟩
    refine hy ((D.moduleCat_homologyπ_eq_zero_iff (m := q + 1) (by simp) z).2 ⟨x, ?_⟩)
    refine D.moduleCat_iCycles_injective q ?_
    exact (D.moduleCat_iCycles_toCycles_apply _ _ _).trans hx
  obtain ⟨f, hfc, hf⟩ := Submodule.exists_le_ker_of_notMem hc
  let b : B.X q ⟶ intCoeff k := ModuleCat.ofHom
    ((f.restrictScalars ℤ).comp (TensorProduct.mk ℤ k (B.X q) 1))
  have hb : (B.linearYonedaObj ℤ (intCoeff k)).d q (q + 1) b = 0 := by
    change B.d (q + 1) q ≫ b = 0
    ext x
    exact hf ⟨TensorProduct.tmul ℤ 1 x, LinearMap.baseChange_tmul _ _ _⟩
  let K := B.linearYonedaObj ℤ (intCoeff k)
  refine ⟨K.homologyπ q (K.moduleCatCyclesMk b (q + 1) (by simp) hb), ?_⟩
  rw [ChainComplex.homologyMap_linearYonedaObjWhiskerLeft_homologyπ_apply]
  have h₁ := ConcreteCategory.congr_hom (TauCeti.ChainComplex.kronecker_homologyπ (k := ℤ)
    (X := D) (Y := intCoeff k) q (cyclesMap (B.linearYonedaObjWhiskerLeft ℤ (intCoeff k)
      (mulPairing k)) q (K.moduleCatCyclesMk b (q + 1) (by simp) hb))) z
  refine fun h₀ => hfc ?_
  refine Eq.trans ?_ (h₁.symm.trans h₀)
  rw [ChainComplex.iCycles_cyclesMap_linearYonedaObjWhiskerLeft_apply]
  have h₂ := HomologicalComplex.iCycles_moduleCatCyclesMk K q b (q + 1) (by simp) hb
  refine Eq.trans ?_ (congrArg (fun b' : B.X q ⟶ intCoeff k =>
    (D.iCycles q ≫ intCoeff k ◁ b' ≫ mulPairing k) z) h₂.symm)
  change f c = (LinearMap.mul' ℤ k) (LinearMap.lTensor k b.hom c)
  induction c using TensorProduct.inductionOn with
  | tmul a x =>
    have h₂ : f (TensorProduct.tmul ℤ a x) = a * f (TensorProduct.tmul ℤ 1 x) := by
      rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact h₂
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The homology group `H_q(X; k)`, computed from integral chains. -/
abbrev IntHomology (k : Type) [CommRing k] (X : TopCat.{0}) (q : ℕ) : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (intCoeff k)).obj X

/-- **The evaluation of a class** `β ∈ H^q(X; k)` on `H_q(X; k)`, by the multiplication of `k`. -/
def evalExtend {X : TopCat.{0}} {q : ℕ}
    (β : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (intCoeff k) q) :
    IntHomology k X q ⟶ intCoeff k :=
  homologyMap (inv ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ (intCoeff k)).hom)) q ≫
    TauCeti.ChainComplex.kronecker ℤ (((tensorLeft (intCoeff k)).mapHomologicalComplex _).obj
      ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ)))) (intCoeff k) q
      (homologyMap (ChainComplex.linearYonedaObjWhiskerLeft ℤ (intCoeff k) _ (mulPairing k)) q β)

/-- **Homology classes are detected** by the classes of `H^q(X; k)`. -/
theorem exists_evalExtend_ne_zero {X : TopCat.{0}} {q : ℕ} (y : IntHomology k X q) (hy : y ≠ 0) :
    ∃ β : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (intCoeff k) q, evalExtend β y ≠ 0 := by
  obtain ⟨β, hβ⟩ := exists_kronecker_ne_zero ((TopCat.toSSet.obj X).chainComplex
    (𝟙_ (ModuleCat.{0} ℤ))) q (homologyMap (inv ((TopCat.toSSet.obj X).chainComplexPairing
      (ρ_ (intCoeff k)).hom)) q y) fun h => hy (by
    refine (ModuleCat.mono_iff_injective (homologyMap (inv ((TopCat.toSSet.obj
      X).chainComplexPairing (ρ_ (intCoeff k)).hom)) q)).1 inferInstance ?_
    exact h.trans (map_zero _).symm)
  exact ⟨β, hβ⟩

/-- **The evaluation of a cap product**: `⟨β, x ⌢ α⟩ = ⟨α ⌣ β, x⟩`. -/
theorem cap_evalExtend {X : TopCat.{0}} {R T : ModuleCat.{0} ℤ} (u : T ⟶ R ⊗ 𝟙_ _) {p q n : ℕ}
    (h : p + q = n) (α : X.singularCohomology R ℤ (intCoeff k) p)
    (β : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (intCoeff k) q) :
    X.singularCap ℤ u (ρ_ (intCoeff k)).hom p q n h α ≫ evalExtend β =
      X.singularKronecker ℤ n (X.singularCup ℤ u (mulPairing k) p q n h α β) := by
  rw [← TopCat.singularCap_comp_singularKronecker_of_isIso X ℤ u (ρ_ (intCoeff k)).hom
    (mulPairing k) p q n h α β, TopCat.singularKronecker_def]
  exact congrArg (_ ≫ ·) (TauCeti.ChainComplex.kronecker_naturality _ q _).symm

/-- **Naturality of the evaluation**: `⟨f^*β, x⟩ = ⟨β, f_*x⟩`. -/
theorem evalExtend_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) {q : ℕ}
    (β : Y.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (intCoeff k) q) :
    evalExtend (TopCat.singularCohomologyMap f q β) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (intCoeff k)).map f ≫
        evalExtend β := by
  let F := intCoeff k
  let CX := (TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))
  let CY := (TopCat.toSSet.obj Y).chainComplex (𝟙_ (ModuleCat.{0} ℤ))
  let g : CX ⟶ CY := SSet.chainComplexMap (TopCat.toSSet.map f) _
  let gF := SSet.chainComplexMap (TopCat.toSSet.map f) F
  let T := (tensorLeft F).mapHomologicalComplex (ComplexShape.down ℕ)
  let aX : T.obj CX ⟶ _ := (TopCat.toSSet.obj X).chainComplexPairing (ρ_ F).hom
  let aY : T.obj CY ⟶ _ := (TopCat.toSSet.obj Y).chainComplexPairing (ρ_ F).hom
  have ha : inv aX ≫ T.map g = gF ≫ inv aY := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact SSet.chainComplexPairing_naturality (TopCat.toSSet.map f) (ρ_ F).hom
  have hW : (TauCeti.ChainComplex.linearYonedaFunctor ℤ F).map g.op ≫
      CX.linearYonedaObjWhiskerLeft ℤ F (mulPairing k) =
      CY.linearYonedaObjWhiskerLeft ℤ F (mulPairing k) ≫
        (TauCeti.ChainComplex.linearYonedaFunctor ℤ F).map (T.map g).op := by
    ext i ψ
    have h₁ := CX.linearYonedaObjWhiskerLeft_f_hom_apply (k := ℤ) (mulPairing k) i (g.f i ≫ ψ)
    have h₂ := CY.linearYonedaObjWhiskerLeft_f_hom_apply (k := ℤ) (mulPairing k) i ψ
    exact h₁.trans ((MonoidalCategory.whiskerLeft_comp_assoc F (g.f i) ψ (mulPairing k)).trans
      (congrArg (F ◁ g.f i ≫ ·) h₂.symm))
  have hW' := ConcreteCategory.congr_hom ((homologyMap_comp
    ((TauCeti.ChainComplex.linearYonedaFunctor ℤ F).map g.op)
    (CX.linearYonedaObjWhiskerLeft ℤ F (mulPairing k)) q).symm.trans
      ((congrArg (fun φ => homologyMap φ q) hW).trans (homologyMap_comp _ _ q))) β
  have h₁ := TauCeti.ChainComplex.kronecker_naturality (k := ℤ) (T.map g) q
    (homologyMap (CY.linearYonedaObjWhiskerLeft ℤ F (mulPairing k)) q β)
  have h₂ := (homologyMap_comp (inv aX) (T.map g) q).symm.trans
    ((congrArg (fun φ => homologyMap φ q) ha).trans (homologyMap_comp gF (inv aY) q))
  refine (congrArg (fun y => homologyMap (inv aX) q ≫
    TauCeti.ChainComplex.kronecker ℤ (T.obj CX) F q y) hW').trans ?_
  refine (congrArg (homologyMap (inv aX) q ≫ ·) h₁).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact Category.assoc _ _ _

end TopComb.FramedManifolds
