module

public import TopComb.MiddleDimension.CapValues
public import TopComb.InvolutionSignature.FundamentalFunctional
public import TopComb.InvolutionSignature.Gluing
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

@[expose] public section

/-!
# Integral classes and their images over a ring

* `TopComb.MiddleDimension.castClass`: the homomorphism `Hᵖ(X, A; ℤ) → Hᵖ(X, A; k)`;
* `TopComb.MiddleDimension.absEval_cap`: `⟨a, w ⌢ γ⟩ = ⟨γ ⌣ a, w⟩`;
* `TopComb.MiddleDimension.exists_absEval_eq`, `eq_zero_of_absEval`: the universal coefficient
  theorem in terms of evaluations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.MiddleDimension

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}
  {A : Set X} {B : Set Y}

/-- The integral cohomology `Hᵖ(X, A; ℤ)`. -/
abbrev IntegralH (X : Type) [TopologicalSpace X] (A : Set X) (p : ℕ) : Type :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p

/-- The cap product `w ⌢ γ ∈ H_q(X; ℤ)` of `w ∈ Hₙ(X, A; ℤ)` and `γ ∈ Hᵖ(X, A; ℤ)`. -/
def capClass (h : p + q = n) (w : PairHomology X A n) : IntegralH X A p →+ AbsHomology X q :=
  AddMonoidHom.mk' (fun γ ↦ (TopPair.ofSubset (X := TopCat.of X) A).singularCap ℤ (ρ_ _).inv
    (ρ_ intObj).hom p q n h γ w) fun γ γ' ↦ by
      rw [map_add]
      rfl

theorem IsIntegralCocycle.add {c c' : Sing (TopCat.of X) p → ℤ} {γ γ' : IntegralH X A p}
    (h : IsIntegralCocycle c γ) (h' : IsIntegralCocycle c' γ') :
    IsIntegralCocycle (c + c') (γ + γ') := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨z', rfl, hz'⟩ := h'
  refine ⟨z + z', map_add _ _ _, fun σ ↦ ?_⟩
  rw [Pi.add_apply, hz, hz', map_add]
  rfl

theorem IsIntegralCocycle.sub {c c' : Sing (TopCat.of X) p → ℤ} {γ γ' : IntegralH X A p}
    (h : IsIntegralCocycle c γ) (h' : IsIntegralCocycle c' γ') :
    IsIntegralCocycle (c - c') (γ - γ') := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨z', rfl, hz'⟩ := h'
  refine ⟨z - z', map_sub _ _ _, fun σ ↦ ?_⟩
  rw [Pi.sub_apply, hz, hz', map_sub]
  rfl

/-- A cocycle of the class zero is the coboundary of a function that vanishes on `A`. -/
theorem IsIntegralCocycle.exists_coboundary {c : Sing (TopCat.of X) (p + 1) → ℤ}
    {γ : IntegralH X A (p + 1)} (h : IsIntegralCocycle c γ) (h₀ : γ = 0) :
    ∃ θ : Sing (TopCat.of X) p → ℤ, VanishesOn A θ ∧ coboundary θ = c := by
  obtain ⟨z, hz₀, hz⟩ := h
  let L := (TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ intObj
  obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff (m := p) (by simp) z).1 (hz₀.trans h₀)
  let φ : (pairChains X A).X₃.X p ⟶ intObj := y
  have h1 : L.iCycles (p + 1) z = L.d p (p + 1) y := by
    rw [← hy]
    exact L.moduleCat_iCycles_toCycles_apply _ _ _
  refine ⟨fun σ ↦ (φ ((pairChains X A).g.f p (simplexChain σ))).down,
    vanishesOn_of_comp (φ := φ) fun _ ↦ rfl, funext fun σ ↦ ?_⟩
  have h2 := chainValue_eq_comp (φ := φ) (c := fun σ ↦
    (φ ((pairChains X A).g.f p (simplexChain σ))).down) fun _ ↦ rfl
  have h3 := ConcreteCategory.congr_hom (chainValue_coboundary (k := ℤ) fun σ ↦
    (φ ((pairChains X A).g.f p (simplexChain σ))).down) (simplexChain σ)
  refine (chainValue_simplexChain _ σ).symm.trans (h3.trans ?_)
  rw [h2, hz]
  have h4 := ConcreteCategory.congr_hom ((pairChains X A).g.comm (p + 1) p) (simplexChain σ)
  have h5 := congrArg (fun F : (pairChains X A).X₃.X (p + 1) ⟶ intObj ↦
    (F ((pairChains X A).g.f (p + 1) (simplexChain σ))).down) h1
  exact (congrArg (fun t ↦ (φ t).down) h4).symm.trans h5.symm

theorem coboundary_cast (c : Sing (TopCat.of X) p → ℤ) (σ : Sing (TopCat.of X) (p + 1)) :
    coboundary (fun σ ↦ (c σ : k)) σ = ((coboundary c σ : ℤ) : k) :=
  coboundary_map (Int.castAddHom k) c σ

theorem isCocycle_cast {c : Sing (TopCat.of X) p → ℤ} (h : IsCocycle c) :
    IsCocycle fun σ ↦ (c σ : k) := fun σ ↦ by
  rw [coboundary_cast, h σ, Int.cast_zero]

theorem vanishesOn_cast {c : Sing (TopCat.of X) p → ℤ} (h : VanishesOn A c) :
    VanishesOn A fun σ ↦ (c σ : k) := fun σ ↦
  (congrArg (Int.cast : ℤ → k) (h σ)).trans Int.cast_zero

/-- The value of an integral function on a chain. -/
theorem chainValue_cast (c : Sing (TopCat.of X) p → ℤ)
    (s : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).X p) :
    chainValue (fun σ ↦ (c σ : k)) s = ((chainValue c s : ℤ) : k) := by
  have h : chainValue (fun σ ↦ (c σ : k)) = chainValue c ≫
      (ModuleCat.ofHom (Int.castAddHom k).toIntLinearMap : intCoeff ℤ ⟶ intCoeff k) := by
    refine chain_hom_ext fun σ ↦ (chainValue_simplexChain _ σ).trans ?_
    exact congrArg (Int.cast : ℤ → k) (chainValue_simplexChain c σ).symm
  exact ConcreteCategory.congr_hom h s

theorem exists_castClass (γ : IntegralH X A p) :
    ∃ (c : Sing (TopCat.of X) p → ℤ) (a : PairH k X A p), IsIntegralCocycle c γ ∧
      RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) (fun σ ↦ (c σ : k)) a := by
  obtain ⟨c, hc⟩ := exists_isIntegralCocycle γ
  obtain ⟨a, ha⟩ := (isCocycle_cast (k := k) hc.isCocycle).exists_relRepresents (k := k)
    (M := ModuleCat.of k k) (A := A) (vanishesOn_cast hc.vanishesOn)
  exact ⟨c, a, hc, ha⟩

theorem castClass_unique {γ : IntegralH X A (p + 1)} {c c' : Sing (TopCat.of X) (p + 1) → ℤ}
    {a a' : PairH k X A (p + 1)} (hc : IsIntegralCocycle c γ) (hc' : IsIntegralCocycle c' γ)
    (ha : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) (fun σ ↦ (c σ : k)) a)
    (ha' : RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X)
      (fun σ ↦ (c' σ : k)) a') : a = a' := by
  obtain ⟨θ, hθ, h⟩ := (hc.sub hc').exists_coboundary (sub_self γ)
  have h1 := ha.add (ha'.smul (-1 : k))
  rw [neg_one_smul, neg_one_smul] at h1
  refine add_neg_eq_zero.1 (h1.eq_zero_iff.2 ⟨_, vanishesOn_cast hθ, funext fun σ ↦ ?_⟩)
  rw [coboundary_cast, h, Pi.sub_apply, Int.cast_sub, sub_eq_add_neg]
  rfl

/-- **The class over `k` of an integral class**. -/
def castClass (k : Type) [CommRing k] : IntegralH X A (p + 1) →+ PairH k X A (p + 1) :=
  AddMonoidHom.mk' (fun γ ↦ (exists_castClass (k := k) γ).choose_spec.choose) fun γ γ' ↦ by
    have h1 := (exists_castClass (k := k) γ).choose_spec.choose_spec
    have h2 := (exists_castClass (k := k) γ').choose_spec.choose_spec
    have h3 := (exists_castClass (k := k) (γ + γ')).choose_spec.choose_spec
    refine castClass_unique h3.1 (h1.1.add h2.1) h3.2 ?_
    have h4 := h1.2.add h2.2
    refine Eq.subst (motive := fun φ ↦ RelRepresents (k := k) (M := ModuleCat.of k k)
      (X := TopCat.of X) φ _) (funext fun σ ↦ ?_) h4
    exact (Int.cast_add _ _).symm

theorem IsIntegralCocycle.relRepresents {γ : IntegralH X A (p + 1)}
    {c : Sing (TopCat.of X) (p + 1) → ℤ} (hc : IsIntegralCocycle c γ) :
    RelRepresents (k := k) (M := ModuleCat.of k k) (X := TopCat.of X) (fun σ ↦ (c σ : k))
      (castClass k γ) := by
  obtain ⟨a, ha⟩ := (isCocycle_cast (k := k) hc.isCocycle).exists_relRepresents (k := k)
    (M := ModuleCat.of k k) (A := A) (vanishesOn_cast hc.vanishesOn)
  have h1 := (exists_castClass (k := k) γ).choose_spec.choose_spec
  have h2 : castClass k γ = a := castClass_unique h1.1 hc h1.2 ha
  rwa [h2]

/-- **The value of a cap product**: `⟨a, w ⌢ γ⟩ = ⟨γ ⌣ a, w⟩`. -/
theorem absEval_cap (h : p + 1 + q = n + 1) (γ : IntegralH X A (p + 1))
    (w : PairHomology X A (n + 1)) (a : AbsH k X q) :
    absEval (capClass h w γ) a = pairEval w (leftCup A h (castClass k γ) a) := by
  obtain ⟨c, hc⟩ := exists_isIntegralCocycle γ
  obtain ⟨α, hα⟩ := exists_represents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨s, hs⟩ := exists_isChainOf w
  rw [absEval_eq hα, pairEval_eq (relRepresents_leftCup hc.relRepresents hα h) hs]
  exact hc.cycleValue_cap h hα.isCocycle hs

/-- The values of an integral class and of its image over `k`. -/
theorem absEval_castClass (γ : IntegralH X A (p + 1)) (x : AbsHomology X (p + 1)) :
    absEval x (toAbs A (p + 1) (castClass k γ)) =
      ((absEval x (toAbs A (p + 1) (castClass ℤ γ)) : ℤ) : k) := by
  obtain ⟨c, hc⟩ := exists_isIntegralCocycle γ
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (p + 1) x
  refine (absEval_eq (hc.relRepresents (k := k)).represents _).trans (Eq.trans ?_
    (congrArg (Int.cast : ℤ → k) (absEval_eq (hc.relRepresents (k := ℤ)).represents _).symm))
  rw [cycleValue_homologyπ (isCocycle_cast hc.isCocycle),
    cycleValue_homologyπ (isCocycle_cast hc.isCocycle), chainValue_cast, chainValue_cast]
  rfl

/-- The product of the classes of a pair of even degree is symmetric. -/
theorem leftCup_toAbs_of_even (hp : Even p) (h : p + p = n) (a b : PairH k X A p) :
    leftCup A h a (toAbs A p b) = pairCup A h b a := by
  rw [leftCup_eq_cupPull h h, (hp.mul_right p).neg_one_pow, one_smul]
  rfl

/-! ### The universal coefficient theorem -/

/-- The bijection between functions on the simplices and homomorphisms of the integral chains. -/
theorem exists_chainValue_eq
    (g : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).X n ⟶ intCoeff k) :
    ∃ φ : Sing (TopCat.of X) n → k, chainValue φ = g :=
  ⟨fun σ ↦ g (simplexChain σ), chain_hom_ext fun σ ↦ chainValue_simplexChain _ σ⟩

theorem surjective_kronecker (I : Linear ℤ (ModuleCat.{0} ℤ)) (n : ℕ) :
    Function.Surjective ((TopCat.of X).singularKronecker (R := intObj) (M := intCoeff k) ℤ n) := by
  obtain rfl := linear_int_eq I
  exact (TopCat.of X).singularKronecker_surjective intObj (intCoeff k) n

theorem injective_kronecker (I : Linear ℤ (ModuleCat.{0} ℤ)) (n : ℕ)
    (h : Projective (AbsHomology X n)) : Function.Injective
      ((TopCat.of X).singularKronecker (R := intObj) (M := intCoeff k) ℤ (n + 1)) := by
  obtain rfl := linear_int_eq I
  have : Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    intObj).obj (TopCat.of X)) := h
  exact ((TopCat.of X).singularKronecker_bijective_succ_of_projective_homology intObj
    (intCoeff k) n).1

/-- **Every homomorphism `Hₙ(X; ℤ) → k` is the evaluation of a class of `Hⁿ(X; k)`.** -/
theorem exists_absEval_eq (l : AbsHomology X n →+ k) :
    ∃ a : AbsH k X n, ∀ x, absEval x a = l x := by
  let g : AbsHomology X n ⟶ intCoeff k :=
    ModuleCat.ofHom { l with map_smul' := map_intCast_smul l ℤ ℤ }
  obtain ⟨α, hα⟩ := surjective_kronecker inferInstance (X := X) (k := k) n g
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n α
  let L := (TopCat.of X).singularCochainComplex intObj ℤ (intCoeff k)
  obtain ⟨φ, hφ⟩ := exists_chainValue_eq (X := X) (k := k) (n := n) (L.iCycles n z)
  have hc : IsCocycle φ := by
    intro σ
    rw [← chainValue_simplexChain (coboundary φ) σ, chainValue_coboundary, hφ]
    exact ConcreteCategory.congr_hom (ConcreteCategory.congr_hom (L.iCycles_d n (n + 1)) z)
      (simplexChain σ)
  obtain ⟨a, ha⟩ := hc.exists_represents (k := k) (M := ModuleCat.of k k)
  refine ⟨a, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  have h1 := ConcreteCategory.congr_hom
    ((TopCat.of X).singularKronecker_homologyπ (R := intObj) (M := intCoeff k) ℤ n z) y
  rw [absEval_eq ha, cycleValue_homologyπ hc, hφ]
  exact h1.symm.trans (congrArg (fun F : AbsHomology X n ⟶ intCoeff k ↦
    F (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).homologyπ n y)) hα)

/-- **A class is zero if its evaluations are zero**, when `Hₙ₋₁(X; ℤ)` is projective. -/
theorem eq_zero_of_absEval [Projective (AbsHomology X n)] {a : AbsH k X (n + 1)}
    (h : ∀ x, absEval x a = 0) : a = 0 := by
  obtain ⟨φ, hφ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) a
  let L := (TopCat.of X).singularCochainComplex intObj ℤ (intCoeff k)
  have hd : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).d (n + 1 + 1) (n + 1) ≫
      chainValue φ = 0 := by
    rw [← chainValue_coboundary, show coboundary φ = 0 from funext hφ.isCocycle]
    unfold chainValue
    rw [map_zero, comp_zero]
  let z := L.moduleCatCyclesMk (n := n + 1) (chainValue φ) (n + 1 + 1) (by simp) hd
  have hz : L.iCycles (n + 1) z = chainValue φ :=
    HomologicalComplex.iCycles_moduleCatCyclesMk L (n + 1) _ (n + 1 + 1) (by simp) hd
  have h1 : L.homologyπ (n + 1) z = 0 := by
    refine (injective_kronecker inferInstance (X := X) (k := k) n inferInstance)
      (Eq.trans ?_ (map_zero _).symm)
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj) (n + 1) x
    have h2 := ConcreteCategory.congr_hom
      ((TopCat.of X).singularKronecker_homologyπ (R := intObj) (M := intCoeff k) ℤ (n + 1) z) y
    have h3 := h (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).homologyπ (n + 1) y)
    rw [absEval_eq hφ, cycleValue_homologyπ hφ.isCocycle, ← hz] at h3
    exact h2.trans h3
  obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) z).1 h1
  obtain ⟨θ, hθ⟩ := exists_chainValue_eq (X := X) (k := k) (n := n) y
  refine hφ.eq_zero_iff.2 ⟨θ, funext fun σ ↦ ?_⟩
  have h4 : L.iCycles (n + 1) z = L.d n (n + 1) y := by
    rw [← hy]
    exact L.moduleCat_iCycles_toCycles_apply _ _ _
  rw [← chainValue_simplexChain (coboundary θ) σ, chainValue_coboundary, hθ,
    ← chainValue_simplexChain φ σ, ← hz]
  exact ConcreteCategory.congr_hom h4.symm (simplexChain σ)

end TopComb.MiddleDimension
