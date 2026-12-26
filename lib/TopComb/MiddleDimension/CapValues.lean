module

public import TopComb.CircleBoundaryIndex.PairEvaluation
public import TopComb.FramedManifolds.CapInjective

@[expose] public section

/-!
# The values of cap products

Let `γ ∈ Hᵖ(X, A; ℤ)` be the class of an integral function `c` on the singular simplices and let
`w ∈ Hₙ(X, A; ℤ)`, `p + q = n`. The value of a cocycle `α` of degree `q` with coefficients in a ring
on `w ⌢ γ` is the value of the function `c ⌣ α` on a relative cycle of `w`.

* `TopComb.MiddleDimension.absEval`: evaluation of classes of `Hⁿ(X; k)` on an integral class;
* `TopComb.MiddleDimension.IsIntegralCocycle.cycleValue_cap`: the formula for the cap product.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti Set Topology
open TopComb.SimplexCochains TopComb.FramedManifolds

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.MiddleDimension

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}
  {A : Set X}

/-! ### Evaluation on absolute classes -/

/-- The value of a coboundary on a homology class is zero. -/
theorem cycleValue_of_isCoboundary {φ : Sing (TopCat.of X) n → k} (h : IsCoboundary φ)
    (x : AbsHomology X n) : cycleValue φ x = 0 := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  rw [cycleValue_homologyπ h.isCocycle]
  cases n with
  | zero =>
    rw [show φ = 0 from h]
    unfold chainValue
    rw [map_zero, comp_zero]
    rfl
  | succ n =>
    obtain ⟨θ, rfl⟩ := h
    refine (ConcreteCategory.congr_hom (chainValue_coboundary θ) _).trans ?_
    refine (congrArg (chainValue θ) (ConcreteCategory.congr_hom
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).iCycles_d (n + 1) n) z)).trans ?_
    exact map_zero _

theorem cycleValue_add {φ ψ : Sing (TopCat.of X) n → k} (x : AbsHomology X n) :
    cycleValue (φ + ψ) x = cycleValue φ x + cycleValue ψ x :=
  ConcreteCategory.congr_hom (chainValue_add φ ψ) _

theorem cycleValue_smul (c : k) {φ : Sing (TopCat.of X) n → k} (x : AbsHomology X n) :
    cycleValue (c • φ) x = c * cycleValue φ x :=
  ConcreteCategory.congr_hom (chainValue_smul c φ) _

/-- Two cocycles of the same class have the same values. -/
theorem cycleValue_congr {φ ψ : Sing (TopCat.of X) n → k} {a : AbsH k X n}
    (h : Represents (k := k) (M := ModuleCat.of k k) φ a)
    (h' : Represents (k := k) (M := ModuleCat.of k k) ψ a) (x : AbsHomology X n) :
    cycleValue φ x = cycleValue ψ x := by
  have h1 := h.add (h'.smul (-1 : k))
  have h0 : a + (-1 : k) • a = 0 := by
    rw [show (-1 : k) • a = -a from neg_one_smul k a, add_neg_cancel]
  have h2 := cycleValue_of_isCoboundary (h1.eq_zero_iff.1 h0) x
  have h3 : cycleValue (φ + fun σ ↦ -1 * ψ σ) x = _ := cycleValue_add x
  have h4 : cycleValue (fun σ ↦ -1 * ψ σ) x = -1 * cycleValue ψ x := cycleValue_smul (-1) x
  rw [h4] at h3
  linear_combination h3.symm.trans h2

/-- **Evaluation on an integral class** `x ∈ Hₙ(X; ℤ)`: the functional `a ↦ ⟨a, x⟩` on
`Hⁿ(X; k)`. -/
def absEval (x : AbsHomology X n) : AbsH k X n →ₗ[k] k where
  toFun a := cycleValue (exists_represents (k := k) (M := ModuleCat.of k k) a).choose x
  map_add' a b := (cycleValue_congr
    (exists_represents (k := k) (M := ModuleCat.of k k) (a + b)).choose_spec
    ((exists_represents (k := k) (M := ModuleCat.of k k) a).choose_spec.add
      (exists_represents (k := k) (M := ModuleCat.of k k) b).choose_spec) x).trans
        (cycleValue_add x)
  map_smul' c a := (cycleValue_congr
    (exists_represents (k := k) (M := ModuleCat.of k k) (c • a)).choose_spec
    ((exists_represents (k := k) (M := ModuleCat.of k k) a).choose_spec.smul c) x).trans
      (cycleValue_smul c x)

theorem absEval_eq {φ : Sing (TopCat.of X) n → k} {a : AbsH k X n}
    (h : Represents (k := k) (M := ModuleCat.of k k) φ a) (x : AbsHomology X n) :
    absEval x a = cycleValue φ x :=
  cycleValue_congr (exists_represents (k := k) (M := ModuleCat.of k k) a).choose_spec h x

theorem absEval_add (x y : AbsHomology X n) (a : AbsH k X n) :
    absEval (x + y) a = absEval x a + absEval y a := by
  obtain ⟨φ, h⟩ := exists_represents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  obtain ⟨z', rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n y
  rw [absEval_eq h, absEval_eq h, absEval_eq h, ← map_add, cycleValue_homologyπ h.isCocycle,
    cycleValue_homologyπ h.isCocycle, cycleValue_homologyπ h.isCocycle, map_add, map_add]

/-- The evaluation as a homomorphism in the homology class. -/
def absEvalHom (a : AbsH k X n) : AbsHomology X n →+ k :=
  AddMonoidHom.mk' (fun x ↦ absEval x a) fun x y ↦ absEval_add x y a

@[simp]
theorem absEvalHom_apply (a : AbsH k X n) (x : AbsHomology X n) : absEvalHom a x = absEval x a :=
  rfl

theorem absEval_absPull (f : C(X, Y)) (a : AbsH k Y n) (x : AbsHomology X n) :
    absEval x (absPull f n a) =
      absEval (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) intObj n x) a := by
  obtain ⟨φ, h⟩ := exists_represents (k := k) (M := ModuleCat.of k k) a
  rw [absEval_eq h, absEval_eq (h.push (TopCat.ofHom f)), cycleValue_push f h.isCocycle]

/-! ### Values on generators -/

/-- The generator of the integral chains given by a simplex. -/
def simplexChain (σ : Sing (TopCat.of X) n) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := intObj) σ (ULift.up 1)

theorem ιChainComplex_apply (σ : Sing (TopCat.of X) n) (m : intObj) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := intObj) σ m =
      m.down • simplexChain σ := by
  rw [simplexChain, ← map_zsmul]
  congr 1
  ext
  simp

theorem chainValue_simplexChain (φ : Sing (TopCat.of X) n → k) (σ : Sing (TopCat.of X) n) :
    chainValue φ (simplexChain σ) = φ σ := by
  have h1 := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_chainComplexFunctor_map_app_f (X := TopCat.toSSet.obj (TopCat.of X))
      (ModuleCat.ofHom (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap :
        intObj ⟶ ModuleCat.of ℤ ℤ) σ) (ULift.up (1 : ℤ))
  have h2 := cochainValuesEquiv_symm_apply ℤ (intCoeff k) (TopCat.toSSet.obj (TopCat.of X)) n φ σ 1
  exact (congrArg _ h1).trans (h2.trans (one_smul ℤ _))

/-- Homomorphisms on the integral chains are determined by the values on the simplices. -/
theorem chain_hom_ext {M : ModuleCat.{0} ℤ}
    {f g : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).X n ⟶ M}
    (h : ∀ σ, f (simplexChain σ) = g (simplexChain σ)) : f = g := by
  refine Cofan.IsColimit.hom_ext ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan
    intObj n) _ _ fun σ ↦ ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  have h1 := ιChainComplex_apply σ m
  refine (congrArg f h1).trans (Eq.trans ?_ (congrArg g h1).symm)
  rw [map_zsmul, map_zsmul, h]

/-! ### Integral cocycles of a pair -/

/-- The integral function `c` on the singular simplices of `X` is a cocycle of the class
`γ ∈ Hᵖ(X, A; ℤ)`. -/
def IsIntegralCocycle (c : Sing (TopCat.of X) p → ℤ)
    (γ : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p) : Prop :=
  ∃ z, ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ intObj).homologyπ
      p z = γ ∧ ∀ σ, c σ = ((show (pairChains X A).X₃.X p ⟶ intObj from
        ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ intObj).iCycles p
          z) ((pairChains X A).g.f p (simplexChain σ))).down

theorem exists_isIntegralCocycle
    (γ : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p) :
    ∃ c, IsIntegralCocycle c γ := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p γ
  exact ⟨_, z, rfl, fun _ ↦ rfl⟩

/-- The isomorphism of the coefficients of the chains with `ℤ`. -/
def downIso : intObj ≅ intCoeff ℤ := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso

theorem chainValue_eq_comp {c : Sing (TopCat.of X) p → ℤ} {φ : (pairChains X A).X₃.X p ⟶ intObj}
    (h : ∀ σ, c σ = (φ ((pairChains X A).g.f p (simplexChain σ))).down) :
    chainValue c = (pairChains X A).g.f p ≫ φ ≫ downIso.hom :=
  chain_hom_ext fun σ ↦ (chainValue_simplexChain c σ).trans (h σ)

theorem vanishesOn_of_comp {c : Sing (TopCat.of X) p → ℤ}
    {φ : (pairChains X A).X₃.X p ⟶ intObj}
    (h : ∀ σ, c σ = (φ ((pairChains X A).g.f p (simplexChain σ))).down) : VanishesOn A c := by
  intro σ
  refine (chainValue_simplexChain (X := A)
    (fun σ ↦ c (push (inclusionOf (X := TopCat.of X) A) σ)) σ).symm.trans
      ((chainValue_subspace c _).symm.trans ?_)
  rw [chainValue_eq_comp h]
  have h2 := ConcreteCategory.congr_hom (congrArg (fun F ↦ HomologicalComplex.Hom.f F p)
    (pairChains X A).zero) (simplexChain (X := A) σ)
  exact (congrArg (φ ≫ downIso.hom) h2).trans (map_zero _)

theorem isCocycle_of_comp {c : Sing (TopCat.of X) p → ℤ} {φ : (pairChains X A).X₃.X p ⟶ intObj}
    (h : ∀ σ, c σ = (φ ((pairChains X A).g.f p (simplexChain σ))).down)
    (hφ : (pairChains X A).X₃.d (p + 1) p ≫ φ = 0) : IsCocycle c := by
  intro σ
  rw [← chainValue_simplexChain (coboundary c) σ, chainValue_coboundary, chainValue_eq_comp h]
  have h2 : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).d (p + 1) p ≫
      (pairChains X A).g.f p ≫ φ ≫ downIso.hom = 0 := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ ≫ downIso.hom)
      ((pairChains X A).g.comm (p + 1) p).symm).trans ?_)
    rw [Category.assoc, reassoc_of% hφ, zero_comp, comp_zero]
    rfl
  exact ConcreteCategory.congr_hom h2 (simplexChain σ)

theorem IsIntegralCocycle.vanishesOn {c : Sing (TopCat.of X) p → ℤ}
    {γ : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p}
    (hc : IsIntegralCocycle c γ) : VanishesOn A c := by
  obtain ⟨z, rfl, hz⟩ := hc
  exact vanishesOn_of_comp hz

theorem IsIntegralCocycle.isCocycle {c : Sing (TopCat.of X) p → ℤ}
    {γ : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p}
    (hc : IsIntegralCocycle c γ) : IsCocycle c := by
  obtain ⟨z, rfl, hz⟩ := hc
  intro σ
  have h1 : (pairChains X A).X₃.d (p + 1) p ≫ (show (pairChains X A).X₃.X p ⟶ intObj from
      ((TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ intObj).iCycles p z)
      = 0 := ConcreteCategory.congr_hom (((TopPair.ofSubset (X := TopCat.of X)
        A).singularCochainComplex intObj ℤ intObj).iCycles_d p (p + 1)) z
  exact isCocycle_of_comp hz h1 σ

/-- A function that vanishes on `A` comes from the chains of the pair. -/
theorem exists_comp_of_vanishesOn {c : Sing (TopCat.of X) p → ℤ} (hA : VanishesOn A c) :
    ∃ φ : (pairChains X A).X₃.X p ⟶ intObj,
      (pairChains X A).g.f p ≫ φ = chainValue c ≫ downIso.inv := by
  have hS := shortExact_pairChains_eval X A p
  have := hS.epi_g
  have h1 : (pairChains X A).f.f p ≫ chainValue c = 0 := by
    refine chain_hom_ext (X := A) fun σ ↦ ?_
    refine (chainValue_subspace c _).trans ((chainValue_simplexChain _ σ).trans ?_)
    exact hA σ
  let φ : (pairChains X A).X₃.X p ⟶ intObj := hS.exact.desc (chainValue c ≫ downIso.inv) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ downIso.inv) h1).trans ?_)
    exact zero_comp)
  have hφ : (pairChains X A).g.f p ≫ φ = chainValue c ≫ downIso.inv := hS.exact.g_desc _ _
  exact ⟨φ, hφ⟩

/-- **Each integral cocycle of a pair has a class.** -/
theorem exists_isIntegralCocycle_of_isCocycle {c : Sing (TopCat.of X) p → ℤ} (hc : IsCocycle c)
    (hA : VanishesOn A c) :
    ∃ γ : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p,
      IsIntegralCocycle c γ := by
  obtain ⟨φ, hφ⟩ := exists_comp_of_vanishesOn hA
  have : Epi ((pairChains X A).g.f (p + 1)) := (shortExact_pairChains_eval X A (p + 1)).epi_g
  have hd : (pairChains X A).X₃.d (p + 1) p ≫ φ = 0 := by
    rw [← cancel_epi ((pairChains X A).g.f (p + 1)), comp_zero, ← Category.assoc,
      (pairChains X A).g.comm, Category.assoc, hφ]
    have h2 : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).d (p + 1) p ≫ chainValue c =
        0 := by
      rw [← chainValue_coboundary, show coboundary c = 0 from funext hc]
      unfold chainValue
      rw [map_zero, comp_zero]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ downIso.inv) h2).trans zero_comp)
  let L := (TopPair.ofSubset (X := TopCat.of X) A).singularCochainComplex intObj ℤ intObj
  refine ⟨_, L.moduleCatCyclesMk φ (p + 1) (by simp) hd, rfl, fun σ ↦ ?_⟩
  have h3 := HomologicalComplex.iCycles_moduleCatCyclesMk L p φ (p + 1) (by simp) hd
  have h4 := ConcreteCategory.congr_hom hφ (simplexChain σ)
  refine Eq.trans ?_ (congrArg (fun φ' : (pairChains X A).X₃.X p ⟶ intObj ↦
    (φ' ((pairChains X A).g.f p (simplexChain σ))).down) h3).symm
  exact (chainValue_simplexChain c σ).symm.trans (congrArg ULift.down h4).symm

/-- **The value of a cap product**: `⟨α, w ⌢ γ⟩ = ⟨c ⌣ α, s⟩` for a cocycle `c` of `γ` and a
relative cycle `s` of `w`. -/
theorem IsIntegralCocycle.cycleValue_cap {c : Sing (TopCat.of X) p → ℤ}
    {γ : (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology intObj ℤ intObj p}
    (hc : IsIntegralCocycle c γ) (h : p + q = n) {α : Sing (TopCat.of X) q → k} (hα : IsCocycle α)
    {w : PairHomology X A n} {s : (pairChains X A).X₂.X n} (hs : IsChainOf s w) :
    cycleValue α ((TopPair.ofSubset (X := TopCat.of X) A).singularCap ℤ (ρ_ _).inv (ρ_ intObj).hom
      p q n h γ w) =
      chainValue (fun σ ↦ (c (SimplexCochains.face 0 p (by omega) σ) : k) *
        α (SimplexCochains.face p q (by omega) σ)) s := by
  obtain ⟨z, rfl, hz⟩ := hc
  obtain ⟨t, ht, rfl⟩ := hs
  let P := TopPair.ofSubset (X := TopCat.of X) A
  let φ : (pairChains X A).X₃.X p ⟶ intObj := (P.singularCochainComplex intObj ℤ intObj).iCycles p z
  have h1 := ConcreteCategory.congr_hom (TopPair.singularCap_homologyπ P ℤ (ρ_ intObj).inv
    (ρ_ intObj).hom p q n h z) t
  refine (congrArg (cycleValue α) h1).trans ?_
  refine (cycleValue_homologyπ hα _).trans ?_
  have h2 := ConcreteCategory.congr_hom (TauCeti.ChainComplex.capCycles_i (k := ℤ)
    (P.alexanderWhitneyDiagonal (ρ_ intObj).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ intObj).hom) p q n h z) t
  refine (congrArg (chainValue α) h2).trans ?_
  refine (congrArg (fun x ↦ chainValue α (TauCeti.ChainComplex.capChain ℤ
    (P.alexanderWhitneyDiagonal (ρ_ intObj).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ intObj).hom) p q n h φ x)) ht.symm).trans ?_
  have h3 : (pairChains X A).g.f n ≫ TauCeti.ChainComplex.capChain ℤ
      (P.alexanderWhitneyDiagonal (ρ_ intObj).inv)
      ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ intObj).hom) p q n h φ ≫ chainValue α =
      chainValue (fun σ ↦ (c (SimplexCochains.face 0 p (by omega) σ) : k) *
        α (SimplexCochains.face p q (by omega) σ)) := by
    refine chain_hom_ext fun σ ↦ ?_
    rw [chainValue_simplexChain]
    have h4 := TopPair.ιChainComplex_singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℤ
      (ρ_ intObj).inv (ρ_ intObj).hom p q n h φ σ
    rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc] at h4
    have h5 := ConcreteCategory.congr_hom h4 (ULift.up (1 : ℤ))
    refine (congrArg (chainValue α) h5).trans ?_
    refine (congrArg (chainValue α) (ιChainComplex_apply (X := X)
      (SimplexCochains.face p q (by omega) σ) (φ ((pairChains X A).g.f p
        (simplexChain (SimplexCochains.face 0 p (by omega) σ)))))).trans ?_
    rw [map_zsmul, chainValue_simplexChain, ← hz, zsmul_eq_mul]
  exact ConcreteCategory.congr_hom h3 s

end TopComb.MiddleDimension
