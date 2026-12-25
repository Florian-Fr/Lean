module

public import TopComb.CircleBoundaryIndex.CochainsOfPairs

@[expose] public section

/-!
# Evaluation on integral homology classes of pairs

Let `w ∈ Hₙ(X, A; ℤ)`. For a commutative ring `k` the value `⟨a, w⟩` of a class `a ∈ Hⁿ(X, A; k)`
is the value of a cocycle of `a` on a relative cycle of `w`.

* `TopComb.FramedManifolds.pairEval`: the functional `a ↦ ⟨a, w⟩` on `Hⁿ(X, A; k)`;
* `TopComb.FramedManifolds.pairEval_of_coboundary`: if the cocycle of `a` is the coboundary of a
  function `ψ` on the simplices of `X`, then `⟨a, w⟩` is the value of `ψ` on the boundary `∂w`.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology
open TopComb.SimplexCochains

namespace TopComb.FramedManifolds

/-- The coefficient group `ℤ` of the homology groups. -/
abbrev intObj : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- `Hₙ(X, A; ℤ)`. -/
abbrev PairHomology (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : ModuleCat.{0} ℤ :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularHomology intObj n

/-- `Hₙ(X; ℤ)`. -/
abbrev AbsHomology (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat.{0} ℤ :=
  (TopCat.toSSet.obj (TopCat.of X)).homology intObj n

section Chains

variable {k : Type} [CommRing k] {X Y : TopCat.{0}} {n : ℕ}

/-- The chains with coefficients in `ULift ℤ` as chains with coefficients in `ℤ`. -/
def lowerChain (X : TopCat.{0}) : (TopCat.toSSet.obj X).chainComplex intObj ⟶
    (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ) :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
    (ModuleCat.ofHom (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap :
      intObj ⟶ ModuleCat.of ℤ ℤ)).app (TopCat.toSSet.obj X)

/-- The value of a function on the simplices on an integral chain. -/
def chainValue (φ : Sing X n → k) :
    ((TopCat.toSSet.obj X).chainComplex intObj).X n ⟶ intCoeff k :=
  (lowerChain X).f n ≫ (cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) n).symm φ

theorem chainValue_add (φ ψ : Sing X n → k) :
    chainValue (φ + ψ) = chainValue φ + chainValue ψ := by
  unfold chainValue
  rw [← Preadditive.comp_add]
  exact congrArg _ (map_add (cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) n).symm φ ψ)

theorem chainValue_smul (c : k) (φ : Sing X n → k) :
    chainValue (c • φ) = chainValue φ ≫ mulLeftInt c := by
  unfold chainValue
  rw [Category.assoc]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 (funext fun σ ↦ ?_))
  rw [cochainValuesEquiv_comp, LinearEquiv.apply_symm_apply]
  rfl

theorem chainValue_coboundary (ψ : Sing X n → k) :
    chainValue (coboundary ψ) =
      ((TopCat.toSSet.obj X).chainComplex intObj).d (n + 1) n ≫ chainValue ψ := by
  unfold chainValue
  rw [← Category.assoc, ← (lowerChain X).comm, Category.assoc]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
  have h := values_d (k := ℤ) (M := intCoeff k)
    ((cochainValuesEquiv ℤ (intCoeff k) (TopCat.toSSet.obj X) n).symm ψ)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem chainValue_push (f : X ⟶ Y) (φ : Sing Y n → k) :
    chainValue (fun σ ↦ φ (push f σ)) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) intObj).f n ≫ chainValue φ := by
  unfold chainValue
  have h := congrArg (fun F ↦ HomologicalComplex.Hom.f F n)
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
      (ModuleCat.ofHom (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap :
        intObj ⟶ ModuleCat.of ℤ ℤ)).naturality (TopCat.toSSet.map f))
  have h' : (SSet.chainComplexMap (TopCat.toSSet.map f) intObj).f n ≫ (lowerChain Y).f n =
      (lowerChain X).f n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ)).f n := h
  rw [← Category.assoc, h', Category.assoc]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 (funext fun σ ↦ ?_))
  refine Eq.symm ((cochainValuesEquiv_chainComplexMap ℤ (intCoeff k) _ (TopCat.toSSet.map f) n _
    σ).trans ?_)
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Chains

section Absolute

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The value of a function on the simplices on a cycle of a homology class. -/
def cycleValue (φ : Sing (TopCat.of X) n → k) (u : AbsHomology X n) : k :=
  chainValue φ (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).iCycles n
    (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).moduleCat_homologyπ_surjective
      n u).choose)

/-- The value of a cocycle on a homology class does not depend on the cycle. -/
theorem cycleValue_homologyπ {φ : Sing (TopCat.of X) n → k} (h : IsCocycle φ)
    (z : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).cycles n) :
    cycleValue φ (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).homologyπ n z) =
      chainValue φ (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).iCycles n z) := by
  let L := (TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj
  unfold cycleValue
  set z' := (L.moduleCat_homologyπ_surjective n (L.homologyπ n z)).choose with hz'
  have h1 : L.homologyπ n z' = L.homologyπ n z :=
    (L.moduleCat_homologyπ_surjective n (L.homologyπ n z)).choose_spec
  have h2 : L.homologyπ n (z' - z) = 0 := by rw [map_sub, h1, sub_self]
  obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) (z' - z)).1 h2
  have h3 : L.iCycles n (z' - z) = L.d (n + 1) n y := by
    rw [← hy]
    exact L.moduleCat_iCycles_toCycles_apply _ _ _
  have h4 : chainValue φ (L.d (n + 1) n y) = 0 := by
    have h5 := ConcreteCategory.congr_hom (chainValue_coboundary φ) y
    refine h5.symm.trans ?_
    rw [show coboundary φ = 0 from funext h]
    unfold chainValue
    rw [map_zero, comp_zero]
    rfl
  rw [← h3, map_sub, map_sub] at h4
  exact sub_eq_zero.1 h4

/-- The value of a pulled back cocycle. -/
theorem cycleValue_push (f : C(X, Y)) {φ : Sing (TopCat.of Y) n → k} (h : IsCocycle φ)
    (u : AbsHomology X n) : cycleValue (fun σ ↦ φ (push (TopCat.ofHom f) σ)) u =
      cycleValue φ (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) intObj n u) := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n u
  have h' : IsCocycle fun σ : Sing (TopCat.of X) n ↦ φ (push (TopCat.ofHom f) σ) := fun σ ↦
    (coboundary_push (TopCat.ofHom f) φ σ).trans (h _)
  let F := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) intObj
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F n) z
  have h2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F n) z
  rw [cycleValue_homologyπ h' z, chainValue_push]
  refine Eq.symm ((congrArg (cycleValue φ) h1).trans ?_)
  exact (cycleValue_homologyπ h _).trans (congrArg (chainValue φ) h2)

end Absolute

section Relative

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {A : Set X}

/-- The chains of `A`, of `X` and of the pair `(X, A)`. -/
abbrev pairChains (X : Type) [TopologicalSpace X] (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexShortComplex intObj

theorem shortExact_pairChains (X : Type) [TopologicalSpace X] (A : Set X) :
    (pairChains X A).ShortExact :=
  (TopPair.ofSubset (X := TopCat.of X) A).shortExact_singularChainComplexShortComplex intObj

theorem shortExact_pairChains_eval (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) :
    ((pairChains X A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).ShortExact :=
  (shortExact_pairChains X A).map_of_exact _

/-- The chain `s` of `X` is a relative cycle of the class `w`. -/
def IsChainOf (s : (pairChains X A).X₂.X n) (w : PairHomology X A n) : Prop :=
  ∃ z : (pairChains X A).X₃.cycles n, (pairChains X A).g.f n s = (pairChains X A).X₃.iCycles n z ∧
    (pairChains X A).X₃.homologyπ n z = w

theorem exists_isChainOf (w : PairHomology X A n) :
    ∃ s : (pairChains X A).X₂.X n, IsChainOf s w := by
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (pairChains X A).X₃ n w
  have : Epi ((pairChains X A).g.f n) := (shortExact_pairChains_eval X A n).epi_g
  obtain ⟨s, hs⟩ := (ModuleCat.epi_iff_surjective ((pairChains X A).g.f n)).1 this
    ((pairChains X A).X₃.iCycles n z)
  exact ⟨s, z, hs, hz⟩

/-- **The boundary of a relative cycle**: the class `w` has a relative cycle `s` whose boundary is a
cycle of the class `∂w`. -/
theorem exists_isChainOf_boundary (w : PairHomology X A (n + 1)) :
    ∃ (s : (pairChains X A).X₂.X (n + 1)) (t : (pairChains X A).X₁.cycles n), IsChainOf s w ∧
      (pairChains X A).f.f n ((pairChains X A).X₁.iCycles n t) =
        (pairChains X A).X₂.d (n + 1) n s ∧
      (pairChains X A).X₁.homologyπ n t =
        (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ intObj (n + 1) n rfl w := by
  obtain ⟨t, ht⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (pairChains X A).X₁ n
    ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ intObj (n + 1) n rfl w)
  obtain ⟨s, z, hs, hg, hc⟩ := (shortExact_pairChains X A).moduleCat_exists_d_eq_of_δ_eq
    (n + 1) n (by simp) w t ht.symm
  exact ⟨s, t, ⟨z, hg, hc⟩, hs.symm, ht⟩

theorem chainValue_subspace (φ : Sing (TopCat.of X) n → k) (t : (pairChains X A).X₁.X n) :
    chainValue φ ((pairChains X A).f.f n t) =
      chainValue (fun σ : Sing (TopCat.of A) n ↦ φ (push (inclusionOf (X := TopCat.of X) A) σ)) t :=
  (ConcreteCategory.congr_hom (chainValue_push (inclusionOf (X := TopCat.of X) A) φ) t).symm

/-- The value of a relative cocycle on a class does not depend on the relative cycle. -/
theorem IsChainOf.chainValue_eq {φ : Sing (TopCat.of X) n → k} (h : IsCocycle φ)
    (hA : VanishesOn A φ) {w : PairHomology X A n} {s s' : (pairChains X A).X₂.X n}
    (hs : IsChainOf s w) (hs' : IsChainOf s' w) : chainValue φ s = chainValue φ s' := by
  obtain ⟨z, hz, rfl⟩ := hs
  obtain ⟨z', hz', hzz⟩ := hs'
  let L := (pairChains X A).X₃
  have h2 : L.homologyπ n (z - z') = 0 := by rw [map_sub, hzz, sub_self]
  obtain ⟨y, hy⟩ := (L.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) (z - z')).1 h2
  have : Epi ((pairChains X A).g.f (n + 1)) := (shortExact_pairChains_eval X A (n + 1)).epi_g
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective ((pairChains X A).g.f (n + 1))).1 this y
  have h3 : (pairChains X A).g.f n (s - s' - (pairChains X A).X₂.d (n + 1) n b) = 0 := by
    have h4 := ConcreteCategory.congr_hom ((pairChains X A).g.comm (n + 1) n) b
    have h5 : (pairChains X A).g.f n ((pairChains X A).X₂.d (n + 1) n b) =
        L.d (n + 1) n ((pairChains X A).g.f (n + 1) b) := h4.symm
    have h6 : L.iCycles n (z - z') = L.d (n + 1) n y := by
      rw [← hy]
      exact L.moduleCat_iCycles_toCycles_apply _ _ _
    rw [map_sub, map_sub, h5, hb, hz, hz', ← h6, map_sub, sub_self]
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 (shortExact_pairChains_eval X A n).exact
    _ h3
  have h7 : chainValue φ (s - s' - (pairChains X A).X₂.d (n + 1) n b) = 0 := by
    refine (congrArg (chainValue φ) ht.symm).trans ((chainValue_subspace φ t).trans ?_)
    rw [show (fun σ : Sing (TopCat.of A) n ↦ φ (push (inclusionOf (X := TopCat.of X) A) σ)) = 0
      from funext hA]
    unfold chainValue
    rw [map_zero, comp_zero]
    rfl
  have h8 : chainValue φ ((pairChains X A).X₂.d (n + 1) n b) = 0 := by
    refine (ConcreteCategory.congr_hom (chainValue_coboundary φ) b).symm.trans ?_
    rw [show coboundary φ = 0 from funext h]
    unfold chainValue
    rw [map_zero, comp_zero]
    rfl
  have h9 : chainValue φ (s - s' - (pairChains X A).X₂.d (n + 1) n b) = chainValue φ s -
      chainValue φ s' - chainValue φ ((pairChains X A).X₂.d (n + 1) n b) :=
    (map_sub (chainValue φ).hom _ _).trans (congrArg (· - _) (map_sub (chainValue φ).hom s s'))
  rw [h9, h8, sub_zero] at h7
  exact sub_eq_zero.1 h7

/-- **The value on a relative cycle** depends only on the class of the cocycle. -/
theorem IsChainOf.chainValue_congr {φ φ' : Sing (TopCat.of X) (n + 1) → k}
    {a : PairH k X A (n + 1)}
    (h : RelRepresents (k := k) (M := ModuleCat.of k k) φ a)
    (h' : RelRepresents (k := k) (M := ModuleCat.of k k) φ' a)
    {w : PairHomology X A (n + 1)} {s : (pairChains X A).X₂.X (n + 1)} (hs : IsChainOf s w) :
    chainValue φ s = chainValue φ' s := by
  have h1 := h.add (h'.smul (-1 : k))
  have h0 : a + (-1 : k) • a = 0 := by
    rw [show (-1 : k) • a = -a from neg_one_smul k a, add_neg_cancel]
  rw [neg_one_smul] at h1
  obtain ⟨ψ, hψ, hd⟩ := h1.eq_zero_iff.1 h0
  obtain ⟨s', t, hs', ht, -⟩ := exists_isChainOf_boundary w
  have h2 : chainValue (coboundary ψ) s' = 0 := by
    refine (ConcreteCategory.congr_hom (chainValue_coboundary ψ) s').trans ?_
    refine (congrArg (chainValue ψ) ht.symm).trans ((chainValue_subspace ψ _).trans ?_)
    rw [show (fun σ : Sing (TopCat.of A) n ↦ ψ (push (inclusionOf (X := TopCat.of X) A) σ)) = 0
      from funext hψ]
    unfold chainValue
    rw [map_zero, comp_zero]
    rfl
  have h3 : φ = coboundary ψ + φ' := by
    rw [hd]
    exact (neg_add_cancel_right φ φ').symm
  rw [hs.chainValue_eq h.isCocycle h.vanishesOn hs',
    hs.chainValue_eq h'.isCocycle h'.vanishesOn hs', h3]
  refine (ConcreteCategory.congr_hom (chainValue_add _ _) s').trans ?_
  change chainValue (coboundary ψ) s' + chainValue φ' s' = _
  rw [h2, zero_add]

/-- **Evaluation on an integral class** `w ∈ Hₙ₊₁(X, A; ℤ)`: the functional `a ↦ ⟨a, w⟩` on
`Hⁿ⁺¹(X, A; k)`. -/
def pairEval (w : PairHomology X A (n + 1)) : PairH k X A (n + 1) →ₗ[k] k where
  toFun a := chainValue (exists_relRepresents (k := k) (M := ModuleCat.of k k) a).choose
    (exists_isChainOf w).choose
  map_add' a b := by
    refine ((exists_isChainOf w).choose_spec.chainValue_congr
      (exists_relRepresents (k := k) (M := ModuleCat.of k k) (a + b)).choose_spec
      ((exists_relRepresents (k := k) (M := ModuleCat.of k k) a).choose_spec.add
        (exists_relRepresents (k := k) (M := ModuleCat.of k k) b).choose_spec)).trans ?_
    exact ConcreteCategory.congr_hom (chainValue_add _ _) _
  map_smul' c a := by
    refine ((exists_isChainOf w).choose_spec.chainValue_congr
      (exists_relRepresents (k := k) (M := ModuleCat.of k k) (c • a)).choose_spec
      ((exists_relRepresents (k := k) (M := ModuleCat.of k k) a).choose_spec.smul c)).trans ?_
    exact ConcreteCategory.congr_hom (chainValue_smul c _) _

/-- The value `⟨a, w⟩` is the value of every cocycle of `a` on every relative cycle of `w`. -/
theorem pairEval_eq {φ : Sing (TopCat.of X) (n + 1) → k} {a : PairH k X A (n + 1)}
    (h : RelRepresents (k := k) (M := ModuleCat.of k k) φ a) {w : PairHomology X A (n + 1)}
    {s : (pairChains X A).X₂.X (n + 1)} (hs : IsChainOf s w) : pairEval w a = chainValue φ s :=
  ((exists_isChainOf w).choose_spec.chainValue_congr
    (exists_relRepresents (k := k) (M := ModuleCat.of k k) a).choose_spec h).trans
      ((exists_isChainOf w).choose_spec.chainValue_eq h.isCocycle h.vanishesOn hs)

/-- **The value on the boundary**: if a cocycle of `a ∈ Hⁿ⁺¹(X, A; k)` is the coboundary of a
function `ψ` on the simplices of `X`, then `⟨a, w⟩` is the value of `ψ` on `∂w`. -/
theorem pairEval_of_coboundary {ψ : Sing (TopCat.of X) n → k} {a : PairH k X A (n + 1)}
    (h : RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary ψ) a)
    (w : PairHomology X A (n + 1)) :
    pairEval w a = cycleValue
      (fun σ : Sing (TopCat.of A) n ↦ ψ (push (inclusionOf (X := TopCat.of X) A) σ))
      ((TopPair.ofSubset (X := TopCat.of X) A).singularHomologyδ intObj (n + 1) n rfl w) := by
  obtain ⟨s, t, hs, ht, htw⟩ := exists_isChainOf_boundary w
  have hψ : IsCocycle fun σ : Sing (TopCat.of A) n ↦
      ψ (push (inclusionOf (X := TopCat.of X) A) σ) := fun σ ↦
    (coboundary_push (inclusionOf (X := TopCat.of X) A) ψ σ).trans (h.vanishesOn σ)
  rw [pairEval_eq h hs]
  refine (ConcreteCategory.congr_hom (chainValue_coboundary ψ) s).trans ?_
  refine (congrArg (chainValue ψ) ht.symm).trans ((chainValue_subspace ψ _).trans ?_)
  exact (cycleValue_homologyπ hψ t).symm.trans (congrArg _ htw)

end Relative

end TopComb.FramedManifolds
