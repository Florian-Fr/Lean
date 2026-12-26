module

public import TopComb.ChernCharacter.PointThomClasses
public import TopComb.MiddleDimension.IntegralClasses

/-!
# Classes with support at a point

* `FramedManifolds.topEval_eq_absEval`: the two evaluations on the fundamental class of a closed
  oriented manifold agree;
* `FramedManifolds.topEval_toAbs`: the value of a class `a ∈ Hⁿ(M, M ∖ p)` on the fundamental class
  is its value on the local orientation at `p`;
* `FramedManifolds.exists_res_eq`, `FramedManifolds.exists_pairEval_eq`: for a chart `χ` and a class
  `Λ` of the model space there is a class of `(M, M ∖ p)` with the restriction `χ^*Λ` to the domain
  of `χ`, and its values on local orientations at `p` are values of `Λ` on local orientations at
  `χ(p)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set TauCeti HomologicalComplex
open TopComb.SimplexCochains TopComb.InvolutionInvariant TopComb.InvolutionSignature
  TopComb.NormalFieldCuts

namespace TopComb.FramedManifolds

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The two evaluations on an integral homology class agree. -/
theorem evalInt_eq_absEval (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
    n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) (a : AbsH k X n) :
    evalInt z a = absEval (homologyMap (liftChain (TopCat.of X)).hom n z) a := by
  obtain ⟨φ, hφ, hφ'⟩ := sameCochain_toInt a
  let L := (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)
  let L' := (TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj
  obtain ⟨c, rfl⟩ := L.moduleCat_homologyπ_surjective n z
  have h₁ : homologyMap (liftChain (TopCat.of X)).hom n (L.homologyπ n c) =
      L'.homologyπ n (cyclesMap (liftChain (TopCat.of X)).hom n c) :=
    ConcreteCategory.congr_hom (homologyπ_naturality (liftChain (TopCat.of X)).hom n) c
  have h₂ : L'.iCycles n (cyclesMap (liftChain (TopCat.of X)).hom n c) =
      (liftChain (TopCat.of X)).hom.f n (L.iCycles n c) :=
    ConcreteCategory.congr_hom (cyclesMap_i (liftChain (TopCat.of X)).hom n) c
  refine Eq.trans ?_ ((absEval_eq hφ _).trans ((congrArg _ h₁).trans
    ((cycleValue_homologyπ hφ.isCocycle _).trans (congrArg _ h₂)))).symm
  obtain ⟨y, hy, hy'⟩ := hφ'
  change (TopCat.of X).singularKronecker ℤ n (toInt n a) _ = _
  rw [← hy]
  refine (ConcreteCategory.congr_hom ((TopCat.of X).singularKronecker_homologyπ
    (R := ModuleCat.of ℤ ℤ) (M := intCoeff k) ℤ n y) c).trans ?_
  have h₃ : (liftChain (TopCat.of X)).hom ≫ lowerChain (TopCat.of X) = 𝟙 _ := by
    have h₄ : liftIso.hom ≫ (ModuleCat.ofHom (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap :
        intObj ⟶ ModuleCat.of ℤ ℤ) = 𝟙 _ := by
      ext
      rfl
    have h₅ := congrArg (fun f ↦ ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map f).app
      (TopCat.toSSet.obj (TopCat.of X))) h₄
    exact (congrArg (fun f ↦ NatTrans.app f (TopCat.toSSet.obj (TopCat.of X)))
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map_comp _ _).symm).trans (h₅.trans
        (congrArg (fun f ↦ NatTrans.app f (TopCat.toSSet.obj (TopCat.of X)))
          ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map_id _)))
  have h₆ : (liftChain (TopCat.of X)).hom.f n ≫ chainValue φ =
      ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (intCoeff k)).iCycles n y := by
    have h₇ := congrArg (fun f ↦ HomologicalComplex.Hom.f f n) h₃
    have h₈ := (LinearEquiv.symm_apply_eq (cochainValuesEquiv ℤ (intCoeff k)
      (TopCat.toSSet.obj (TopCat.of X)) n)).2 hy'.symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₇).trans
      ((Category.id_comp _).trans h₈))
  exact (ConcreteCategory.congr_hom h₆ _).symm

section Manifold

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **The evaluation on the fundamental class** `⟨a, [M]⟩`. -/
theorem topEval_eq_absEval (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
    (a : AbsH k M n) : topEval o hn a = absEval (o.fundamentalClass hn) a := by
  refine (evalInt_eq_absEval _ a).trans (congrArg (fun u ↦ absEval u a) ?_)
  refine (exists_liftChain_eq o hn).choose_spec.trans ?_
  exact o.mapFundamentalClass_id hn

/-- **The value of a class with support at a point** on the fundamental class. -/
theorem topEval_toAbs (o : HomologicalOrientation M E (n + 1)) (hn : finrank ℝ E = n + 1) (p : M)
    (a : PairH k M {p}ᶜ (n + 1)) :
    topEval o hn (toAbs {p}ᶜ (n + 1) a) = pairEval (o p).val a := by
  rw [topEval_eq_absEval, absEval_toAbs_eq_pairEval]
  exact congrArg (fun w ↦ pairEval w a) (o.singularHomologyToLocalHomology_fundamentalClass hn p)

end Manifold

section Chart

variable {Y F : Type} [TopologicalSpace Y] [TopologicalSpace F] {W : Set Y}

theorem mapsTo_chart {χ : C(W, F)} (hχ : Function.Injective χ) {p : W} {v : F} (hv : χ p = v) :
    MapsTo χ {x : W | x.1 ∉ ({p.1} : Set Y)} {v}ᶜ :=
  fun _ hx h ↦ hx (congrArg Subtype.val (hχ (Eq.trans h hv.symm)))

theorem mapsTo_id_chart (p : W) :
    MapsTo (ContinuousMap.id W) {p}ᶜ {x : W | x.1 ∉ ({p.1} : Set Y)} :=
  fun _ hx h ↦ hx (Subtype.ext h)

/-- The values of a class with the restriction `χ^*Λ`. -/
theorem exists_pairEval_eq [T1Space Y] [T1Space F] (hW : IsOpen W) {p : W} {χ : C(W, F)}
    (hχ : IsOpenEmbedding χ) {v : F} (hv : χ p = v) {Λ : PairH k F {v}ᶜ (n + 1)}
    {a : PairH k Y {p.1}ᶜ (n + 1)}
    (ha : BaseBordism.res W (n + 1) a = pairPull χ (mapsTo_chart hχ.injective hv) (n + 1) Λ)
    {z : PairHomology Y {p.1}ᶜ (n + 1)} (hz : IsLocalOrientation p.1 (n + 1) z) :
    ∃ z' : PairHomology F {v}ᶜ (n + 1), IsLocalOrientation v (n + 1) z' ∧
      pairEval z a = pairEval z' Λ := by
  subst hv
  have hi := hW.isOpenEmbedding_subtypeVal
  obtain ⟨w, hw⟩ := (hi.localOrientationEquiv p (n + 1)).surjective ⟨z, hz⟩
  have h₁ := (pairPush_localOrientation hi p w).trans (congrArg Subtype.val hw)
  have h₂ := pairPush_localOrientation hχ p w
  refine ⟨_, (hχ.localOrientationEquiv p (n + 1) w).property, ?_⟩
  have h₃ := pairEval_pairPull (inclMap W) (mapsTo_compl_singleton hi.injective p) w.val a
  have h₄ := pairEval_pairPull χ (mapsTo_compl_singleton hχ.injective p) w.val Λ
  have h₅ := pairPull_pairPull (.id W) (mapsTo_id_chart p) (inclMap W)
    (BaseBordism.mapsTo_res {p.1} W) (n + 1) a
  have h₆ := pairPull_pairPull (.id W) (mapsTo_id_chart p) χ (mapsTo_chart hχ.injective rfl)
    (n + 1) Λ
  have h₇ : pairPull (inclMap W) (mapsTo_compl_singleton hi.injective p) (n + 1) a =
      pairPull χ (mapsTo_compl_singleton hχ.injective p) (n + 1) Λ :=
    h₅.symm.trans ((congrArg (pairPull (.id W) (mapsTo_id_chart p) (n + 1)) ha).trans h₆)
  refine (congrArg (fun z ↦ pairEval z a) h₁.symm).trans (h₃.symm.trans ?_)
  exact (congrArg (pairEval w.val) h₇).trans (h₄.trans (congrArg (fun z ↦ pairEval z Λ) h₂))

/-- **The class of a chart**: let `χ` be a map of an open subset `W` of `Y` that is injective,
`p ∈ W`. For each class `Λ` of `(F, F ∖ χ(p))` there is a class of `(Y, Y ∖ p)` with the restriction
`χ^*Λ` to `W`. -/
theorem exists_res_eq [T1Space Y] (hW : IsOpen W) {p : W} {χ : C(W, F)}
    (hχ : Function.Injective χ) {v : F} (hv : χ p = v) (Λ : PairH k F {v}ᶜ n) :
    ∃ a : PairH k Y {p.1}ᶜ n, BaseBordism.res W n a = pairPull χ (mapsTo_chart hχ hv) n Λ :=
  (BaseBordism.bijective_res isClosed_singleton hW (singleton_subset_iff.2 p.2) n).2 _

end Chart

end TopComb.FramedManifolds
