module

public import TopComb.InvolutionSignature.RelativeKronecker
public import TopComb.InvolutionSignature.FundamentalFunctional
public import TopComb.BaseBordism.SectionCharts
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation

@[expose] public section

/-!
# Evaluation on integral homology classes

* `TopComb.InvolutionInvariant.absEval`: the functional `a ↦ ⟨a, u⟩` on `Hⁿ(X; k)` for a class
  `u ∈ Hₙ(X; ℤ)`.
* `TopComb.InvolutionInvariant.absEval_toAbs`: on classes that come from `Hⁿ(X, X ∖ x; k)` it
  depends only on the image of `u` in `Hₙ(X, X ∖ x; ℤ)`.
* `TopComb.InvolutionInvariant.exists_dual`: a class of `Hⁿ(X, X ∖ x; ℝ)` with the value `1` on a
  given local orientation of a manifold.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology HomologicalComplex Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature

attribute [local instance] CategoryTheory.MonoidalPreadditive.monoidalLinearInt

namespace TopComb.InvolutionInvariant

section Evaluation

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {A : Set X}

/-- The value of a coboundary on a homology class is zero. -/
theorem cycleValue_eq_zero {φ : Sing (TopCat.of X) n → k} (h : IsCoboundary φ)
    (u : AbsHomology X n) : cycleValue φ u = 0 := by
  let L := (TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj
  unfold cycleValue
  generalize (L.moduleCat_homologyπ_surjective n u).choose = z
  cases n with
  | zero =>
    rw [show φ = 0 from h]
    unfold chainValue
    rw [map_zero, comp_zero]
    rfl
  | succ n =>
    obtain ⟨θ, rfl⟩ := h
    refine (ConcreteCategory.congr_hom (chainValue_coboundary θ) _).trans ?_
    refine (congrArg (chainValue θ) (ConcreteCategory.congr_hom (L.iCycles_d (n + 1) n) z)).trans ?_
    exact map_zero (chainValue θ).hom

theorem cycleValue_add (φ ψ : Sing (TopCat.of X) n → k) (u : AbsHomology X n) :
    cycleValue (φ + ψ) u = cycleValue φ u + cycleValue ψ u :=
  ConcreteCategory.congr_hom (chainValue_add _ _) _

/-- The value of a cocycle on a homology class depends only on the class of the cocycle. -/
theorem cycleValue_congr {φ φ' : Sing (TopCat.of X) n → k} {a : AbsH k X n}
    (h : Represents (k := k) (M := ModuleCat.of k k) φ a)
    (h' : Represents (k := k) (M := ModuleCat.of k k) φ' a) (u : AbsHomology X n) :
    cycleValue φ u = cycleValue φ' u := by
  have h₁ := h.add (h'.smul (-1 : k))
  rw [show (-1 : k) • a = -a from neg_one_smul k a, add_neg_cancel, neg_one_smul] at h₁
  have h₂ := cycleValue_eq_zero (h₁.eq_zero_iff.1 rfl) u
  have h₃ : φ = (φ + -φ') + φ' := by rw [neg_add_cancel_right]
  rw [h₃, cycleValue_add, h₂, zero_add]

/-- **Evaluation on an integral homology class** `u ∈ Hₙ(X; ℤ)`: the functional `a ↦ ⟨a, u⟩` on
`Hⁿ(X; k)`. -/
def absEval (u : AbsHomology X n) : AbsH k X n →ₗ[k] k where
  toFun a := cycleValue (exists_represents (k := k) (M := ModuleCat.of k k) a).choose u
  map_add' a b := (cycleValue_congr
    (exists_represents (k := k) (M := ModuleCat.of k k) (a + b)).choose_spec
    ((exists_represents (k := k) (M := ModuleCat.of k k) a).choose_spec.add
      (exists_represents (k := k) (M := ModuleCat.of k k) b).choose_spec) u).trans
        (cycleValue_add _ _ u)
  map_smul' c a := (cycleValue_congr
    (exists_represents (k := k) (M := ModuleCat.of k k) (c • a)).choose_spec
    ((exists_represents (k := k) (M := ModuleCat.of k k) a).choose_spec.smul c) u).trans
      (ConcreteCategory.congr_hom (chainValue_smul c _) _)

theorem absEval_eq {φ : Sing (TopCat.of X) n → k} {a : AbsH k X n}
    (h : Represents (k := k) (M := ModuleCat.of k k) φ a) (u : AbsHomology X n) :
    absEval u a = cycleValue φ u :=
  cycleValue_congr (exists_represents (k := k) (M := ModuleCat.of k k) a).choose_spec h u

/-- **Naturality** of the evaluation. -/
theorem absEval_absPull (f : C(X, Y)) (u : AbsHomology X n) (a : AbsH k Y n) :
    absEval u (absPull f n a) =
      absEval (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) intObj n u) a := by
  obtain ⟨φ, hφ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) a
  rw [absEval_eq (hφ.push (TopCat.ofHom f)), absEval_eq hφ, cycleValue_push f hφ.isCocycle]

/-- The image of a homology class of `X` in the homology of the pair `(X, X ∖ x)`. -/
abbrev toLocal (x : X) (u : AbsHomology X n) : PairHomology X {x}ᶜ n :=
  singularHomologyToLocalHomology intObj x n u

/-- The negative of a relative cycle. -/
theorem isChainOf_neg {w : PairHomology X A n} {s : (pairChains X A).X₂.X n} (hs : IsChainOf s w) :
    IsChainOf (-s) (-w) := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨-z, by rw [map_neg, map_neg, hz], map_neg _ _⟩

/-- **The value on a class with support at a point** `x` is the value on a relative cycle of the
image of `u` in `Hₙ(X, X ∖ x; ℤ)`. -/
theorem absEval_toAbs {x : X} {φ : Sing (TopCat.of X) n → k} {α : PairH k X {x}ᶜ n}
    (h : RelRepresents (k := k) (M := ModuleCat.of k k) φ α) {u : AbsHomology X n}
    {s : (pairChains X {x}ᶜ).X₂.X n} (hs : IsChainOf s (toLocal x u)) :
    absEval u (toAbs _ n α) = chainValue φ s := by
  let L := (TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective n u
  refine (absEval_eq h.represents _).trans ((cycleValue_homologyπ h.isCocycle z).trans ?_)
  refine IsChainOf.chainValue_eq h.isCocycle h.vanishesOn ?_ hs
  have h₁ : IsChainOf (X := X) (A := (univ : Set X)ᶜ) (L.iCycles n z)
      ((TopPair.ofSubset (X := TopCat.of X) (univ : Set X)ᶜ).singularHomologyπ intObj n
        (L.homologyπ n z)) :=
    ⟨HomologicalComplex.cyclesMap (pairChains X (univ : Set X)ᶜ).g n z,
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (pairChains X _).g n) z).symm,
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (pairChains X (univ : Set X)ᶜ).g n) z).symm⟩
  have h₂ := isChainOf_push (ContinuousMap.id X)
    (fun y hy ↦ compl_subset_compl.2 (subset_univ {x}) hy) h₁
  have h₃ : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X)))
      intObj).f n (L.iCycles n z) = L.iCycles n z := by
    have h₄ : SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X)))
        intObj = 𝟙 L :=
      (congrArg (fun f ↦ SSet.chainComplexMap f intObj) (TopCat.toSSet.map_id _)).trans
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj intObj).map_id _)
    exact ConcreteCategory.congr_hom (congrArg (fun F ↦ HomologicalComplex.Hom.f F n) h₄) _
  rw [toLocal, singularHomologyToLocalHomology_apply, localHomologyRestriction_def]
  rw [h₃] at h₂
  exact h₂

/-- The value on a relative class is the value on the image of `u`. -/
theorem absEval_toAbs_eq_pairEval {x : X} (α : PairH k X {x}ᶜ (n + 1))
    (u : AbsHomology X (n + 1)) :
    absEval u (toAbs _ (n + 1) α) = pairEval (toLocal x u) α := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) α
  obtain ⟨s, hs⟩ := exists_isChainOf (toLocal x u)
  exact (absEval_toAbs hφ hs).trans (pairEval_eq hφ hs).symm

end Evaluation

section Manifold

variable {X E : Type} [TopologicalSpace X] [T1Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X] {n : ℕ}

variable (E) in
include E in
/-- **The dual class of a local orientation** `z` at the point `x` of a manifold: a class of
`Hⁿ(X, X ∖ x; ℝ)` whose value on each relative cycle of `z` is `1`. -/
theorem exists_dual (hn : finrank ℝ E = n) {x : X} {z : PairHomology X {x}ᶜ n}
    (hz : IsLocalOrientation x n z) :
    ∃ (α : PairH ℝ X {x}ᶜ n) (φ : Sing (TopCat.of X) n → ℝ),
      RelRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ) φ α ∧
        ∀ s, IsChainOf s z → chainValue φ s = (1 : ℝ) := by
  subst hn
  let e := LocalOrientation.cohomologyEquiv ⟨z, hz⟩ (chartAt E x) (mem_chart_source E x)
    (intCoeff ℝ)
  obtain ⟨φ, hφ⟩ := exists_relRepresentsInt (e.symm (1 : ℝ))
  obtain ⟨α, hα⟩ := hφ.isCocycle.exists_relRepresents (k := ℝ) (M := ModuleCat.of ℝ ℝ)
    hφ.vanishesOn
  exact ⟨α, φ, hα, fun s hs ↦ (hφ.kronecker_eq hs).symm.trans
    ((LocalOrientation.cohomologyEquiv_apply ⟨z, hz⟩ _ _ (intCoeff ℝ) (e.symm (1 : ℝ))).symm.trans
      (e.apply_symm_apply (1 : ℝ)))⟩

variable (E) in
include E in
/-- The group `Hⁿ(X, X ∖ x; ℝ)` of an `n`-manifold is one-dimensional. -/
theorem exists_eq_smul_of_ne_zero (hn : finrank ℝ E = n) {x : X} {α : PairH ℝ X {x}ᶜ n}
    (hα : α ≠ 0) (β : PairH ℝ X {x}ᶜ n) : ∃ c : ℝ, β = c • α := by
  subst hn
  let Φ : PairH ℝ X {x}ᶜ (finrank ℝ E) ≃ₗ[ℝ] ℝ :=
    singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
      (chartAt E x) (mem_chart_source E x)
  have h : Φ α ≠ 0 := fun h ↦ hα (Φ.injective (h.trans (map_zero Φ).symm))
  exact ⟨Φ β / Φ α, Φ.injective (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h])⟩

end Manifold

end TopComb.InvolutionInvariant
