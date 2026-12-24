module

public import TopComb.EquivariantHopf.CircleTargets.FreePair
public import TopComb.GCW.FundamentalPullback
public import TopComb.GCW.FundamentalDegree
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The fundamental class and the degree in degrees `n ≥ 1`

T. tom Dieck, *Transformation Groups*, II(3.18)–(3.20), p. 121, for targets `Y` in the sense of
`TopComb.HurewiczTarget` in degree `n = m + 1`. These are the `(n - 1)`-connected spaces for `n ≥ 2`
and the path connected spaces with commutative fundamental group for `n = 1`. For an isomorphism
`e : Hₙ(Y; ℤ) ≅ M` the fundamental class `ι(Y) ∈ Hⁿ(Y; M)` is the class with evaluation `e`, and
`TopComb.Fundamental.pull e f` is its pullback `f^* ι(Y)`.

* `HurewiczTarget.primaryObstruction_eq_δ`: the primary obstruction is `δ f^* ι(Y)`, (3.18);
* `HurewiczTarget.extension_iff_δ_eq_zero`: `f` extends over the `(n + 1)`-skeleton if and only if
  this class vanishes;
* `HurewiczTarget.homotopic_iff_pull`: on a CW complex of dimension at most `n`, homotopy of maps is
  equality of the pullbacks of `ι(Y)`;
* `CyclicTarget.homotopic_iff_integralPullback`: Hopf's criterion (3.20) if `πₙ(Y) ≅ ℤ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Set

namespace TopComb

open Fundamental RelGCWComplex

attribute [local instance 2000] ModuleCat.instLinear

section Obstruction

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {m : ℕ}
  {M : ModuleCat.{0} ℤ}

/-- The singular class on `(Xₙ₊₁, A)`, `n = m + 1`, which corresponds to the obstruction class of a
map on `Xₙ`. -/
theorem RelGCWComplex.obstructionClass_comparison_succ (e : homology Z (TopCat.of Y) (m + 1) ⟶ M)
    (a : SkeletonGMap K (Y := Y) (m + 1)) :
    letI := K.toRelCWComplex
    K.cellularComparison (M := homologyRep G ℤ Y (m + 1)) e m (K.obstructionClass ℤ a) =
      (skeletonBasePair C (m + 2)).singularCohomologyδ Z ℤ M (m + 1) (m + 2) rfl
        (pull (R := Z) (n := m + 1) e (K.baseTop a.baseMap)) := by
  let := K.toRelCWComplex
  unfold obstructionClass
  dsimp only
  erw [K.cellularComparison_apply]
  unfold singularOfCycle
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk, ← K.baseTop_restriction a]
  have he : K.forgetCochain (K.obstructionCochain ℤ a) =
      (skeletonPair C (m + 2)).singularHomologyδ Z (m + 2) (m + 1) rfl ≫
        SSet.homologyMap (TopCat.toSSet.map a.top) Z (m + 1) := rfl
  erw [he, Category.assoc]
  exact onSkeleton_connecting C (R := Z) (n := m + 1) e a.top

namespace HurewiczTarget

variable (hY : HurewiczTarget Y (m + 1)) [Nonempty Y]

/-- **II(3.18)** for `n ≥ 1`. The primary obstruction is the coboundary of the pullback of the
fundamental class. -/
theorem primaryObstruction_eq_δ (e : homology Z (TopCat.of Y) (m + 1) ⟶ M)
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    letI := K.toRelCWComplex
    K.singularComparison (M := homologyRep G ℤ Y (m + 1)) e m
        (K.primaryObstruction hfree hY.connected ℤ f hf) =
      (complexBasePair C).singularCohomologyδ Z ℤ M (m + 1) (m + 2) rfl
        (pull (R := Z) (n := m + 1) e (K.baseTop f)) := by
  let := K.toRelCWComplex
  apply K.singularRestriction_injective Z M (m + 1)
  have hn := TopPair.singularCohomologyδ_naturality (R := Z) (k := ℤ) (M := M)
    (skeletonBasePairToComplex C (m + 2)) (m + 1) (m + 2)
  erw [skeletonBasePairToComplex_snd, TopCat.singularCohomologyMap_id, Category.id_comp] at hn
  erw [K.singularComparison_restrict, ← ModuleCat.comp_apply, hn]
  obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY.connected f hf
  rw [K.primaryObstruction_eq hfree hY.connected ℤ _ hf a rfl]
  exact K.obstructionClass_comparison_succ e a

include hY in
/-- **II(3.18), application**, for `n ≥ 1` and complexes without group action: a map on the base
extends over the `(n + 1)`-skeleton if and only if `δ f^* ι(Y) = 0`. -/
theorem extension_iff_δ_eq_zero [Subsingleton G] (e : homology Z (TopCat.of Y) (m + 1) ≅ M)
    (f : C(D, Y)) :
    letI := K.toRelCWComplex
    (∃ b : SkeletonGMap K (Y := Y) (m + 2), b.baseMap = f) ↔
      (complexBasePair C).singularCohomologyδ Z ℤ M (m + 1) (m + 2) rfl
        (pull (R := Z) (n := m + 1) e.hom (K.baseTop f)) = 0 := by
  let := K.toRelCWComplex
  have hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥ := fun x _ _ ↦ by
    ext g
    rw [Subsingleton.elim g 1]
    exact iff_of_true (Subgroup.one_mem _) (Subgroup.one_mem _)
  have hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x := by
    intro γ x
    rw [Subsingleton.elim γ 1, one_smul G (f x)]
    exact congrArg f (Subtype.ext (one_smul _ _))
  let e' : ModuleCat.of ℤ (homologyRep G ℤ Y (m + 1)) ≅ M := e
  erw [← hY.primaryObstruction_exact hfree f hf, ← hY.primaryObstruction_eq_δ K e.hom hfree f hf,
    ← K.singularComparison_zero (M := homologyRep G ℤ Y (m + 1)) e'.hom m]
  exact (K.singularComparison_injective (M := homologyRep G ℤ Y (m + 1)) e'.hom m).eq_iff.symm

end HurewiczTarget

end Obstruction

section Degree

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [Nonempty Y] {m : ℕ}

attribute [local instance] continuousSMul_unit

/-- **II(3.20), general coefficients**, for `n = m + 1 ≥ 1`. On a CW complex of dimension at most
`n`, two maps are homotopic if and only if the pullbacks of the fundamental class agree. -/
theorem HurewiczTarget.homotopic_iff_pull (hY : HurewiczTarget Y (m + 1))
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 2 : ℕ) : ℕ∞) : Set X))
    {M : ModuleCat.{0} ℤ} (e : homology Z (TopCat.of Y) (m + 1) ≅ M) (f g : C(X, Y)) :
    f.Homotopic g ↔ pull (R := Z) (n := m + 1) e.hom (TopCat.ofHom f) =
      pull (R := Z) (n := m + 1) e.hom (TopCat.ofHom g) := by
  refine ⟨fun ⟨F⟩ ↦ pull_eq_of_homotopy _ F, fun he ↦ ?_⟩
  let K := trivialComplex X
  let := K.toRelCWComplex
  let i : skeletonObj (univ : Set X) (m + 2) ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have he' : pull (R := Z) (n := m + 1) e.hom (i ≫ TopCat.ofHom f) =
      pull (R := Z) (n := m + 1) e.hom (i ≫ TopCat.ofHom g) := by
    rw [pull_comp, pull_comp, he]
  have hfree : ∀ x ∈ (univ : Set X), x ∉ (∅ : Set X) → MulAction.stabilizer Unit x = ⊥ :=
    fun x _ _ ↦ by
      ext u
      exact iff_of_true rfl (Subgroup.mem_bot.2 rfl)
  let a := restrictMap f (m + 1)
  let b := restrictMap g (m + 1)
  have ha := restrictMap_extendable f (m + 1)
  have hb := restrictMap_extendable g (m + 1)
  obtain ⟨k, -⟩ := K.exists_belowHomotopy_rel hfree hY.connected a b
    (ContinuousMap.ext fun x ↦ isEmptyElim x)
  let e' : ModuleCat.of ℤ (homologyRep Unit ℤ Y (m + 1)) ≅ M := e
  have hs : K.SameSigns e'.hom 1 m := by
    refine ⟨fun u ↦ ?_, fun u v ↦ ?_⟩
    · obtain rfl : u = 1 := rfl
      rw [map_one, MonoidHom.one_apply, Units.val_one, one_smul]
      rfl
    · have hu : skeletonMap (univ : Set X) univ (K.isCellular_smulHom u) (m + 2) = 𝟙 _ := by
        ext x
        refine (congrArg Subtype.val (skeletonMap_apply (D := ∅) (E := ∅) (univ : Set X) univ
          (K.isCellular_smulHom u) (m + 2) x)).trans ?_
        exact one_smul Unit (x : X)
      rw [MonoidHom.one_apply, Units.val_one, one_smul]
      erw [hu, TopCat.singularCohomologyMap_id]
      rfl
  have hz : k.gammaExtended ha hb = 0 := by
    apply k.gammaExtended_eq_zero_of_boundary
    apply hs.exists_boundary_of_equivariantClass_eq_zero
      (K.isotropy_eq_bot_of_free hfree _)
    · have : IsEmpty (skeletonObj (univ : Set X) 0) := ⟨fun x ↦ by
        have h0 : ((RelCWComplex.skeletonLT (univ : Set X) ((0 : ℕ) : ℕ∞) :
            RelCWComplex.Subcomplex _) : Set X) ⊆ ∅ :=
          ((K.coe_skeletonLT_toRelCWComplex 0).trans K.skeletonLT_zero).subset
        exact h0 x.2⟩
      exact TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _ _
    · intro u hu
      rwa [Fintype.card_unit, Nat.cast_one, one_smul] at hu
    · exact (k.equivariantClass_difference e.hom).trans (sub_eq_zero.2 he')
  obtain ⟨F, -, -⟩ := (hY.gammaExtended_zero_iff hfree k ha hb).1 hz
  have hx : ∀ x : X, x ∈ K.skeletonLT (m + 2) := by
    unfold K trivialComplex
    rw [IsCellularAction.toGCWComplex_skeletonLT]
    exact hX
  exact ⟨F.compContinuousMap ⟨fun x ↦ ⟨x, hx x⟩, continuous_id.subtype_mk _⟩⟩

/-- **II(3.20), Hopf's criterion**, for `n = m + 1 ≥ 1`. Let `X` be a CW complex of dimension at
most `n` and `Y` an `(n - 1)`-connected space with `πₙ(Y) ≅ ℤ`. Two maps `f, g : X → Y` are
homotopic if and only if they have the same degree `f^* z(Y) = g^* z(Y)` in `Hⁿ(X; ℤ)`. -/
theorem CyclicTarget.homotopic_iff_integralPullback (T : CyclicTarget Y m)
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 2 : ℕ) : ℕ∞) : Set X))
    (oY : CohomologyOrientation Y (m + 1)) (f g : C(X, Y)) :
    f.Homotopic g ↔ integralPullback f (m + 1) oY.generator =
      integralPullback g (m + 1) oY.generator := by
  have := T.isIso_orientationEvaluation oY
  rw [T.hurewicz.homotopic_iff_pull hX (asIso (orientationEvaluation oY)) f g]
  exact Eq.congr (T.pull_orientationEvaluation oY f) (T.pull_orientationEvaluation oY g)

end Degree

end TopComb
