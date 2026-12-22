module

public import TopComb.GCW.FundamentalGamma
public import TopComb.GCW.Discrete

/-!
# Hopf's criterion by equality of degree

T. tom Dieck, *Transformation Groups*, II(3.20). On an ordinary CW complex
of dimension at most n, two maps to a nonempty (n−1)-connected target are
homotopic precisely when their pullbacks of its fundamental class agree.
For an infinite cyclic homotopy group this is equality of degree in integral
cohomology. We take n at least two and allow infinitely many cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Set
open scoped Pointwise

namespace TopComb

open Fundamental

attribute [local instance 2000] ModuleCat.instLinear

namespace RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Subsingleton G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} [IsEmpty D] (K : RelGCWComplex.{0, 0} G C D)
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [Nonempty Y] {m : ℕ}

/-- In the ordinary case the obstruction criterion is equality of pullbacks
on the skeleton, for any isomorphism of coefficient modules. -/
theorem homotopic_iff_eq_pull
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    {M : ModuleCat.{0} ℤ} (e : homology Z (TopCat.of Y) (m + 2) ≅ M)
    (a b : SkeletonGMap K (Y := Y) (m + 2)) (ha : a.Extendable) (hb : b.Extendable) :
    letI := K.toRelCWComplex
    a.toFun.Homotopic b.toFun ↔
      pull (R := Z) (n := m + 2) e.hom a.top = pull (R := Z) (n := m + 2) e.hom b.top := by
  let := K.toRelCWComplex
  constructor
  · rintro ⟨F⟩
    exact pull_eq_of_homotopy _ (F.compContinuousMap
      ⟨Set.inclusion (by rw [K.coe_skeletonLT_toRelCWComplex (m + 3)]), continuous_inclusion _⟩)
  · intro he
    have hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥ := by
      intro x _ _
      ext g
      rw [Subsingleton.elim g 1]
      exact iff_of_true (Subgroup.one_mem _) (Subgroup.one_mem _)
    obtain ⟨k, -⟩ := K.exists_belowHomotopy_rel hfree hY a b
      (ContinuousMap.ext fun x ↦ isEmptyElim x)
    have hz : k.gammaExtended ha hb = 0 := by
      let e' : ModuleCat.of ℤ (homologyRep G ℤ Y (m + 2)) ≅ M := e
      apply K.absoluteComparison_injective (M := homologyRep G ℤ Y (m + 2)) e'.hom m
      erw [K.absoluteComparison_zero, k.gammaExtended_pull e.hom ha hb, he, sub_self]
    obtain ⟨F, -, -⟩ := (k.gammaExtended_zero_iff hY hfree ha hb).1 hz
    exact ⟨F⟩

end RelGCWComplex

namespace Fundamental

variable {X Y : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] {m : ℕ}

/-- For the trivial group the action on any space is continuous. -/
theorem continuousSMul_unit (T : Type) [TopologicalSpace T] : ContinuousSMul Unit T :=
  ⟨continuous_snd⟩

attribute [local instance] continuousSMul_unit

/-- An ordinary CW complex with its trivial action. -/
def trivialComplex (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    GCWComplex Unit (univ : Set X) :=
  IsCellularAction.toGCWComplex {
    smul_openCell := fun _ _ i ↦ ⟨i, Set.image_id _⟩
    eq_of_smul_openCell := fun g _ _ _ x _ ↦ by rw [Subsingleton.elim g 1, one_smul] }

/-- Restrict an ordinary continuous map to the skeleton. -/
def restrictMap (f : C(X, Y)) (n : ℕ) :
    RelGCWComplex.SkeletonGMap (trivialComplex X) (Y := Y) n :=
  ⟨f.comp ⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩

theorem restrictMap_extendable (f : C(X, Y)) (n : ℕ) : (restrictMap f n).Extendable :=
  ⟨restrictMap f (n + 1), fun _ ↦ rfl⟩

/-- The pullback criterion on an ordinary CW complex. -/
theorem homotopic_iff_pull [Nonempty Y]
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 3 : ℕ) : ℕ∞) : Set X))
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    {M : ModuleCat.{0} ℤ} (e : homology Z (TopCat.of Y) (m + 2) ≅ M) (f g : C(X, Y)) :
    f.Homotopic g ↔ pull (R := Z) (n := m + 2) e.hom (TopCat.ofHom f) =
      pull (R := Z) (n := m + 2) e.hom (TopCat.ofHom g) := by
  constructor
  · rintro ⟨F⟩
    exact pull_eq_of_homotopy _ F
  · intro he
    let K := trivialComplex X
    let := K.toRelCWComplex
    let i : skeletonObj (univ : Set X) (m + 3) ⟶ TopCat.of X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have he' : pull (R := Z) (n := m + 2) e.hom (i ≫ TopCat.ofHom f) =
        pull (R := Z) (n := m + 2) e.hom (i ≫ TopCat.ofHom g) := by
      rw [pull_comp, pull_comp, he]
    obtain ⟨F⟩ := (K.homotopic_iff_eq_pull hY e (restrictMap f _) (restrictMap g _)
      (restrictMap_extendable f _) (restrictMap_extendable g _)).2 he'
    have hx : ∀ x : X, x ∈ K.skeletonLT (m + 3) := by
      unfold K trivialComplex
      rw [IsCellularAction.toGCWComplex_skeletonLT]
      exact hX
    let j : C(X, K.skeletonLT (m + 3)) :=
      ⟨fun x ↦ ⟨x, hx x⟩, continuous_id.subtype_mk _⟩
    exact ⟨F.compContinuousMap j⟩

/-- Equality of pullbacks of the fundamental class detects homotopy. -/
theorem homotopic_iff_fundamental
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 3 : ℕ) : ℕ∞) : Set X))
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (y : Y) (f g : C(X, Y)) :
    let h := fun i hi ↦ hY i hi y
    f.Homotopic g ↔
      TopCat.singularCohomologyMap (TopCat.ofHom f) (m + 2) (fundamentalClass h) =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (m + 2) (fundamentalClass h) := by
  have : Nonempty Y := ⟨y⟩
  exact homotopic_iff_pull hX hY (inverseHurewicz (fun i hi ↦ hY i hi y)) f g

/-- **II(3.20), Hopf's criterion.** When the homotopy group is infinite cyclic,
two maps are homotopic exactly when their degrees in integral cohomology agree. -/
theorem homotopic_iff_degree
    (hX : ∀ x : X, x ∈ (RelCWComplex.skeletonLT (univ : Set X) ((m + 3 : ℕ) : ℕ∞) : Set X))
    (hY : ∀ i < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin i) Y y))
    (y : Y) (e : piModule m y ≅ Z) (f g : C(X, Y)) :
    let h := fun i hi ↦ hY i hi y
    f.Homotopic g ↔ degree h e (TopCat.ofHom f) = degree h e (TopCat.ofHom g) := by
  have : Nonempty Y := ⟨y⟩
  exact homotopic_iff_pull hX hY (degreeIso (fun i hi ↦ hY i hi y) e) f g

end Fundamental

end TopComb
