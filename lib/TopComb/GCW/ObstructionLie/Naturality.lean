module

public import TopComb.GCW.ObstructionLie.HomotopyTheory

/-!
# Naturality of obstruction classes in the target

T. tom Dieck, *Transformation Groups*, II(3.10) and II(3.16)(v). Let `f : Y → Y'` be a `G`-map, and
let obstruction theories for `Y` and `Y'` in degree `n` be given. A morphism of obstruction theories
over `f` is a homomorphism of the coefficients which carries the obstruction cocycles and difference
cochains of maps `a` into `Y` to those of `f ∘ a` (`TopComb.ObstructionTheory.Morphism`). Then the
induced homomorphism in equivariant cohomology carries the obstruction classes and the classes
`γ(a, k, b)` to those of the composites.

For coefficients `Hₙ(Y)` and `πₙ(Y)` the homomorphism induced by `f` is such a morphism
(`TopComb.HurewiczTarget.obstructionTheoryMorphism`,
`TopComb.SimpleTarget.obstructionTheoryMorphism`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval TauCeti

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap

variable {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup G} [N.Normal]
  [PathConnectedSpace N] {Y Y' : Type} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Y']
  [MulAction G Y'] {n : ℕ}

/-- The homomorphism in equivariant cohomology induced by a homomorphism of the coefficients. -/
def RelGCWComplex.componentCoefficientMap (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex.{0, 0} G C D)
    {M M' : Rep.{0} R (G ⧸ N)} (φ : M ⟶ M') (p : ℕ) :
    K.componentCohomology R N M p ⟶ K.componentCohomology R N M' p :=
  HomologicalComplex.homologyMap ((K.componentChains R N).linearYonedaObjMap R φ) p

namespace ObstructionTheory

/-- A homomorphism of the coefficients which carries the obstruction cocycles and the difference
cochains of maps into `Y` to those of the composites with a `G`-map `f : Y → Y'`. -/
structure Morphism (T : ObstructionTheory N Y n) (T' : ObstructionTheory N Y' n) (f : C(Y, Y'))
    (hf : ∀ (g : G) y, f (g • y) = g • f y) where
  /-- The homomorphism of the coefficients. -/
  map : T.coeff ⟶ T'.coeff
  /-- Compatibility with the obstruction cocycles. -/
  cochain_postcomp {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} (a : SkeletonGMap K (Y := Y) n) :
    T'.cochain (postcomp K a f hf) = T.cochain a ≫ map
  /-- Compatibility with the difference cochains. -/
  difference_postcomp {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) : T'.difference (k.postcomp f hf) = T.difference k ≫ map

namespace Morphism

variable {T : ObstructionTheory N Y n} {T' : ObstructionTheory N Y' n} {f : C(Y, Y')}
  {hf : ∀ (g : G) y, f (g • y) = g • f y} (φ : T.Morphism T' f hf)
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n}

/-- **II(3.10), naturality in the target.** -/
theorem obstructionClass_postcomp (a : SkeletonGMap K (Y := Y) n) :
    K.componentCoefficientMap ℤ φ.map (n + 1) (T.obstructionClass a) =
      T'.obstructionClass (postcomp K a f hf) := by
  unfold componentCoefficientMap obstructionClass
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  erw [ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact (φ.cochain_postcomp a).symm

/-- **II(3.16)(v).** Naturality of `γ` in the target. -/
theorem gamma_postcomp (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    K.componentCoefficientMap ℤ φ.map n (T.gamma k ha hb) =
      T'.gamma (k.postcomp f hf) (ha.postcomp f hf) (hb.postcomp f hf) := by
  unfold componentCoefficientMap gamma
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  erw [ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact (φ.difference_postcomp k).symm

end Morphism

end ObstructionTheory

/-- A `G`-map `f : Y → Y'` induces a morphism of the obstruction theories with homology
coefficients. -/
def HurewiczTarget.obstructionTheoryMorphism [IsTopologicalGroup G] [DiscreteTopology (G ⧸ N)]
    [ContinuousSMul G Y] [ContinuousSMul G Y'] (hY : HurewiczTarget Y n) (hY' : HurewiczTarget Y' n)
    (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y) :
    (hY.obstructionTheory N).Morphism (hY'.obstructionTheory N) f hf where
  map := homologyCoefficientsMap N f hf n
  cochain_postcomp a := HomologyObstruction.hom_ext_linear
    (congrArg ModuleCat.Hom.hom (HomologyObstruction.cochainHom_postcomp f hf a))
  difference_postcomp k := HomologyObstruction.hom_ext_linear
    (congrArg ModuleCat.Hom.hom (HomologyObstruction.differenceHom_postcomp k f hf))

/-- A `G`-map `f : Y → Y'` induces a morphism of the obstruction theories with coefficients in
homotopy groups. -/
def SimpleTarget.obstructionTheoryMorphism [IsTopologicalGroup G] [DiscreteTopology (G ⧸ N)]
    [PathConnectedSpace Y] [PathConnectedSpace Y'] [ContinuousSMul G Y] [ContinuousSMul G Y']
    {d : ℕ} (hY : TopologicalSpace.IsNSimple (d + 2) Y) (y₀ : Y)
    (hY' : TopologicalSpace.IsNSimple (d + 2) Y') (y₁ : Y')
    (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y) :
    (SimpleTarget.obstructionTheory N hY y₀).Morphism
      (SimpleTarget.obstructionTheory N hY' y₁) f hf where
  map := homotopyCoefficientsMap N hY y₀ hY' y₁ f hf
  cochain_postcomp a := HomotopyObstruction.cochain_postcomp N hY y₀ hY' y₁ f hf a
  difference_postcomp k := HomotopyObstruction.difference_postcomp hY y₀ N hY' y₁ f hf k

end TopComb
