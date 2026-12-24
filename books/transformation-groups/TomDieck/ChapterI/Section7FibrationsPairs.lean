module

public import TopComb.TransformationGroups.EquivariantFibration.IsotropyPairsBundle

/-!
# Chapter I, Section 7: the fibres of `M(X, Y) → X/G`

Exercise 2 and the second part of Exercise 3 of (7.5) (p. 53) of T. tom Dieck, *Transformation
Groups*. As in `TomDieck.ChapterI.Section7`, `I(X, Y) = {(x, y) | G_x ⊆ G_y}` is
`TopComb.isotropyPairs G X Y`, `M(X, Y)` is its orbit space and `q : M(X, Y) → X/G` is
`TopComb.isotropyPairsProj G X Y`.
-/

@[expose] public section

open Set Topology MulAction TopComb

namespace TomDieck

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- **Exercise I.(7.5).2** (p. 53). Let `G` be a compact group and `X` a `T₁`-space. The fibre of
`M(X, Y) → X/G` over the orbit `Gx` is homeomorphic to `Y^H`, `H = G_x`, through
`y ↦ G (x, y)`. -/
theorem exercise_I_7_5_2 [CompactSpace G] [ContinuousSMul G X] [ContinuousSMul G Y] [T1Space X]
    (x : X) :
    ∃ e : fixedPoints (stabilizer G x) Y ≃ₜ
        isotropyPairsProj G X Y ⁻¹' {(Quotient.mk _ x : orbitRel.Quotient G X)},
      ∀ y, (e y : orbitRel.Quotient G (isotropyPairs G X Y)) =
        Quotient.mk _ (⟨(x, y), prodMk_mem_isotropyPairs.2 y.2⟩ : isotropyPairs G X Y) :=
  ⟨isotropyPairsFiberHomeomorph G Y x, isotropyPairsFiberHomeomorph_apply x⟩

/-- **Exercise I.(7.5).3** (p. 53), second part. If `p : X → B` is a principal `G`-bundle, the map
`q : M(X, Y) → X/G ≅ B` is a fibre bundle with fibre `Y` and structure group `G`. The charts are
the restrictions of the maps `(y, b) ↦ G (φ(e, b), y)` for the equivariant charts `φ` of `p`. -/
theorem exercise_I_7_5_3_bundle [ContinuousSMul G Y] {B : Type*} [TopologicalSpace B] {p : X → B}
    (hp : HasEquivariantCharts G p) :
    ∃ Φ : Set (BundleChart Y (hp.orbitHomeomorph ∘ isotropyPairsProj G X Y)),
      IsStructureBundle (fun (y : Y) (g : G) => g⁻¹ • y) _ Φ ∧
        ∀ ψ ∈ Φ, ∃ (φ : BundleChart G p) (_ : φ.IsEquivariant) (hb : ψ.base ⊆ φ.base),
          ∀ (y : Y) (b : ψ.base), ψ (y, b) = Quotient.mk _
            (⟨(φ (1, inclusion hb b), y), (hp.isAdmissible (Y := Y)).2 _⟩ :
              isotropyPairs G X Y) :=
  hp.exists_isStructureBundle_isotropyPairsProj

end TomDieck
