module

public import TopComb.EquivariantHopf.SimpleDifferences.ObstructionClass

/-!
# Chapter II, Section 3: difference cochains and the obstruction sequence for `n`-simple targets

T. tom Dieck, *Transformation Groups*, pp. 114–119, for a discrete group `G` and `n = m + 2 ≥ 2`.
The target `Y` is a path connected `n`-simple `G`-space, as in the book; no hypothesis is made on
the homotopy groups of `Y` below dimension `n`. The coefficients are the `G`-module `πₙ(Y)`
(`TopComb.SimpleTarget.homotopyRep`, `coefficients_II_3_simple` in `Sections35More.lean`). The
obstruction cochain and its properties (3.11), (3.12) are in that file, also in this generality. For
`n = 1` see `target_II_3_one_simple` there.

* `K.skeletonLT (n + 1)` is the skeleton `Xₙ`, and `SkeletonGMap K n` are the `G`-maps `Xₙ → Y`.
* `a.BelowHomotopy b` are the `G`-homotopies between the restrictions of `a` and `b` to `Xₙ₋₁`.
* `k.simpleDifference hY y₀` is the difference cochain `d(a, k, b)`.
* The free action on `X ∖ A` of the book is used only for the cells of dimension `n` and `n + 1`.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory TopComb TopComb.RelGCWComplex TopComb.SimpleTarget unitInterval TauCeti
open TopComb.RelGCWComplex.SkeletonGMap TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction G Y] {m : ℕ}
  (hY : TopologicalSpace.IsNSimple (m + 2) Y) (y₀ : Y)

section Difference

variable [ContinuousConstSMul G Y] {a b c : SkeletonGMap K (Y := Y) (m + 2)}

/-- **The difference cochain** (pp. 116–117), for a path connected `n`-simple `Y`. On the basis
vector of an `n`-cell `d(a, k, b)` is the class in `πₙ(Y)` of the map on the sphere `∂(I × Dⁿ)`
which is given by `a` and `b`, composed with the characteristic map, on `{0} × Dⁿ` and `{1} × Dⁿ`,
and by `k` on `I × Sⁿ⁻¹`. -/
theorem display_II_3_13_simple_cells (k : a.BelowHomotopy b) (i : K.OrdCell (m + 2)) :
    (k.simpleDifference hY y₀).hom (K.cellularBasis ℤ (m + 2) i) =
      Additive.ofMul (sphereValue hY y₀
        (.mk (k.prismMap.comp (K.prismAlong (K.cellPairMap (m + 2) i))))) :=
  k.simpleDifference_basis hY y₀ i

/-- **Proposition II(3.13)(i)** (p. 117), for a path connected `n`-simple `Y`: the difference
cochain of a map with itself and the constant homotopy vanishes. -/
theorem proposition_II_3_13_simple_refl (a : SkeletonGMap K (Y := Y) (m + 2)) :
    (constant (a := a) (b := a) fun _ _ ↦ rfl).simpleDifference hY y₀ = 0 :=
  simpleDifference_constant hY y₀

/-- **Proposition II(3.13)(ii)** (p. 117), for a path connected `n`-simple `Y`: additivity for the
concatenation of homotopies, `d(a, k, b) + d(b, l, c) = d(a, k + l, c)`. -/
theorem proposition_II_3_13_simple_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    k.simpleDifference hY y₀ + l.simpleDifference hY y₀ = (k.trans l).simpleDifference hY y₀ :=
  (simpleDifference_trans hY y₀ k l).symm

/-- **Proposition II(3.13)(iii)** (p. 117), for a path connected `n`-simple `Y`: the difference
cochain changes the sign for the inverse homotopy. -/
theorem proposition_II_3_13_simple_symm (k : a.BelowHomotopy b) :
    k.simpleDifference hY y₀ = -k.symm.simpleDifference hY y₀ := by
  rw [simpleDifference_symm, neg_neg]

/-- **Lemma II(3.14)** (p. 118), for a path connected `n`-simple `Y`:
`δ d(a, k, b) = c^{n+1}(a) - c^{n+1}(b)`. -/
theorem lemma_II_3_14_simple (k : a.BelowHomotopy b) :
    (K.cellularCochains ℤ (homotopyRep G hY y₀)).d (m + 2) (m + 3) (k.simpleDifference hY y₀) =
      K.simpleObstructionCochain hY y₀ a - K.simpleObstructionCochain hY y₀ b :=
  k.coboundary_simpleDifference hY y₀

/-- **Theorem II(3.10)** (p. 115), for a path connected `n`-simple `Y`: the obstruction class in
`𝔥^{n+1}_G(X, A; πₙ Y)` depends only on the homotopy class of the restriction to `Xₙ₋₁`. -/
theorem theorem_II_3_10_simple_wellDefined (k : a.BelowHomotopy b) :
    K.simpleObstructionClass hY y₀ a = K.simpleObstructionClass hY y₀ b :=
  K.simpleObstructionClass_eq_of_belowHomotopy hY y₀ k

/-- **Theorem II(3.10), naturality in `(X, A)`** (p. 115), for a path connected `n`-simple `Y` and
cellular `G`-maps. -/
theorem theorem_II_3_10_simple_precomp {X' : Type} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (f : CellularGMap K' K) :
    cellularCohomologyMap ℤ f (homotopyRep G hY y₀) (m + 3) (K.simpleObstructionClass hY y₀ a) =
      K'.simpleObstructionClass hY y₀ (a.precomp f) :=
  K.simpleObstructionClass_precomp hY y₀ a f

/-- **Theorem II(3.10), naturality in `Y`** (p. 115), for path connected `n`-simple spaces. -/
theorem theorem_II_3_10_simple_postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [PathConnectedSpace Y'] [ContinuousConstSMul G Y']
    (hY' : TopologicalSpace.IsNSimple (m + 2) Y') (y₁ : Y') (k : C(Y, Y'))
    (hk : ∀ (g : G) y, k (g • y) = g • k y) :
    K.cohomologyCoefficientMap ℤ (homotopyRepMap hY y₀ hY' y₁ k hk) (m + 3)
        (K.simpleObstructionClass hY y₀ a) =
      K.simpleObstructionClass hY' y₁ (SkeletonGMap.postcomp K a k hk) :=
  K.simpleObstructionClass_postcomp hY y₀ hY' y₁ k hk a

/-- **Theorem II(3.10)** (p. 115): the value of the obstruction map on the restriction of `a` to
`Xₙ₋₁` is the class of the obstruction cochain of `a`. -/
theorem theorem_II_3_10_simple_apply (a : SkeletonGMap K (Y := Y) (m + 2)) :
    K.simpleObstructionOnRange hY y₀
      ⟨Quotient.mk _ (SkeletonGMap.restrictSucc (n := m + 1) a), Quotient.mk _ a, rfl⟩ =
        K.simpleObstructionClass hY y₀ a :=
  K.simpleObstructionOnRange_restriction hY y₀ a

end Difference

section Exactness

variable [ContinuousSMul G Y]

/-- **Proposition II(3.13)(iv)** (p. 117), for a path connected `n`-simple `Y` and free `n`-cells.
Given `a : Xₙ → Y`, a homotopy `k` on `Xₙ₋₁` from `a` to `b` and a cochain `c`, there is a `G`-map
`b' : Xₙ → Y` which agrees with `b` on `Xₙ₋₁` such that `d(a, k, b') = c`. -/
theorem proposition_II_3_13_simple_realization (hn : ∀ j, K.isotropy (m + 2) j = ⊥)
    {a b : SkeletonGMap K (Y := Y) (m + 2)} (k : a.BelowHomotopy b)
    (c : (K.cellularChains ℤ).X (m + 2) ⟶ homotopyRep G hY y₀) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 2), b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧
        k'.simpleDifference hY y₀ = c :=
  realize_simpleDifference hY y₀ hn k c

/-- **Theorem II(3.10)** (p. 115), for a path connected `n`-simple `Y`, `n = m + 2`: the sequence
`[Xₙ₊₁, Y]_G → Im([Xₙ, Y]_G → [Xₙ₋₁, Y]_G) → 𝔥^{n+1}_G(X, A; πₙ Y)` is exact. -/
theorem theorem_II_3_10_simple
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (q : Set.range (K.skeletalRestriction Y (m + 1))) :
    K.simpleObstructionOnRange hY y₀ q = 0 ↔ q ∈ Set.range (K.restrictionToRange Y (m + 1)) :=
  K.simpleObstructionOnRange_exact hY y₀ (K.isotropy_eq_bot_of_free hfree _)
    (K.isotropy_eq_bot_of_free hfree _) q

/-- **Theorem II(3.10), on representatives** (p. 119): the obstruction class of `a : Xₙ → Y`
vanishes if and only if the restriction of `a` to `Xₙ₋₁` extends to `Xₙ₊₁`. -/
theorem theorem_II_3_10_simple_representative
    (hn : ∀ j, K.isotropy (m + 2) j = ⊥) (hs : ∀ j, K.isotropy (m + 3) j = ⊥)
    (a : SkeletonGMap K (Y := Y) (m + 2)) :
    K.simpleObstructionClass hY y₀ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), a.EqOnBelow b.restrictSucc :=
  K.simpleObstructionClass_eq_zero_iff_exists_extension hY y₀ hn hs a

end Exactness

end TomDieck
