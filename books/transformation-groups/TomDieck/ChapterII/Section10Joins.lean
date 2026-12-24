module

public import TopComb.EquivariantHomotopy.HomotopyRep.JoinRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRep.OrientationBehaviour

/-!
# Chapter II, Section 10. Joins of homotopy representations

The join `X * Y` of two G-spaces is taken with the topology of its coordinates and with
`X * ∅ = X`. For the quotient topology of p. 169 on the join of two nonempty spaces it gives the
same G-homotopy type, and for compact Hausdorff spaces the same space.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb MulAction HomotopySphere

universe u v

section Join

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y]

/-- **Section II.10** (p. 169). The fixed sets of a join: `(X * Y)^H = X^H * Y^H`. -/
def join_II_10_fixed (H : Subgroup G) :
    fixedPoints H (PairJoin X Y) ≃ₜ PairJoin (fixedPoints H X) (fixedPoints H Y) :=
  PairJoin.fixed H

/-- **Section II.10** (p. 169). The join with the quotient topology of `X × [0,1] × Y` has the
G-homotopy type of the join in coordinates. -/
theorem join_II_10_quotient [Nonempty X] [Nonempty Y] :
    GHomotopyEquivalent G (QuotientJoin X Y) (PairJoin X Y) :=
  QuotientJoin.gHomotopyEquivalent G X Y

/-- **Section II.10** (p. 169). For compact Hausdorff spaces the two topologies agree. -/
def join_II_10_compact [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] : QuotientJoin X Y ≃ₜ PairJoin X Y :=
  QuotientJoin.homeomorphPairJoin

/-- **Section II.10** (p. 169). The G-homotopy type of a join depends only on the G-homotopy
types of the factors. -/
theorem join_II_10_homotopy {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X']
    [TopologicalSpace Y'] [MulAction G Y'] (h : GHomotopyEquivalent G X X')
    (h' : GHomotopyEquivalent G Y Y') :
    GHomotopyEquivalent G (PairJoin X Y) (PairJoin X' Y') :=
  PairJoin.gHomotopyEquivalent h h'

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- **Section II.10** (p. 169). The join of two G-spaces of finite orbit type has finite orbit
type, for a compact Lie group and closed isotropy groups. -/
theorem join_II_10_orbitTypes [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hcX : ∀ x : X, IsClosed (stabilizer G x : Set G))
    (hcY : ∀ y : Y, IsClosed (stabilizer G y : Set G))
    (hX : (Set.range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hY : (Set.range (orbitTypeOf G : Y → OrbitType G)).Finite) :
    (Set.range (orbitTypeOf G : PairJoin X Y → OrbitType G)).Finite :=
  PairJoin.finite_orbitTypes_of_lie hG hcX hcY hX hY

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- **Exercise II(10.28).1** (p. 176). The product of two G-spaces of finite orbit type has
finite orbit type, for a compact Lie group and closed isotropy groups. -/
theorem exercise_II_10_28_1 [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hcX : ∀ x : X, IsClosed (stabilizer G x : Set G))
    (hcY : ∀ y : Y, IsClosed (stabilizer G y : Set G))
    (hX : (Set.range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hY : (Set.range (orbitTypeOf G : Y → OrbitType G)).Finite) :
    (Set.range (orbitTypeOf G : X × Y → OrbitType G)).Finite :=
  finite_orbitTypes_prod_of_lie hG hcX hcY hX hY

/-- **Display II(10.5)** (p. 169). `Dim(X * Y) = Dim X + Dim Y`, for every topological group. -/
theorem display_II_10_5 [TopologicalSpace G] {d d' : Subgroup G → ℕ}
    (hX : HomotopyRep.HasDimensions X d) (hY : HomotopyRep.HasDimensions Y d') :
    HomotopyRep.HasDimensions (PairJoin X Y) (d + d') :=
  hX.join hY

end Join

/-- **Exercise II(10.28).5** (p. 176). For a finite group the join of two homotopy
representations has the G-homotopy type of a homotopy representation, with the sum of the
dimension functions. The statement holds for generalized homotopy representations (conditions
(i)–(iii)), for conditions (i)–(iv), for all six conditions, and for finite complexes. -/
theorem exercise_II_10_28_5 {G X Y : Type u} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
    {d d' : Subgroup G → ℕ} (h : HomotopyRep.Generalized X d)
    (h' : HomotopyRep.Generalized Y d') :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction G Z),
      GHomotopyEquivalent G Z (PairJoin X Y) ∧ HomotopyRep.Generalized Z (d + d') ∧
      (HomotopyRep.Geometric X d → HomotopyRep.Geometric Y d' →
        HomotopyRep.Geometric Z (d + d')) ∧
      (HomotopyRep.Ordinary X d → HomotopyRep.Ordinary Y d' →
        HomotopyRep.Ordinary Z (d + d')) ∧
      (HomotopyRep.FiniteComplex G X → HomotopyRep.FiniteComplex G Y →
        HomotopyRep.FiniteComplex G Z) :=
  h.exists_join h'

/-- **Display II(10.6)** (p. 169). `e_{X*Y,H} = e_{X,H} e_{Y,H}`. -/
theorem display_II_10_6 {G : Type v} [Group G] {X Y : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] {H : Subgroup G} {m n : ℕ} (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) :
    HomotopyRep.orientationBehaviour (PairJoin X Y) H (m + n) =
      HomotopyRep.orientationBehaviour X H m * HomotopyRep.orientationBehaviour Y H n :=
  HomotopyRep.orientationBehaviour_join hX hY

end TomDieck
