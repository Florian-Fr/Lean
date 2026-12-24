module

public import TomDieck.ChapterII.Section10Degrees
public import TomDieck.ChapterII.Section10Joins
public import TomDieck.ChapterIII.Section5Homotopy
public import TopComb.HomotopyRepresentations.Orientations.FixedOrientations
public import TopComb.HomotopyRepresentations.Orientations.SelfMapCongruences
public import TopComb.HomotopyRepresentations.TorusJoins.TorusJoin

/-!
# Chapter II, Section 10. Joins for a torus, orientations of joins, the congruence (10.23)

* (10.5), p. 169, for a torus: the join of two homotopy representations has the homotopy type of a
  homotopy representation, with the consequence for the groups of III(5.15).
* Exercise 2, p. 176: the canonical orientation of a join, its associativity, and (10.6).
* (10.23), p. 175, for the self-maps of an arbitrary homotopy representation of a finite group.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb MulAction HomotopySphere ConeCohomology HomotopyRep

universe u v

/-! ### Joins for a torus -/

section Torus

/-- **Section II.10** (p. 169) for a torus `T`. The join of two homotopy representations has the
`T`-homotopy type of a homotopy representation, whose dimension function is the sum (10.5). The
statement holds for generalized homotopy representations, for conditions (i)–(iv), for all six
conditions, and for finite complexes. -/
theorem display_II_10_5_torus {T X Y : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T]
    [ConnectedSpace T] (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) [TopologicalSpace X]
    [MulAction T X] [TopologicalSpace Y] [MulAction T Y] {d d' : Subgroup T → ℕ}
    (h : Generalized X d) (h' : Generalized Y d') :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction T Z),
      GHomotopyEquivalent T Z (PairJoin X Y) ∧ Generalized Z (d + d') ∧
      (Geometric X d → Geometric Y d' → Geometric Z (d + d')) ∧
      (Ordinary X d → Ordinary Y d' → Ordinary Z (d + d')) ∧
      (FiniteComplex T X → FiniteComplex T Y → FiniteComplex T Z) :=
  h.exists_join_torus hT h'

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- **Display III(5.15)** (p. 217). For a torus the monoid which defines `V(T)` consists of the
types of finite homotopy representations. -/
theorem display_III_5_15_finite_types {a : GHType T} : a ∈ TorusRep.finiteRepTypes T ↔
    ∃ (X : GSpaceCat T) (d : Subgroup T → ℕ), GHType.mk (G := T) X = a ∧ Ordinary X d ∧
      FiniteComplex T X :=
  TorusRep.mem_finiteRepTypes_iff hT

/-- **Display III(5.15)** (p. 217). For a torus the monoid which defines `V^∞(T)` consists of the
types of homotopy representations. -/
theorem display_III_5_15_types {a : GHType T} : a ∈ TorusRep.repTypes T ↔
    ∃ (X : GSpaceCat T) (d : Subgroup T → ℕ), GHType.mk (G := T) X = a ∧ Ordinary X d :=
  TorusRep.mem_repTypes_iff hT

/-- **Display III(5.15)** (p. 217). For a torus the monoid which defines `Ṽ^∞(T)` consists of the
types of generalized homotopy representations. -/
theorem display_III_5_15_generalized_types {a : GHType T} : a ∈ TorusRep.generalizedRepTypes T ↔
    ∃ (X : GSpaceCat T) (d : Subgroup T → ℕ), GHType.mk (G := T) X = a ∧ Generalized X d :=
  TorusRep.mem_generalizedRepTypes_iff hT

end Torus

/-! ### The canonical orientation of a join -/

section Orientation

/-- Standard generators of the groups `H^n(D^n, S^{n-1}; ℤ)`, `n ≥ 0`. The orientations of joins
are normalized by them. -/
abbrev exercise_II_10_28_2_generators : Type u := SphereGenerators.{u}

variable (ι : exercise_II_10_28_2_generators.{u}) {G : Type v} [Group G] {X Y Z : Type u}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z]
  [MulAction G Z] {d d' d'' : Subgroup G → ℕ}

/-- **Section II.10** (p. 169). An orientation of `X`: a generator of
`H^{n(H)+1}(CX^H, X^H; ℤ)` for each subgroup `H`, where `d(H) = n(H) + 1`. -/
abbrev orientation_II_10 (X : Type u) [TopologicalSpace X] [MulAction G X] (d : Subgroup G → ℕ) :=
  FixedOrientation X d

/-- **Exercise II(10.28).2** (p. 176). The canonical orientation of the join of two homotopy
spheres. -/
def exercise_II_10_28_2_sphere {m n : ℕ} (hX : HasIndex X m) (hY : HasIndex Y n)
    (a : ConeOrientation X m) (b : ConeOrientation Y n) : ConeOrientation (PairJoin X Y) (m + n) :=
  a.join ι hX hY b

/-- **Exercise II(10.28).2** (p. 176). The canonical orientation of the join `X * Y` of two
oriented homotopy representations; `G` is an arbitrary group. The generator at `H` is given by the
generators for `X^H` and `Y^H` and by `(X * Y)^H = X^H * Y^H`. -/
def exercise_II_10_28_2 (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H)) (o : orientation_II_10 X d)
    (o' : orientation_II_10 Y d') : orientation_II_10 (PairJoin X Y) (d + d') :=
  o.join ι hX hY o'

variable {ι}

/-- **Exercise II(10.28).2** (p. 176). The canonical orientation is characterized by the following
two properties: degrees are multiplicative under joins of maps, and the homeomorphisms
`S^{m-1} * S^{n-1} ≃ S^{m+n-1}`, `[x, y; t] ↦ (√t x, √(1-t) y)`, have degree one. -/
theorem exercise_II_10_28_2_characterization
    (J : ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (m n : ℕ), HasIndex X m →
      HasIndex Y n → ConeOrientation X m → ConeOrientation Y n →
        ConeOrientation (PairJoin X Y) (m + n)) :
    ((∀ (X Y X' Y' : Type u) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
      [TopologicalSpace Y'] (m n : ℕ) (hX : HasIndex X m) (hY : HasIndex Y n)
      (hX' : HasIndex X' m) (hY' : HasIndex Y' n) (a : ConeOrientation X m)
      (b : ConeOrientation Y n) (a' : ConeOrientation X' m) (b' : ConeOrientation Y' n)
      (f : C(X, X')) (g : C(Y, Y')), coneDegree (J X Y m n hX hY a b) (J X' Y' m n hX' hY' a' b')
        (PairJoin.map f g) = coneDegree a a' f * coneDegree b b' g) ∧
      ∀ m n, coneDegree (J _ _ m n (hasIndex_uSphere m) (hasIndex_uSphere n) (ι m) (ι n))
        (ι (m + n)) ⟨uSphereJoin m n, Homeomorph.continuous _⟩ = 1) ↔
    ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (m n : ℕ) (hX : HasIndex X m)
      (hY : HasIndex Y n) (a : ConeOrientation X m) (b : ConeOrientation Y n),
      J X Y m n hX hY a b = exercise_II_10_28_2_sphere ι hX hY a b := by
  constructor
  · rintro ⟨h₁, h₂⟩ X Y _ _ m n hX hY a b
    exact ConeOrientation.join_unique J h₁ h₂ hX hY a b
  · intro h
    constructor
    · intro X Y X' Y' _ _ _ _ m n hX hY hX' hY' a b a' b' f g
      rw [h, h]
      exact coneDegree_join hX hY hX' hY' a b a' b' f g
    · intro m n
      rw [h]
      exact coneDegree_uSphereJoin m n

/-- **Exercise II(10.28).2** (p. 176). The canonical orientation of a join is associative: the
homeomorphism `(X * Y) * Z ≃ X * (Y * Z)` has degree one on the fixed sets of all subgroups `H`. The
numbers `(d(H) + d'(H)) + d''(H)` and `d(H) + (d'(H) + d''(H))` are identified. -/
theorem exercise_II_10_28_2_assoc (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H))
    (hZ : ∀ H : Subgroup G, HasIndex (fixedPoints H Z) (d'' H)) (o : orientation_II_10 X d)
    (o' : orientation_II_10 Y d') (o'' : orientation_II_10 Z d'') (H : Subgroup G) :
    coneDegree ((exercise_II_10_28_2 ι (fun H => hasIndex_fixed_join (hX H) (hY H)) hZ
        (exercise_II_10_28_2 ι hX hY o o') o'' H).cast (add_assoc (d H) (d' H) (d'' H)))
      (exercise_II_10_28_2 ι hX (fun H => hasIndex_fixed_join (hY H) (hZ H)) o
        (exercise_II_10_28_2 ι hY hZ o' o'') H) (assocFixed X Y Z H) = 1 :=
  FixedOrientation.coneDegree_join_assoc hX hY hZ o o' o'' H

/-- **Exercise II(10.28).2** (p. 176), verification of (10.6). The translation by `w ∈ WH`
multiplies the canonical generator for `X * Y` at `H` by `e_{X,H}(w) e_{Y,H}(w)`. The equality of
the orientation behaviours is `display_II_10_6`. -/
theorem exercise_II_10_28_2_behaviour [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H)) (o : orientation_II_10 X d)
    (o' : orientation_II_10 Y d') (H : Subgroup G) (w : NormalizerQuotient H) :
    pull (weylTranslate (PairJoin X Y) H w) (d H + d' H)
        ((exercise_II_10_28_2 ι hX hY o o' H).symm 1) =
      ((orientationBehaviour X H (d H) w : ℤ) * (orientationBehaviour Y H (d' H) w : ℤ)) •
        (exercise_II_10_28_2 ι hX hY o o' H).symm 1 :=
  FixedOrientation.pull_join hX hY o o' H w

end Orientation

section Coherent

variable (ι : exercise_II_10_28_2_generators.{0}) {G X Y X' Y' : Type} [Group G] [Finite G]
  [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace X'] [MulAction G X'] [TopologicalSpace Y']
  [MulAction G Y'] {d d' : Subgroup G → ℕ}

/-- **Exercise II(10.28).2** (p. 176), for the orientations of p. 172, which are compatible with the
inclusions of fixed sets, and finite `G`: the canonical orientation of the join is of the same
kind. -/
def exercise_II_10_28_2_compatible (hX : Geometric X d) (hY : Geometric Y d')
    (o : RepOrientation X d) (o' : RepOrientation Y d') : RepOrientation (PairJoin X Y) (d + d') :=
  o.join ι hX hY o'

variable {ι}

/-- The degree function (p. 173) of the join of two `G`-maps is the product of their degree
functions, for the canonical orientations of the joins. -/
theorem exercise_II_10_28_2_degree (hX : Geometric X d) (hY : Geometric Y d')
    (hX' : Geometric X' d) (hY' : Geometric Y' d') (o : RepOrientation X d)
    (o' : RepOrientation Y d') (q : RepOrientation X' d) (q' : RepOrientation Y' d')
    (f : GMap G X X') (g : GMap G Y Y') (H : Subgroup G) :
    degreeFunction (exercise_II_10_28_2_compatible ι hX hY o o')
        (exercise_II_10_28_2_compatible ι hX' hY' q q') (PairJoin.gmap f g) H =
      degreeFunction o q f H * degreeFunction o' q' g H :=
  degreeFunction_gmap hX hY hX' hY' o o' q q' f g H

/-- The canonical orientations of joins of coherently oriented homotopy representations (10.15) are
coherent. -/
theorem exercise_II_10_28_2_coherent (hX : Geometric X d) (hY : Geometric Y d')
    (hX' : Geometric X' d) (hY' : Geometric Y' d') [ContinuousConstSMul G X]
    [ContinuousConstSMul G Y] [ContinuousConstSMul G X'] [ContinuousConstSMul G Y']
    {o : RepOrientation X d} {o' : RepOrientation Y d'} {q : RepOrientation X' d}
    {q' : RepOrientation Y' d'} (h : definition_II_10_15 o q) (h' : definition_II_10_15 o' q') :
    definition_II_10_15 (exercise_II_10_28_2_compatible ι hX hY o o')
      (exercise_II_10_28_2_compatible ι hX' hY' q q') :=
  Coherent.join hX hY hX' hY' h h'

end Coherent

/-! ### The congruence (10.23) -/

section Congruence

variable {G Y : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-- **Display II(10.23)** (p. 175), for every homotopy representation `Y` of a finite group and
every subgroup `K`. There are integers `a(H, K)`, independent of `u`, such that
`d(u^K) ≡ c + ∑ a(H, K) d(u^H) mod |WK|` for all `G`-maps `u : Y → Y`, the sum over the classes
`(H)` of isotropy groups of `Y` with `(H) > (K)`. The constant `c` collects the groups `H` with
`Y^H = ∅`, for which `d(u^H) = 1`; it is zero if there are none. -/
theorem display_II_10_23_general [Fintype (OrbitType G)] (hY : Geometric Y d)
    (o : RepOrientation Y d) (K : Subgroup G) :
    ∃ (a : OrbitType G → ℤ) (c : ℤ),
      (∀ H, a H ≠ 0 → OrbitType.mk K < H ∧ H.out ∈ isotropyTypes G Y) ∧
      ((∀ H, d H ≠ 0) → c = 0) ∧
      ∀ u : GMap G Y Y, degreeFunction o o u K ≡
        c + ∑ H : OrbitType G, a H * degreeFunction o o u H.out
          [ZMOD Nat.card (NormalizerQuotient K)] := by
  obtain ⟨a, c, h₁, h₂, h₃⟩ := exists_selfDegree_modEq hY K
  refine ⟨a, c, h₁, h₂, fun u => ?_⟩
  simp only [degreeFunction_self (fixed_index hY)]
  exact h₃ u

/-- **Display II(10.23)** (p. 175) with explicit coefficients. The sum runs over all classes
`(H) > (K)` of subgroups, and `-a(H, K)` is the number of `w ∈ WK` for which the group generated by
`K` and `w` is conjugate to `H`. -/
theorem display_II_10_23_explicit [Fintype (OrbitType G)] (hY : Geometric Y d)
    (o : RepOrientation Y d) (K : Subgroup G) (u : GMap G Y Y) :
    degreeFunction o o u K ≡
      ∑ H : OrbitType G, selfMapCoeff K H * degreeFunction o o u H.out
        [ZMOD Nat.card (NormalizerQuotient K)] := by
  simp only [degreeFunction_self (fixed_index hY)]
  exact selfDegree_modEq hY K u

/-- **Consequence of (10.23)** (p. 175), for every homotopy representation `Y` of a finite group. If
`d(u^H) ≡ 1 mod |WK|` for all isotropy groups `H` with `(H) > (K)`, then
`d(u^K) ≡ 1 mod |WK|`. -/
theorem display_II_10_23_general_one (hY : Geometric Y d) (o : RepOrientation Y d)
    (K : Subgroup G) (u : GMap G Y Y)
    (hu : ∀ H ∈ isotropyTypes G Y, OrbitType.mk K < OrbitType.mk H →
      degreeFunction o o u H ≡ 1 [ZMOD Nat.card (NormalizerQuotient K)]) :
    degreeFunction o o u K ≡ 1 [ZMOD Nat.card (NormalizerQuotient K)] := by
  simp only [degreeFunction_self (fixed_index hY)] at hu ⊢
  exact selfDegree_modEq_one hY K u hu

end Congruence

end TomDieck
