module

public import TomDieck.ChapterII.Section4Congruences
public import TomDieck.ChapterII.Section4DegreeCongruences
public import TomDieck.ChapterII.Section4Stabilization
public import TopComb.GCW.HopfTheoremLie.DegreeCongruences
public import TopComb.GCW.HopfTheoremLie.FiniteGroups
public import TopComb.GCW.HopfTheoremLie.WeylHomotopies

/-!
# Chapter II, Section 4: the equivariant Hopf theorem for compact Lie groups

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 122–132, for a compact Lie group `G`. The
statements for finite `G` are in `Section4Hopf.lean`, `Section4Sequences.lean`,
`Section4Congruences.lean` and `Section4DegreeCongruences.lean`; the statements here have the suffix
`_lie`. A compact Lie group is a compact topological group `G` with
`TopologicalGroup.IsFiniteDimRealLieGroup G`.

**The primary obstruction (4.1)–(4.3).** For finite `WH` (equivalently, `WH` is discrete) the pair
`(X^H, X^{>H})` is a relative `WH`-complex with free cells, and the obstruction (4.2) is defined as
for finite groups (`TomDieck.primaryObstructionLie`). For infinite `WH` the cells have dimension
less than `n(H)`, so that there is no obstruction (`TomDieck.display_II_4_3_lie`).

**The assumptions (4.10)** are `TopComb.LieHopfAssumptions G X Y n`.

* `Iso(X)` and `φ(G, X, Y)` are sets of subgroups, `TopComb.isotropyTypes` and
  `TopComb.weylSupport`; they contain all groups of a conjugacy class. The set
  `TopComb.degreeSupport` consists of the groups `K` in `φ(G, X, Y)` with `n(K) > 0`.
* The topological dimension of `X^K` (the covering dimension) is at most `n(K)`.
* The space `Y^K` is nonempty and `(n(K) - 1)`-connected for `K` in `Iso(X)`.
* The conditions on `P(K)`, `M(K)` and `Q(K)` are stated for `n(K) > 0`. For `n(K) = 0` no condition
  besides `Y^K ≠ ∅` is needed.

**The degrees** `d(f^K)` are a function `TopComb.HopfOrientationOn.degree` on
`TopComb.degreeSupport`. If the orientations are constant on conjugacy classes, they are a function
on the set of the classes (`TopComb.HopfOrientationOn.degreeFunction`).

**The dimension of `X^{>K}`.** The empty set has dimension `-1`. So `dim X^{>K} < n(K)` is
`HasCoveringDimLT (fixedAbove K X) (n K)`, and `1 + dim X^{>K} < n(K)` is `n(K) > 0` together with
`HasCoveringDimLT (fixedAbove K X) (n K - 1)`.

**Suspensions, (4.15)–(4.20).** The products over the classes `(H)` in `φ(G, X, Y)` are products
over a set `R` of representatives (`TopComb.ConjRepresentatives`), which is in bijection with the
set of the classes. The hypotheses (i)–(vii) of (4.19) are `TopComb.LieCongruenceAssumptions`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TomDieck

open TopComb RelGCWComplex Fundamental

attribute [local instance 2000] ModuleCat.instLinear

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y]

/-! ### The primary obstruction, (4.1)–(4.3) -/

section Obstruction

variable [T2Space G] [FiniteFixedOrbits G] (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅)
  {H : Subgroup G} (hH : IsClosed (H : Set G)) {m : ℕ}

/-- The relative `WH`-complex `(X^H, X^{>H})` for a closed subgroup `H` of a compact Lie group. Here
`X^{>H}` is written as the set of the points of `X^H` whose isotropy group is larger than a
conjugate of `H` (see `base_weylComplex_lie`). -/
def weylComplexLie : RelGCWComplex.{0, 0} (NormalizerQuotient H)
    (univ : Set (MulAction.fixedPoints H X))
      ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H)) :=
  (K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).closedWeylRel hH

omit [T2Space X] [T2Space G] [FiniteFixedOrbits G] [ContinuousSMul G X] [TopologicalSpace X] in
include hH in
/-- The base of `weylComplexLie` is `X^{>H}`. -/
theorem base_weylComplex_lie :
    ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X)) =
      {x : MulAction.fixedPoints H X | MulAction.stabilizer G (x : X) ≠ H} := by
  have h := isotropyIn_aboveFamily_inter (X := X) hH
  ext x
  exact ⟨fun hx ↦ (h.le ⟨hx, x.2⟩).2, fun hx ↦ (h.ge ⟨x.2, hx⟩).1⟩

omit [TopologicalSpace X] [T2Space X] [ContinuousSMul G X] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] in
/-- The cells of `(X^H, X^{>H})` are free `WH`-cells. -/
theorem free_weylComplex_lie (x : MulAction.fixedPoints H X)
    (_ : x ∈ (univ : Set (MulAction.fixedPoints H X)))
    (hx : x ∉ ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X))) :
    MulAction.stabilizer (NormalizerQuotient H) x = ⊥ :=
  weyl_stabilizer_eq_bot (fun _ ↦ mem_aboveFamily_of_lt) x hx

/-- **The condition (4.1)** (p. 123): `Y^H` is `n`-simple and `(n - 1)`-connected, `n = m + 1 ≥ 1`.
For `n ≥ 2` such a space is `n`-simple; for `n = 1` the condition says that the fundamental group is
commutative. The spaces with these properties are targets for the obstruction theory in degree `n`
with the coefficients `Hₙ(Y^H; ℤ) ≅ πₙ(Y^H)`. -/
theorem display_II_4_1_lie {V : Type} [TopologicalSpace V] [Nonempty V]
    (hV : ∀ k < m + 1, ∀ v : V, Subsingleton (HomotopyGroup (Fin k) V v))
    (hc : m = 0 → ∀ (v : V) (a b : FundamentalGroup V v), a * b = b * a) :
    HurewiczTarget V (m + 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain _ | m := m
  · have : PathConnectedSpace V :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero v).2 (hV 0 (by omega) v)
    exact .one (hc rfl)
  · exact .of_connected hV

section FiniteWeyl

omit [T2Space G] [FiniteFixedOrbits G] in
include hH in
/-- The group `WH` is finite if and only if it is discrete. In the following statements the
assumption that `WH` is finite is given in the second form. -/
theorem finite_iff_discreteTopology_lie :
    Finite (NormalizerQuotient H) ↔ DiscreteTopology (NormalizerQuotient H) := by
  refine ⟨fun _ ↦ discreteTopology_normalizerQuotient hH, fun _ ↦ ?_⟩
  have : CompactSpace (Subgroup.normalizer (H : Set G)) :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_normalizer hH).isCompact
  have : CompactSpace (NormalizerQuotient H) :=
    inferInstanceAs (CompactSpace (_ ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G))))
  exact finite_of_compact_of_discrete

variable [DiscreteTopology (NormalizerQuotient H)]

/-- The constant homotopy on `X^{>H}` between maps `f^H` and `h^H` which agree there. -/
def baseConstantLie (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    ((weylComplexLie K hH).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H)
        (m + 1)).baseMap.Homotopy
      ((weylComplexLie K hH).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H)
        (m + 1)).baseMap where
  toFun p := f.fixed H p.2.1
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (hfh x.1 x.1.2 ((base_weylComplex_lie hH).le x.2))

variable [Nonempty (MulAction.fixedPoints H Y)]
  (hY : HurewiczTarget (MulAction.fixedPoints H Y) (m + 1)) (f h : GMap G X Y)
  (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x)

omit [DiscreteTopology (NormalizerQuotient H)] in
include hY hfh in
theorem exists_belowHomotopy_weylComplex_lie :
    ∃ k : ((weylComplexLie K hH).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H)
        (m + 1)).BelowHomotopy
        ((weylComplexLie K hH).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H) (m + 1)),
      ∀ t x, k.atBase t x = f.fixed H x.1 :=
  (weylComplexLie K hH).exists_belowHomotopy free_weylComplex_lie hY.connected _ _
    (baseConstantLie K hH f h hfh) fun w _ x ↦ fixedPointsMap_smul f.1 f.2 H w x.1

/-- **The primary obstruction (4.2)** (p. 123)
`γ(f^H, h^H) ∈ 𝔥ⁿ_{WH}(X^H, X^{>H}; πₙ(Y^H))`, `n = n(H) = m + 1 ≥ 1`, for a closed subgroup `H`
with finite `WH` of a compact Lie group and for `G`-maps `f`, `h` which agree on `X^{>H}`. -/
def primaryObstructionLie :
    (weylComplexLie K hH).cellularCohomology ℤ
      (homologyRep (NormalizerQuotient H) ℤ (MulAction.fixedPoints H Y) (m + 1)) (m + 1) :=
  (exists_belowHomotopy_weylComplex_lie K hH hY f h hfh).choose.gammaExtended
    ((weylComplexLie K hH).ofWhole_extendable _ (fixedPointsMap_smul f.1 f.2 H) _)
    ((weylComplexLie K hH).ofWhole_extendable _ (fixedPointsMap_smul h.1 h.2 H) _)

/-- Every homotopy on the skeleton of dimension `n - 1` which is constant on `X^{>H}` computes the
primary obstruction (4.2). -/
theorem primaryObstruction_eq_lie
    (k : ((weylComplexLie K hH).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H)
        (m + 1)).BelowHomotopy
        ((weylComplexLie K hH).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H) (m + 1)))
    (hk : ∀ t x, k.atBase t x = f.fixed H x.1) :
    primaryObstructionLie K hH hY f h hfh = k.gammaExtended
      ((weylComplexLie K hH).ofWhole_extendable _ (fixedPointsMap_smul f.1 f.2 H) _)
      ((weylComplexLie K hH).ofWhole_extendable _ (fixedPointsMap_smul h.1 h.2 H) _) :=
  hY.gammaExtended_eq_of_eqOnBase free_weylComplex_lie _ k _ _ fun t x ↦
    ((exists_belowHomotopy_weylComplex_lie K hH hY f h hfh).choose_spec t x).trans (hk t x).symm

/-- **Displays (4.1)–(4.3)** (p. 123) for a compact Lie group `G`, a closed subgroup `H` with finite
`WH` and `n = n(H) = m + 1 ≥ 1`. If the dimension of `X^H` is at most `n`, the primary obstruction
(4.2) is the only obstruction against a `WH`-homotopy between `f^H` and `h^H` relative to
`X^{>H}`. -/
theorem display_II_4_2_lie (hX : HasCoveringDimLE (MulAction.fixedPoints H X) (m + 1)) :
    primaryObstructionLie K hH hY f h hfh = 0 ↔
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
        ∀ t (x : MulAction.fixedPoints H X), MulAction.stabilizer G (x : X) ≠ H →
          F (t, x) = f.fixed H x := by
  have hd : univ ⊆ (weylComplexLie K hH).skeletonLT (m + 2) :=
    (K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).univ_subset_closedWeylRel hH
      (((K.fixedPoints_subset_of_hasCoveringDimLE hX).trans (empty_union _).le).trans
        subset_union_right)
  have hk := (exists_belowHomotopy_weylComplex_lie K hH hY f h hfh).choose_spec
  refine (hY.gammaExtended_zero_iff free_weylComplex_lie _ _ _).trans ?_
  constructor
  · rintro ⟨F, hF, hFb⟩
    let j : C(I × MulAction.fixedPoints H X, I × (weylComplexLie K hH).skeletonLT (m + 2)) :=
      ⟨fun p ↦ (p.1, ⟨p.2, hd (mem_univ _)⟩), by fun_prop⟩
    refine ⟨F.toContinuousMap.comp j, fun w t x ↦ hF w t ⟨x, hd (mem_univ _)⟩, fun x ↦ ?_,
      fun x ↦ ?_, fun t x hx ↦ (hFb t ⟨x, (base_weylComplex_lie hH).ge hx⟩).trans
        (hk t ⟨x, (base_weylComplex_lie hH).ge hx⟩)⟩
    · exact F.map_zero_left _
    · exact F.map_one_left _
  · rintro ⟨F, hF, hF0, hF1, hFb⟩
    exact ⟨⟨F.comp ⟨fun p ↦ (p.1, p.2.1), by fun_prop⟩, fun x ↦ hF0 x.1, fun x ↦ hF1 x.1⟩,
      fun w t x ↦ hF w t x.1,
      fun t x ↦ (hFb t x.1 ((base_weylComplex_lie hH).le x.2)).trans (hk t x).symm⟩

end FiniteWeyl

end Obstruction

/-- **Displays (4.1)–(4.3) for infinite `WH`** (pp. 123, 127). Let `G` be a compact Lie group, `H` a
closed subgroup with infinite `WH`, `dim X^H ≤ n` and `Y^H` nonempty and `(n - 1)`-connected. If
the `G`-maps `f`, `h` agree on `X^{>H}`, then `f^H` and `h^H` are `WH`-homotopic relative to
`X^{>H}`. -/
theorem display_II_4_3_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hW : Infinite (NormalizerQuotient H)) {n : ℕ}
    (hX : HasCoveringDimLE (MulAction.fixedPoints H X) n)
    (hne : Nonempty (MulAction.fixedPoints H Y))
    (hY : ∀ k < n, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)) (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
      ∀ t (x : MulAction.fixedPoints H X), MulAction.stabilizer G (x : X) ≠ H →
        F (t, x) = f.fixed H x := by
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_weylHomotopy_of_infinite hG K hH hW hX hne hY f h
    fun x hx ↦ hfh x hx.1 hx.2
  exact ⟨F, h1, h2, h3, fun t x hx ↦ h4 t x ⟨x.2, hx⟩⟩

/-- **The dimension of the cells for infinite `WH`** (p. 127). The dimension `k` of a cell of type
`G/H` satisfies `k + dim WH ≤ dim X^H`; so `k < dim X^H` if `WH` is infinite. -/
theorem unnumbered_II_4_p127_cells_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} (hX : HasCoveringDimLE (MulAction.fixedPoints H X) n) {k : ℕ} {j : K.cell k} {x : X}
    (hx : x ∈ K.openCell k j) (hxH : MulAction.stabilizer G x = H) :
    (∀ d, IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → k + d ≤ n) ∧
      (Infinite (NormalizerQuotient H) → k < n) := by
  have h1 (d : ℕ) (hd : IsLocallyEuclideanAt (1 : NormalizerQuotient H) d) : k + d ≤ n :=
    K.add_le_of_hasCoveringDimLE hx hxH hd hX
  refine ⟨h1, fun hW ↦ ?_⟩
  obtain ⟨d, h0, hd⟩ := exists_isLocallyEuclideanAt_normalizerQuotient hG hH hW
  have := h1 d hd
  omega

/-! ### The assumptions (4.10) and Theorem (4.11) -/

section Hopf

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {n : Subgroup G → ℕ}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- **(4.10)(iii), last statement** (p. 125), for a compact Lie group: `Q(K) = Hⁿ(Y^K; ℤ) ≅ ℤ` for
`K` in `φ(G, X, Y)` and `n = n(K) ≥ 1`. In particular orientations of `X` and `Y` exist. -/
theorem assumption_II_4_10_iii_lie [IsTopologicalGroup G]
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (A : CellHopfAssumptions K Y n) :
    (∀ H ∈ degreeSupport X Y n,
      Nonempty (CohomologyOrientation (MulAction.fixedPoints H Y) (n H))) ∧
      Nonempty (HopfOrientationOn (degreeSupport X Y n) X Y n) :=
  ⟨fun _ hH ↦ A.nonempty_target hH, A.nonempty_orientation⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [ContinuousSMul G X]
  [ContinuousSMul G Y] in
/-- **The degrees** (p. 126): `(f^K)^* z(K, Y) = d(f^K) z(K, X)`, for `K` in `φ(G, X, Y)`. -/
theorem degree_II_4_10_lie (O : HopfOrientationOn (degreeSupport X Y n) X Y n) (f : GMap G X Y)
    (H : degreeSupport X Y n) :
    integralPullback (f.fixed H) (n H) (O.target H H.2).generator =
      O.degree f H • (O.source H H.2).generator :=
  O.degree_spec f H

omit [CompactSpace G] [T2Space X] in
/-- **Orientations and conjugation** (p. 126) for a compact Lie group. If `n(K)` depends only on the
conjugacy class of `K`, the orientations can be chosen such that `d(f^K) = d(f^L)` for `(K) = (L)`.
Then the degrees are a function on the set of the conjugacy classes `(K)` in `φ(G, X, Y)`, which
depends only on the `G`-homotopy class of `f`. -/
theorem orientation_II_4_10_lie (O : HopfOrientationOn (degreeSupport X Y n) X Y n)
    (hn : ∀ g H, n (mapConjSubgroup g H) = n H) :
    ∃ O' : HopfOrientationOn (degreeSupport X Y n) X Y n,
      (∀ (g : G) (H L : degreeSupport X Y n), mapConjSubgroup g H = L →
        ∀ f : GMap G X Y, O'.degree f L = O'.degree f H) ∧
      (∀ (f : GMap G X Y) (H : SubgroupSpace G) (hH : H.toSubgroup ∈ degreeSupport X Y n),
        O'.degreeFunction f ⟨_, mk_mem_subgroupClasses hH⟩ = O'.degree f ⟨_, hH⟩) ∧
      ∀ f₀ f₁ : GMap G X Y, IsGHomotopic G f₀.1 f₁.1 →
        O'.degreeFunction f₀ = O'.degreeFunction f₁ := by
  obtain ⟨O', hO⟩ := O.exists_isInvariant (fun g _ hH ↦ conj_mem_degreeSupport hn g hH)
    fun g H _ ↦ hn g H
  exact ⟨O', hO, fun f _ hH ↦ O'.degreeFunction_mk hO f hH,
    fun _ _ h ↦ O'.degreeFunction_eq_of_isGHomotopic h⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (A : LieHopfAssumptions G X Y n)
  (O : HopfOrientationOn (degreeSupport X Y n) X Y n)

include hG K A in
/-- **Theorem (4.11)(i)** (p. 126) for a compact Lie group `G`. If the `G`-complex `X` and `Y`
satisfy (4.10), the set `[X, Y]_G` is not empty. -/
theorem theorem_II_4_11_i_lie : Nonempty (GHomotopySet G X Y) :=
  (A.cellular hG K).nonempty_gHomotopySet

include hG K A in
/-- **Theorem (4.11)(ii)** (p. 126) for a compact Lie group `G`. Let `f : X → Y` be a `G`-map and
`K` in `φ(G, X, Y)` with `n(K) > 0` and `dim X^{>K} < n(K)`. If `d ≡ d(f^K)` modulo `|WK|`, there is
a `G`-map `h : X → Y` such that `d(h^K) = d` and `h | X^{>K} = f | X^{>K}`. -/
theorem theorem_II_4_11_ii_lie (H : degreeSupport X Y n)
    (hdim : HasCoveringDimLT (fixedAbove H.1 X) (n H)) (f : GMap G X Y) (d : ℤ)
    (hd : d ≡ O.degree f H [ZMOD Nat.card (NormalizerQuotient H.1)]) :
    ∃ h : GMap G X Y, O.degree h H = d ∧ ∀ x ∈ fixedAbove H.1 X, h.1 x = f.1 x :=
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  (A.cellular hG K).exists_degree_eq O H
    ((K.fixedAbove_subset_skeletonLT hdim).trans (empty_union _).le) f hd

include hG K A in
/-- **Theorem (4.11)(iii)** (p. 126) for a compact Lie group `G`. Let `K` be in `φ(G, X, Y)` with
`n(K) > 0`. If the restrictions of the `G`-maps `f₀` and `f₁` to `X^{>K}` are homotopic as `WK`-maps
`X^{>K} → Y^K`, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. The homotopy is given as a function on
`I × X^K` which is continuous on `I × X^{>K}`. The condition `dim X^{>K} < n(K)` is not needed. -/
theorem theorem_II_4_11_iii_lie (H : degreeSupport X Y n) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H.1 X)))
    (hW : ∀ (w : NormalizerQuotient H.1) t, ∀ x : MulAction.fixedPoints H.1 X,
      (x : X) ∈ fixedAbove H.1 X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X →
      h (0, x) = f₀.fixed H.1 x)
    (h1 : ∀ x : MulAction.fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X →
      h (1, x) = f₁.fixed H.1 x) :
    O.degree f₀ H ≡ O.degree f₁ H [ZMOD Nat.card (NormalizerQuotient H.1)] :=
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  (A.cellular hG K).degree_modEq O H f₀ f₁ h hc hW h0 h1

include hG K A in
/-- **Theorem (4.11)(iv)** (p. 126) for a compact Lie group `G`. Suppose that
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`. Two `G`-maps `f₀, f₁ : X → Y` are
`G`-homotopic if and only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. -/
theorem theorem_II_4_11_iv_lie (hdim : ∀ H ∈ weylSupport X Y n,
      0 < n H ∧ HasCoveringDimLT (fixedAbove H X) (n H - 1)) (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ H : degreeSupport X Y n, O.degree f₀ H = O.degree f₁ H :=
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  ((A.cellular hG K).isGHomotopic_iff O A.finite_orbitTypes (fun H hH ↦ ⟨(hdim H hH).1,
    (K.fixedAbove_subset_skeletonLT (hdim H hH).2).trans (empty_union _).le⟩) f₀ f₁).trans
      funext_iff

include hG K A in
/-- **Remark (i) after (4.11)** (p. 126) for a compact Lie group `G`. If `φ(G, X, Y)` is empty, all
`G`-maps `X → Y` are `G`-homotopic. -/
theorem remark_II_4_11_i_lie (he : weylSupport X Y n = ∅) (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 :=
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  (A.cellular hG K).isGHomotopic_of_weylSupport_eq_empty A.finite_orbitTypes he f₀ f₁

end Hopf

omit [IsTopologicalGroup G] in
/-- **Remark (ii) after (4.11)** (p. 126). Let `H ⊆ K` be closed subgroups of a compact Lie group.
If `WH` is finite, then `WK` is finite. -/
theorem remark_II_4_11_ii_lie [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H K : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (hHK : H ≤ K)
    (hW : Finite (NormalizerQuotient H)) : Finite (NormalizerQuotient K) :=
  finite_normalizerQuotient_of_map_conj_le hG hH hK hW (g := 1)
    ((mapConjSubgroup_one H).le.trans hHK)

section Comparison

variable [Finite G] [DiscreteTopology G] {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅}
  {n : Subgroup G → ℕ}

omit [CompactSpace G] in
/-- **Comparison of the assumptions (4.10)** for a finite group `G`. The set `φ(G, X, Y)` is the one
of the statements for finite groups. The assumptions with the topological dimension imply those for
finite groups, and these imply the cellular form of the assumptions for compact Lie groups. -/
theorem comparison_II_4_10_lie :
    weylSupport X Y n = hopfSupport X Y n ∧
      (LieHopfAssumptions G X Y n → HopfAssumptions K Y n) ∧
      (HopfAssumptions K Y n → CellHopfAssumptions K Y n) :=
  ⟨weylSupport_eq_hopfSupport, fun A ↦ A.hopfAssumptions K, fun A ↦ A.cellular⟩

omit [CompactSpace G] [IsTopologicalGroup G] in
/-- **Comparison of (4.11)** for a finite group `G`: the parts (ii) and (iv) under the assumptions
for finite groups, for all `n(K) ≥ 1`, as special cases of the theorem for compact Lie groups. -/
theorem comparison_II_4_11_lie (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n) :
    (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
      fixedAbove H X ⊆ K.skeletonLT (n H) → ∀ (f : GMap G X Y) (d : ℤ),
      d ≡ O.degree hH h0 f [ZMOD Nat.card (NormalizerQuotient H)] →
      ∃ h : GMap G X Y, O.degree hH h0 h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x) ∧
    ∀ (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
      (f₀ f₁ : GMap G X Y), IsGHomotopic G f₀.1 f₁.1 ↔
        ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
          O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ :=
  ⟨fun _ hH h0 hdim f _ hd ↦ A.exists_degree_eq_of_cellular O hH h0 hdim f hd,
    fun hdim f₀ f₁ ↦ A.isGHomotopic_iff_of_cellular O hdim f₀ f₁⟩

end Comparison

/-! ### Suspensions, (4.15)–(4.20) -/

section Suspension

variable {A : Type} [MulAction G A] [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {y₀ : Y} {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

omit [T2Space A] in
/-- **Lemma (4.15)** (p. 129) for a compact Lie group: if `Y^G` is simply connected, the forgetful
map `[ΣA, Y]⁰_G → [ΣA, Y]_G` is bijective. -/
theorem lemma_II_4_15_lie (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀})
    (hy : y₀ ∈ MulAction.fixedPoints G Y) [SimplyConnectedSpace (MulAction.fixedPoints G Y)] :
    Function.Bijective (PointedGHomotopySet.forget :
      PointedGHomotopySet G (GSuspension.pt ha) y₀ → GHomotopySet G (GSuspension ha) Y) :=
  lemma_II_4_15 ha K hy

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}) (P : LieHopfAssumptions G (GSuspension ha) Y n)
  (O : HopfOrientationOn (degreeSupport (GSuspension ha) Y n) (GSuspension ha) Y n)
  (hn : ∀ (g : G), ∀ H ∈ degreeSupport (GSuspension ha) Y n, n (mapConjSubgroup g H) = n H)
  (hdim : ∀ H ∈ weylSupport (GSuspension ha) Y n,
    0 < n H ∧ HasCoveringDimLT (fixedAbove H (GSuspension ha)) (n H - 1))
  (hy : y₀ ∈ MulAction.fixedPoints G Y) (hY : SimplyConnectedSpace (MulAction.fixedPoints G Y))
  (hR : ConjRepresentatives (degreeSupport (GSuspension ha) Y n) R)

/-- **(4.16)** (p. 130) for a compact Lie group `G`. Let `X = ΣA` and `Y` satisfy (4.10),
`1 + dim X^{>H} < n(H)` for `(H)` in `φ(G, X, Y)`, and let `Y^G` be simply connected. The degrees
`f ↦ (d(f^H))` define an injective homomorphism `φ : [ΣA, Y]⁰_G → ∏_{(H)} ℤ`, the product over the
conjugacy classes in `φ(G, X, Y)`. There are finitely many such classes. -/
theorem display_II_4_16_lie :
    have := hG.t2Space
    have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
    letI S := P.suspensionHopf hG K O hn hdim hy hY hR
    letI := S.addCommGroup
    Finite R ∧ (∀ f f' : PointedGMap G (GSuspension.pt ha) y₀,
      PointedGHomotopySet.mk G (GSuspension.add ha f f') = .mk G f + .mk G f') ∧
    Function.Injective S.degreeHom ∧
      ∀ (f : PointedGMap G (GSuspension.pt ha) y₀) (H : R),
        S.degreeHom (.mk G f) H = O.degree f.toGMap ⟨H, hR.subset H.2⟩ := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  let S := P.suspensionHopf hG K O hn hdim hy hY hR
  exact ⟨S.finite_representatives, fun _ _ ↦ rfl, S.classDegree_injective, fun _ _ ↦ rfl⟩

/-- **Proposition (4.18)** (p. 130) for a compact Lie group `G`. The cokernel of `φ` in (4.16) has
order `∏ |WH|`, the product over the conjugacy classes in `φ(G, ΣA, Y)`. -/
theorem proposition_II_4_18_lie [Fintype R] :
    have := hG.t2Space
    have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
    letI S := P.suspensionHopf hG K O hn hdim hy hY hR
    letI := S.addCommGroup
    Nat.card ((R → ℤ) ⧸ S.degreeHom.range) = ∏ H : R, Nat.card (NormalizerQuotient H.1) := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  let S := P.suspensionHopf hG K O hn hdim hy hY hR
  let := S.addCommGroup
  change Nat.card ((R → ℤ) ⧸ S.degreeHom.range) = _
  rw [S.range_degreeHom]
  exact S.index_degreeSubgroup

variable (Q : LieCongruenceAssumptions ha y₀ n)

omit [T2Space A] in
include Q in
/-- **The set `φ(G, X)`** (p. 131). Under the hypotheses of (4.19) the set `φ(G, X, Y)` consists of
the isotropy groups `H` of `X` with finite `WH`. -/
theorem support_II_4_19_lie [T2Space A] : degreeSupport (GSuspension ha) Y n =
    {H | H ∈ isotropyTypes G (GSuspension ha) ∧ Finite (NormalizerQuotient H)} :=
  Q.degreeSupport_eq

variable [Fintype R]

/-- **Theorem (4.19)(i)** (p. 131) for a compact Lie group `G`. There are integers `a(H, K)` for
`(H) ≤ (K)` in `φ(G, X)`, with `a(H, H) = 1`, such that a function `z` in `C(G, X)` is contained in
the image of `φ : [X, Y]⁰_G → C(G, X)` if and only if the congruences (4.20, H) hold for all `(H)`
in `φ(G, X)`. -/
theorem theorem_II_4_19_i_lie :
    have := hG.t2Space
    have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
    letI := (Q.suspensionHopf K hG O hR).addCommGroup
    ∃ a : R → R → ℤ, (∀ H, a H H = 1) ∧
      (∀ H L, a H L ≠ 0 → ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) ∧
      ∀ z, z ∈ (Q.suspensionHopf K hG O hR).degreeHom.range ↔ ∀ H, display_II_4_20 a z H := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have h := Q.exists_congruences K hG O hR
  rw [← CellSuspensionHopf.range_degreeHom] at h
  exact h

/-- **Theorem (4.19)(ii)** (p. 131) for a compact Lie group `G`. The image of `φ` has a `ℤ`-basis
`e(H)`, `(H)` in `φ(G, X)`, with `e(H)(K) ≡ 0 mod |WH|` for all `(K)`, with `e(H)(K) = 0` unless
`(K) ≤ (H)`, and with `e(H)(H) = |WH|`. -/
theorem theorem_II_4_19_ii_lie :
    have := hG.t2Space
    have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
    letI := (Q.suspensionHopf K hG O hR).addCommGroup
    ∃ e : Module.Basis R ℤ (Q.suspensionHopf K hG O hR).degreeHom.range,
      (∀ H L, (Nat.card (NormalizerQuotient H.1) : ℤ) ∣ (e H : R → ℤ) L) ∧
      (∀ H L, (¬ ∃ g : G, mapConjSubgroup g L.1 ≤ H.1) → (e H : R → ℤ) L = 0) ∧
      ∀ H, (e H : R → ℤ) H = Nat.card (NormalizerQuotient H.1) := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have h := Q.exists_basis K hG O hR
  rw [← CellSuspensionHopf.range_degreeHom] at h
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, h2, fun H L hL ↦ not_not.1 fun h ↦ hL (h3 H L h), h1⟩

/-- **Remark on (4.19)** (p. 132) for a compact Lie group `G`. The exponent of the cokernel of `φ`
is the least common multiple of the numbers `|WH|`, `(H)` in `φ(G, X)`. -/
theorem theorem_II_4_19_exponent_lie :
    have := hG.t2Space
    have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
    letI := (Q.suspensionHopf K hG O hR).addCommGroup
    AddMonoid.exponent ((R → ℤ) ⧸ (Q.suspensionHopf K hG O hR).degreeHom.range) =
      Finset.univ.lcm fun H : R ↦ Nat.card (NormalizerQuotient H.1) := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have h := Q.exponent_quotient K hG O hR
  rw [← CellSuspensionHopf.range_degreeHom] at h
  exact h

omit [Fintype R] in
/-- **Comparison of (4.19)** for a finite group `G`. The hypotheses (i)–(vii) with the topological
dimension imply the hypotheses of the theorem for finite groups, and the image of `φ` is the same
subgroup. -/
theorem comparison_II_4_19_lie [Finite G] [DiscreteTopology G]
    (oX : ∀ H : Subgroup G, CohomologyOrientation (MulAction.fixedPoints H (GSuspension ha)) (n H))
    (oY : ∀ H : Subgroup G, CohomologyOrientation (MulAction.fixedPoints H Y) (n H))
    (hR' : HopfRepresentatives (GSuspension ha) Y n R) :
    ∃ Q' : CongruenceAssumptions ha K y₀ n,
      (Q.suspensionHopf K hG ⟨fun H _ ↦ oX H, fun H _ ↦ oY H⟩ hR).degreeSubgroup =
        (Q'.suspensionHopf oX oY hR').degreeSubgroup :=
  ⟨Q.congruenceAssumptions K, Q.degreeSubgroup_eq_of_finite K hG oX oY hR hR'⟩

end Suspension

end TomDieck
