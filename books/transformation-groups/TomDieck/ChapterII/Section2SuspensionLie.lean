module

public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.EquivariantHomotopy.SuspensionLie.Excision
public import TopComb.EquivariantHomotopy.SuspensionLie.LargeRepresentationExample
public import TomDieck.ChapterII.Section2HomotopyGroups
public import TomDieck.ChapterII.Section2Suspension

/-!
# tom Dieck, Chapter II, Section 2: the equivariant suspension theorem for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 108–111.

This module states the conditions (2.9), the equivariant suspension theorem (2.10), its consequence
for homotopy sets, and the Exercises 3, 8 and 9 of (2.11) for a compact Lie group `G`. The forms for
finite groups are in `TomDieck.ChapterII.Section2Suspension` and
`TomDieck.ChapterII.Section2HomotopyGroups`. That `G` is a compact Lie group is expressed by
`CompactSpace G` and `TopologicalGroup.IsFiniteDimRealLieGroup G`. Subgroups are closed, and the
representations are finite dimensional, real and continuous.

The proof on p. 109 uses the cells of a `G`-complex `S^V`. For a compact Lie group the space `S^V`
is used as a `G`-ENR, and the number of the cells is replaced by the dimension
`dim V^K - dim WK` of the set of the orbits of type `(K)`, where `WK = NK/K` is
`TopComb.weylDim K`. The theorem `TomDieck.theorem_II_2_10_lie_weylDim` uses these dimensions; its
hypotheses follow from (2.9).

In Exercise 3 the representation `V` which is large enough depends for compact Lie groups on the
irreducible representations which occur in `U`:
`TomDieck.exercise_II_2_11_3_exists_lie` gives one `V` for all subrepresentations `U` of the
multiples of a given representation `W`, and `TomDieck.exercise_II_2_11_3_orthogonalTwo` shows that
for `G = O(2)` and `X = Y = S⁰` no representation `V` is large enough for all `U`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti TopComb

universe u

namespace TomDieck

section Freudenthal

variable {G : Type u} [Group G] [TopologicalSpace G]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  [FiniteDimensional ℝ V] [ContinuousSMul G V]

omit [FiniteDimensional ℝ V] [ContinuousSMul G V] in
/-- **The conditions II(2.9)**, p. 108, for a function `n` on the closed subgroups of the compact
Lie group `G`:

(i) for closed `H ⊆ G` with `dim V^H > 0`, one has `n(H) ≤ 2 Hur(Y^H) - 1`;

(ii) for all pairs of closed subgroups `K ⊆ H ⊆ G` with `dim V^K > dim V^H`, one has
`n(H) ≤ Hur(Y^K) - 1`. -/
structure Condition_II_2_9_lie (Y : Type*) [TopologicalSpace Y] [MulAction G Y]
    (n : Subgroup G → ℕ∞) : Prop where
  le_two_mul : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed V H) →
    n H + 1 ≤ 2 * hurewiczIndex (MulAction.fixedPoints H Y)
  le_of_lt : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
    finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K) →
      n H + 1 ≤ hurewiczIndex (MulAction.fixedPoints K Y)

variable {V}

omit [FiniteDimensional ℝ V] [ContinuousSMul G V] in
/-- For a finite group the conditions (2.9) for closed subgroups are the conditions (2.9) for all
subgroups. -/
theorem condition_II_2_9_lie_iff [DiscreteTopology G] {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] {n : Subgroup G → ℕ∞} :
    Condition_II_2_9_lie V Y n ↔ Condition_II_2_9 V Y n :=
  ⟨fun h ↦ ⟨fun H ↦ h.le_two_mul H (isClosed_discrete _),
      fun K H ↦ h.le_of_lt K H (isClosed_discrete _) (isClosed_discrete _)⟩,
    fun h ↦ ⟨fun H _ ↦ h.le_two_mul H, fun K H _ _ ↦ h.le_of_lt K H⟩⟩

variable [CompactSpace G] [IsTopologicalGroup G]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}

section Theorem

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hy₀ : ∀ g : G, g • y₀ = y₀)
include hG

/-- **Theorem II(2.10) for compact Lie groups**, p. 108, the equivariant suspension theorem: let `n`
be a function satisfying (2.9). Then `η : Y → Ω^V Σ^V Y`, `η(y)(s) = s ∧ y`, is an `n`-equivalence.
Here `Y` is a Hausdorff space such that the base point has the homotopy extension property in `Y^K`
for each closed subgroup `K`. -/
theorem theorem_II_2_10_lie [T2Space Y] {n : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (hn : Condition_II_2_9_lie V Y n) :
    IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) n :=
  isNuEquivalence_suspensionUnit hG hy₀ hc hn.le_two_mul hn.le_of_lt

/-- **Theorem II(2.10) with the dimensions of the orbit sets**: the condition (2.9)(ii) can be
replaced by `n(H) ≤ Hur(Y^K) + dim W_H K - 1` for closed `H` and the isotropy groups
`K = H ∩ G_v` of the points `v ∈ V ∖ V^H`, where `W_H K = N_H K / K`. -/
theorem theorem_II_2_10_lie_weylDim [T2Space Y] {n : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, IsClosed (K : Set G) → HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (h1 : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed V H) →
      n H + 1 ≤ 2 * hurewiczIndex (MulAction.fixedPoints H Y))
    (h2 : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ v : V, v ∉ MulAction.fixedPoints H V →
      n H + 1 ≤ hurewiczIndex (MulAction.fixedPoints (MulAction.stabilizer H v) Y) +
        weylDim (MulAction.stabilizer H v)) :
    IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) n :=
  isNuEquivalence_suspensionUnit_of_weylDim hG hy₀ hc h1 h2

/-- **Theorem II(2.10) for pointed `G`-complexes**, for compact Lie groups: for a pointed
`G`-complex `Y` the hypotheses on the topology of `Y` are satisfied. -/
theorem theorem_II_2_10_complex_lie (KY : RelGCWComplex G (univ : Set Y) {y₀})
    {n : Subgroup G → ℕ∞} (hn : Condition_II_2_9_lie V Y n) :
    IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) n := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact theorem_II_2_10_lie hG hy₀
    (fun K _ ↦ KY.hasHomotopyExtensionProperty_fixedPoints hy₀ K) hn

/-- **Theorem II(2.10) for compact pointed `G`-ENRs**, for instance for `Y = S^W`: the hypotheses on
the topology of `Y` are satisfied. -/
theorem theorem_II_2_10_genr_lie [CompactSpace Y] (hY : IsGENR G Y) {n : Subgroup G → ℕ∞}
    (hn : Condition_II_2_9_lie V Y n) :
    IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) n := by
  have := hY.isENR.metrizableSpace
  exact theorem_II_2_10_lie hG hy₀
    (fun K _ ↦ hY.hasHomotopyExtensionProperty_fixedPoints hG hy₀ K) hn

/-- **The suspension map on homotopy sets**, p. 108 (from (2.10) and (2.6)), for compact Lie groups:
let `Y` be a pointed `G`-complex, let `n` satisfy (2.9), and let `X` be a pointed `G`-complex. Then
`Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` is surjective if `Dim X ≤ n` and bijective if
`Dim X < n`. -/
theorem theorem_II_2_10_homotopySets_lie (KY : RelGCWComplex G (univ : Set Y) {y₀})
    {n : Subgroup G → ℕ∞} (hn : Condition_II_2_9_lie V Y n) {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (KX : RelGCWComplex G (univ : Set X) {x₀}) :
    (KX.DimLE n → Function.Surjective (repSuspensionClasses V hx₀ hy₀)) ∧
      (KX.DimLT n → Function.Bijective (repSuspensionClasses V hx₀ hy₀)) := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact repSuspensionClasses_surjective_and_bijective_of_isNuEquivalence hx₀ hy₀ KX
    (theorem_II_2_10_complex_lie hG hy₀ KY hn)

/-- **The suspension map on `[S^W, Y]⁰_G`** for a representation `W` of a compact Lie group: let `Y`
be a pointed `G`-complex and let `n` satisfy (2.9). Then
`Σ^V : [S^W, Y]⁰_G → [Σ^V S^W, Σ^V Y]⁰_G` is surjective if `dim W^K - dim WK ≤ n(K)` for the
isotropy groups `K` of the points of `W`, and bijective if `dim W^K - dim WK < n(K)` for these
`K`. -/
theorem theorem_II_2_10_spheres_lie (KY : RelGCWComplex G (univ : Set Y) {y₀})
    {n : Subgroup G → ℕ∞} (hn : Condition_II_2_9_lie V Y n) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    [ContinuousSMul G W] :
    ((∀ w : W, ((finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) : ℕ) : ℕ∞) ≤ n (MulAction.stabilizer G w)) →
      Function.Surjective (repSuspensionClasses V
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞) hy₀)) ∧
    ((∀ w : W, ((finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) : ℕ) : ℕ∞) < n (MulAction.stabilizer G w)) →
      Function.Bijective (repSuspensionClasses V
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞) hy₀)) := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact repSuspensionClasses_onePoint_surjective_and_bijective hy₀ hG
    (theorem_II_2_10_complex_lie hG hy₀ KY hn)

omit hG in
/-- **Theorem II(2.10) for finite groups**, p. 108, as a case of the theorem for compact Lie groups;
compare `TomDieck.theorem_II_2_10`. -/
theorem theorem_II_2_10_of_lie [DiscreteTopology G] [Finite G] [T2Space Y] {n : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (hn : Condition_II_2_9 V Y n) :
    IsNuEquivalence (repUnit G V hy₀) (repUnit_smul hy₀) n :=
  theorem_II_2_10_lie isFiniteDimRealLieGroup_of_finite hy₀ (fun K _ ↦ hc K)
    (condition_II_2_9_lie_iff.2 hn)

end Theorem

/-! ### Exercise 3 -/

variable (V) in
omit [FiniteDimensional ℝ V] [ContinuousSMul G V] [CompactSpace G] [IsTopologicalGroup G] in
/-- **The condition "`V` is large enough"** in Exercise II.2.11.3, p. 110, for `G`-complexes of
dimension at most `N`, for a compact Lie group `G` and a representation `U`: for closed subgroups
`H` with `dim U^H > 0` one has `dim V^H > N + 1`, and for closed subgroups `K ⊆ H` with
`dim U^K > dim U^H` one has `dim V^K > dim V^H + N + 1`. -/
structure IsLargeFor_II_2_11_3_lie (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] (N : ℕ) : Prop where
  lt_finrank : ∀ H : Subgroup G, IsClosed (H : Set G) → 0 < finrank ℝ (repFixed U H) →
    N + 1 < finrank ℝ (repFixed V H)
  add_finrank_lt : ∀ K H : Subgroup G, IsClosed (K : Set G) → IsClosed (H : Set G) → K ≤ H →
    finrank ℝ (repFixed U H) < finrank ℝ (repFixed U K) →
      N + 1 + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)

omit [FiniteDimensional ℝ V] [ContinuousSMul G V] [CompactSpace G] [IsTopologicalGroup G] in
/-- A representation `V` which is large enough in the sense used for finite groups is large enough
for each representation `U`. -/
theorem IsLargeFor_II_2_11_3.lie {N : ℕ} (h : IsLargeFor_II_2_11_3 (G := G) V N) (U : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [DistribMulAction G U] [SMulCommClass G ℝ U] :
    IsLargeFor_II_2_11_3_lie (G := G) V U N :=
  ⟨fun H _ _ ↦ h.lt_finrank H, fun K H _ _ hKH hlt ↦ h.add_finrank_lt K H
    (hKH.lt_of_ne fun he ↦ hlt.ne (by rw [he]))⟩

/-- **Exercise II.2.11.3 for compact Lie groups**, p. 110: let `X` be a finite dimensional pointed
`G`-complex and `Y` a pointed `G`-complex. If the representation `V` is large enough with respect to
`U`, then the suspension `Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is bijective. -/
theorem exercise_II_2_11_3_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type*}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀) (KX : RelGCWComplex G (univ : Set X) {x₀})
    (KY : RelGCWComplex G (univ : Set Y) {y₀}) {N : ℕ} (hX : KX.DimLE fun _ ↦ (N : ℕ∞))
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [DistribMulAction G U]
    [SMulCommClass G ℝ U]
    [FiniteDimensional ℝ U] [ContinuousSMul G U] (hV : IsLargeFor_II_2_11_3_lie (G := G) V U N) :
    Function.Bijective (repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base)) := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact (repSuspensionClasses_stable_surjective_and_bijective hG hy₀ hx₀ KX (N := N + 1)
    (fun K _ ↦ KY.hasHomotopyExtensionProperty_fixedPoints hy₀ K) hV.lt_finrank
    hV.add_finrank_lt).2
      fun m x hx hx' ↦ (hX m x hx hx').trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self N))

omit [CompactSpace G] [IsTopologicalGroup G] in
variable (G) in
/-- **Exercise II.2.11.3 for compact Lie groups**, second part, p. 110: let `W` be a representation
of `G`. There is one representation `V` which is large enough for all subrepresentations `U` of the
multiples of `W`. The proof uses the sum of `N + 2` copies of `ℝ ⊕ W`. For a finite group each
representation is a subrepresentation of a multiple of the regular representation. -/
theorem exercise_II_2_11_3_exists_lie (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] [FiniteDimensional ℝ W] [ContinuousSMul G W]
    (N : ℕ) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : DistribMulAction G V)
      (_ : SMulCommClass G ℝ V) (_ : FiniteDimensional ℝ V) (_ : ContinuousSMul G V),
      ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [DistribMulAction G U]
        [SMulCommClass G ℝ U] (k : ℕ) (φ : U →ₗ[ℝ] Fin k → W), Function.Injective φ →
          (∀ (g : G) u, φ (g • u) = g • φ u) → IsLargeFor_II_2_11_3_lie (G := G) V U N :=
  ⟨LargeRep G W (N + 1), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun _ _ _ _ _ _ φ hφ hφG ↦
      ⟨fun H _ _ ↦ LargeRep.lt_finrank (N + 1) H,
        fun _ _ _ _ hKH h ↦ LargeRep.add_finrank_lt (N + 1) φ hφ hφG hKH h⟩⟩

/-- **Exercise II.2.11.3 for `G = O(2)`**, p. 110: no representation `V` is large enough for all
representations `U`, already for `X = Y = S⁰`. For each `V` there is a representation `U` such that
`Σ^U : [Σ^V S⁰, Σ^V S⁰]⁰ → [Σ^U Σ^V S⁰, Σ^U Σ^V S⁰]⁰` is not bijective. There are infinitely many
dihedral subgroups `D_m`, and `V^{D_m} = V^{O(2)}` for some `m`; the degrees at `D_m` and `O(2)` of
the self-maps of `S^{U ⊕ V}` separate these subgroups for a suitable `U`. -/
theorem exercise_II_2_11_3_orthogonalTwo (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction OrthogonalTwo V] [SMulCommClass OrthogonalTwo ℝ V]
    [ContinuousSMul OrthogonalTwo V] :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : FiniteDimensional ℝ U)
      (_ : DistribMulAction OrthogonalTwo U) (_ : SMulCommClass OrthogonalTwo ℝ U)
      (_ : ContinuousSMul OrthogonalTwo U),
      ¬ Function.Bijective (repSuspensionClasses (G := OrthogonalTwo) U
        (Smash.smul_base : ∀ g : OrthogonalTwo, g • (Smash.base : RepSuspension OrthogonalTwo V
          (smul_infty_sphereZero OrthogonalTwo)) = Smash.base)
        (Smash.smul_base : ∀ g : OrthogonalTwo, g • (Smash.base : RepSuspension OrthogonalTwo V
          (smul_infty_sphereZero OrthogonalTwo)) = Smash.base)) :=
  OrthogonalTwo.exists_not_bijective_repSuspensionClasses V

/-! ### Exercise 9 -/

variable (V) in
/-- **Exercise II.2.11.9 for compact Lie groups**, p. 111: let `V` be a `G`-representation and
`n ≤ r - 2`. The suspension `[S^{n + rV}, S^{rV}]⁰_G → [S^{n + rV} ∧ S^V, S^{rV} ∧ S^V]⁰_G` is an
isomorphism. Here `S^{n + rV}` and `S^{rV}` are written as `S^{rV} ∧ S^n` and `S^{rV} ∧ S⁰`, and the
factor `S^V` is on the left; the statement is the bijectivity. -/
theorem exercise_II_2_11_9_lie (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n r : ℕ}
    (hnr : n + 2 ≤ r) :
    Function.Bijective (repSuspensionClasses (G := G) V
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint (TrivialRep G n)) = ∞)) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : SphereZero G) = ∞)) = Smash.base)) :=
  bijective_repSuspensionClasses_multiple_lie V hG hnr

end Freudenthal

/-! ### Exercise 8 -/

section Exercise8

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type*} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [ContinuousSMul G V] {n : ℕ}
  {K : GCWComplex G (univ : Set X)} {X₁ X₂ : SubMulAction G X} (h₁ : K.IsSubcomplex X₁ ∅)
  (h₂ : K.IsSubcomplex X₂ ∅) (hcov : (X₁ : Set X) ∪ X₂ = univ) {a₀ : X}
  (ha₀ : ∀ g : G, g • a₀ = a₀) (ha₁ : a₀ ∈ X₁) (ha₂ : a₀ ∈ X₂) {p q : Subgroup G → ℕ}
  (hp : ∀ H : Subgroup G, IsClosed (H : Set G) →
    FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
  (hq : ∀ H : Subgroup G, IsClosed (H : Set G) →
    FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
include hG h₁ h₂ hcov hp hq

/-- **Exercise II(2.11), 8** (p. 111), the first statement, for compact Lie groups. Let the
`G`-complex `X` be the union of the subcomplexes `X₁` and `X₂`, and let `X₀ = X₁ ∩ X₂`. Suppose that
`π_i(X₁^H, X₀^H) = 0` for `0 < i < p_H` and `π_i(X₂^H, X₀^H) = 0` for `0 < i < q_H`, for all closed
subgroups `H`. Let `W = (n + 1) + V` with `dim W^H < p_H + q_H - 2` for all closed `H`. Then
`i_W : π^G_W(X₂, X₀) → π^G_W(X, X₁)` is bijective. -/
theorem exercise_II_2_11_8_bijective_lie
    (hV : ∀ H : Subgroup G, IsClosed (H : Set G) →
      finrank ℝ (repFixed (TrivialRep G (n + 1) × V) H) + 2 < p H + q H) :
    Function.Bijective (RelRepHomotopyGroup.excision V n ha₀ ha₁ ha₂) := by
  refine RelRepHomotopyGroup.bijective_excision_lie hG V (h₁.relInter h₂)
    ((h₂.relInter h₁).copy rfl (inter_comm _ _)) n hcov ha₀ ha₁ ha₂ hp hq fun v ↦ ?_
  have h := hV _ (isClosed_stabilizer_of_continuousSMul v)
  rw [finrank_repFixed_trivialRep_prod] at h
  omega

/-- **Exercise II(2.11), 8** (p. 111), the second statement, for compact Lie groups. In the
situation of the first statement let `W = n + V` with `dim W^H < p_H + q_H - 2` for all closed
subgroups `H`; for `n = 0` this is any representation `V`. Then
`i_{1+W} : π^G_{1+W}(X₂, X₀) → π^G_{1+W}(X, X₁)` is surjective. -/
theorem exercise_II_2_11_8_surjective_lie
    (hV : ∀ H : Subgroup G, IsClosed (H : Set G) →
      finrank ℝ (repFixed (TrivialRep G n × V) H) + 2 < p H + q H) :
    Function.Surjective (RelRepHomotopyGroup.excision V n ha₀ ha₁ ha₂) := by
  refine RelRepHomotopyGroup.surjective_excision_lie hG V (h₁.relInter h₂)
    ((h₂.relInter h₁).copy rfl (inter_comm _ _)) n hcov ha₀ ha₁ ha₂ hp hq fun v ↦ ?_
  have h := hV _ (isClosed_stabilizer_of_continuousSMul v)
  rw [finrank_repFixed_trivialRep_prod] at h
  omega

end Exercise8

end TomDieck
