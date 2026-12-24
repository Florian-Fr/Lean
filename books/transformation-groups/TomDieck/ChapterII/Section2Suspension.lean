module

public import TopComb.EquivariantHomotopy.Suspension.Multiples

/-!
# tom Dieck, Chapter II, Section 2: the equivariant suspension theorem, (2.8)–(2.10)

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 107–111.

This module states, for finite groups `G`, the suspension map `Σ^V` on pointed `G`-homotopy sets
(2.8), the adjunction with the loop space functor `Ω^V` and the diagram which relates them, the
conditions (2.9), the equivariant suspension theorem of Freudenthal (2.10), its consequence for
homotopy sets, and the Exercises 2.11.3 and 2.11.9.

`S^V` is the one-point compactification `OnePoint V` of a finite dimensional real representation
`V`, `Σ^V X = S^V ∧ X` is `TopComb.RepSuspension G V hx₀`, where `hx₀` states that the base point
`x₀` of `X` is fixed by `G`, and `Ω^V B` is the space `TopComb.PointedMaps` of pointed maps
`S^V → B` with the action `(g · f)(x) = g f(g⁻¹ x)`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti TopComb

universe u

namespace TomDieck

section Adjunction

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [MulAction G X] [MulAction G Y] [MulAction G B] {x₀ : X} {y₀ : Y} {b₀ : B}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) (hb₀ : ∀ g : G, g • b₀ = b₀)

omit [NormedSpace ℝ V] in
variable (V) in
/-- **Display II(2.8)**, p. 107: the suspension map `Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` is
well defined by `[f] ↦ [id ∧ f]`. -/
theorem display_II_2_8 :
    ∃ F : PointedEquivariantHomotopyClasses G X Y x₀ y₀ →
        PointedEquivariantHomotopyClasses G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
          Smash.base Smash.base,
      F = repSuspensionClasses V hx₀ hy₀ ∧
      ∀ f : PointedEquivariantMap G X Y x₀ y₀, ∃ f' : PointedEquivariantMap G
          (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base Smash.base,
        F (.mk f) = .mk f' ∧ ∀ s x, f'.1 (Smash.mk s x) = Smash.mk s (f.1 x) :=
  ⟨_, rfl, fun f ↦ ⟨smashMap onePoint_smul_infty hx₀ hy₀ f, rfl, fun _ _ ↦ rfl⟩⟩

variable [FiniteDimensional ℝ V] [ContinuousConstSMul G (OnePoint V)] [ContinuousConstSMul G B]

variable (V) in
/-- **The adjunction of `Σ^V` and `Ω^V`**, p. 108: `[Σ^V X, B]⁰_G ≅ [X, Ω^V B]⁰_G`, where the class
of `F` corresponds to the class of `x ↦ (s ↦ F(s ∧ x))`. -/
theorem adjunction_II_2_8 :
    ∃ e : PointedEquivariantHomotopyClasses G (RepSuspension G V hx₀) B Smash.base b₀ ≃
        PointedEquivariantHomotopyClasses G X
          (PointedMaps (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞) hb₀) x₀
          PointedMaps.const,
      e = smashAdjClasses onePoint_smul_infty hx₀ hb₀ ∧
      ∀ F : PointedEquivariantMap G (RepSuspension G V hx₀) B Smash.base b₀,
        ∃ F' : PointedEquivariantMap G X
          (PointedMaps (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞) hb₀) x₀
          PointedMaps.const, e (.mk F) = .mk F' ∧ ∀ x s, F'.1 x s = F.1 (Smash.mk s x) :=
  ⟨_, rfl, fun F ↦ ⟨smashCurry onePoint_smul_infty hx₀ hb₀ F, rfl, fun _ _ ↦ rfl⟩⟩

variable [ContinuousConstSMul G (RepSuspension G V hy₀)]

variable (V) in
/-- **The diagram after (2.8)**, p. 108: under the adjunction `[Σ^V X, Σ^V Y]⁰_G ≅
[X, Ω^V Σ^V Y]⁰_G` the suspension map `Σ^V` corresponds to `η_*`, where `η : Y → Ω^V Σ^V Y`,
`η(y)(s) = s ∧ y`, is adjoint to the identity of `Σ^V Y`. -/
theorem diagram_II_2_8 (c : PointedEquivariantHomotopyClasses G X Y x₀ y₀) :
    smashAdjClasses (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint V) = ∞) hx₀
        Smash.smul_base (repSuspensionClasses V hx₀ hy₀ c) =
      pointedPostcomp (smashUnit onePoint_smul_infty hy₀) c :=
  smashAdjClasses_smashClasses onePoint_smul_infty hx₀ hy₀ c

end Adjunction

/-- **The number `Hur(B)`**, p. 108: `k ≤ Hur(B)` if and only if `π_i(B) = 0` for all `i < k`. Here
`B` is non-empty, and `π_i(B) = 0` means that `π_i(B, b)` has one element for every base point
`b`; for `i = 0` it means that `B` is path connected. -/
theorem definition_II_2_Hur {B : Type*} [TopologicalSpace B] [Nonempty B] (k : ℕ) :
    (k : ℕ∞) ≤ hurewiczIndex B ↔ PiVanishBelow k B :=
  le_hurewiczIndex_iff

section Freudenthal

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  [FiniteDimensional ℝ V] [ContinuousConstSMul G V]

/-- **The conditions II(2.9)**, p. 108, for a function `n` on the subgroups of `G`:

(i) for `H ⊆ G` with `dim V^H > 0`, one has `n(H) ≤ 2 Hur(Y^H) - 1`;

(ii) for all pairs of subgroups `K ⊆ H ⊆ G` with `dim V^K > dim V^H`, one has
`n(H) ≤ Hur(Y^K) - 1`. -/
structure Condition_II_2_9 (Y : Type*) [TopologicalSpace Y] [MulAction G Y]
    (n : Subgroup G → ℕ∞) : Prop where
  le_two_mul : ∀ H : Subgroup G, 0 < finrank ℝ (repFixed V H) →
    n H + 1 ≤ 2 * hurewiczIndex (MulAction.fixedPoints H Y)
  le_of_lt : ∀ K H : Subgroup G, K ≤ H → finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K) →
    n H + 1 ≤ hurewiczIndex (MulAction.fixedPoints K Y)

variable {V} {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- **Theorem II(2.10)**, p. 108, the equivariant suspension theorem: let `n` be a function
satisfying (2.9). Then `η : Y → Ω^V Σ^V Y` is an `n`-equivalence. Here `G` is finite and `Y` is a
Hausdorff space such that the base point has the homotopy extension property in `Y^K` for each
subgroup `K`. -/
theorem theorem_II_2_10 [T2Space Y] {n : Subgroup G → ℕ∞}
    (hc : ∀ K : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    (hn : Condition_II_2_9 V Y n) :
    IsNuEquivalence (repUnit G V hy₀) (repUnit_smul hy₀) n :=
  isNuEquivalence_repUnit hy₀ hc hn.le_two_mul hn.le_of_lt

/-- **Theorem II(2.10) for pointed `G`-complexes**: for a pointed `G`-complex `Y` the hypotheses on
the topology of `Y` are satisfied. -/
theorem theorem_II_2_10_complex (KY : RelGCWComplex G (univ : Set Y) {y₀}) {n : Subgroup G → ℕ∞}
    (hn : Condition_II_2_9 V Y n) :
    IsNuEquivalence (repUnit G V hy₀) (repUnit_smul hy₀) n := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact theorem_II_2_10 hy₀ (KY.hasHomotopyExtensionProperty_fixedPoints hy₀) hn

/-- **The suspension map on homotopy sets**, p. 108 (from (2.10) and (2.6)): let `Y` be a pointed
`G`-complex, let `n` satisfy (2.9), and let `X` be a pointed `G`-complex. Then
`Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` is surjective if `Dim X ≤ n` and bijective if
`Dim X < n`. -/
theorem theorem_II_2_10_homotopySets (KY : RelGCWComplex G (univ : Set Y) {y₀})
    {n : Subgroup G → ℕ∞} (hn : Condition_II_2_9 V Y n) {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (KX : RelGCWComplex G (univ : Set X) {x₀}) :
    (KX.DimLE n → Function.Surjective (repSuspensionClasses V hx₀ hy₀)) ∧
      (KX.DimLT n → Function.Bijective (repSuspensionClasses V hx₀ hy₀)) := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  exact repSuspensionClasses_surjective_and_bijective hx₀ hy₀ KX
    (theorem_II_2_10_complex hy₀ KY hn)

variable (V) in
/-- **The condition "`V` is large enough"** in Exercise II.2.11.3, p. 110, for `G`-complexes of
dimension at most `N`: `dim V^H > N + 1` for all subgroups `H`, and `dim V^K > dim V^H + N + 1` for
all pairs of subgroups `K ⊂ H`, `K ≠ H`. -/
structure IsLargeFor_II_2_11_3 (N : ℕ) : Prop where
  lt_finrank : ∀ H : Subgroup G, N + 1 < finrank ℝ (repFixed V H)
  add_finrank_lt : ∀ K H : Subgroup G, K < H →
    N + 1 + finrank ℝ (repFixed V H) < finrank ℝ (repFixed V K)

/-- **Exercise II.2.11.3**, p. 110: let `X` be a finite dimensional pointed `G`-complex and `Y` a
pointed `G`-complex. If the representation `V` is large enough, then the suspension
`Σ^U : [Σ^V X, Σ^V Y]⁰_G → [Σ^U Σ^V X, Σ^U Σ^V Y]⁰_G` is bijective for all `U`. -/
theorem exercise_II_2_11_3 {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (KX : RelGCWComplex G (univ : Set X) {x₀})
    (KY : RelGCWComplex G (univ : Set Y) {y₀}) {N : ℕ} (hX : KX.DimLE fun _ ↦ (N : ℕ∞))
    (hV : IsLargeFor_II_2_11_3 (G := G) V N) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [DistribMulAction G U] [SMulCommClass G ℝ U] [FiniteDimensional ℝ U] [ContinuousConstSMul G U] :
    Function.Bijective (repSuspensionClasses (G := G) U
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hx₀) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G V hy₀) = Smash.base)) := by
  have : T2Space (univ : Set Y) := KY.t2Space
  have : T2Space Y := (Homeomorph.Set.univ Y).symm.isEmbedding.t2Space
  refine (repSuspensionClasses_repSuspension_surjective_and_bijective hy₀ hx₀ KX (N := N + 1)
    (KY.hasHomotopyExtensionProperty_fixedPoints hy₀) (fun H _ ↦ hV.lt_finrank H)
    fun K H hKH hlt ↦ hV.add_finrank_lt K H (hKH.lt_of_ne ?_)).2
      fun m x hx hx' ↦ (hX m x hx hx').trans_lt (Nat.cast_lt.2 (Nat.lt_succ_self N))
  rintro rfl
  exact lt_irrefl _ hlt

omit [TopologicalSpace G] [DiscreteTopology G] in
variable (G) in
/-- **Exercise II.2.11.3**, second part, p. 110: representations which are large enough exist. The
proof uses the sum of `N + 2` copies of the regular representation. -/
theorem exercise_II_2_11_3_exists (N : ℕ) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : DistribMulAction G V)
      (_ : SMulCommClass G ℝ V) (_ : FiniteDimensional ℝ V) (_ : ContinuousConstSMul G V),
      IsLargeFor_II_2_11_3 (G := G) V N :=
  ⟨MultipleRegular G (N + 1), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun H ↦ MultipleRegular.lt_finrank H,
    fun _ _ h ↦ MultipleRegular.add_finrank_lt h⟩

variable (G V) in
/-- **Exercise II.2.11.9**, p. 111: let `V` be a `G`-representation and `n ≤ r - 2`. The suspension
`[S^{n + rV}, S^{rV}]⁰_G → [S^{n + rV} ∧ S^V, S^{rV} ∧ S^V]⁰_G` is an isomorphism. Here `S^{n + rV}`
and `S^{rV}` are written as `S^{rV} ∧ S^n` and `S^{rV} ∧ S⁰`, and the factor `S^V` is on the left;
the statement is the bijectivity. -/
theorem exercise_II_2_11_9 {n r : ℕ} (hnr : n + 2 ≤ r) :
    Function.Bijective (repSuspensionClasses (G := G) V
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint (TrivialRep G n)) = ∞)) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : SphereZero G) = ∞)) = Smash.base)) :=
  bijective_repSuspensionClasses_multiple hnr

end Freudenthal

end TomDieck
