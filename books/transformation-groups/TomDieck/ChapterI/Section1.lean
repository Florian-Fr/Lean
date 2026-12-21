module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Algebra.Group.Subgroup.Conjugates
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.FixedPointSets
public import TopComb.TransformationGroups.ProperActions
public import TopComb.TransformationGroups.MappingSpaces

/-!
# Chapter I, Section 1: basic notions

Statements of Section 1 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 2–8). A
`G`-space is a topological space `X` with a continuous action of a topological group `G`
(`[IsTopologicalGroup G] [ContinuousSMul G X]`), `G`-maps are `EquivariantMap G X Y` (continuous
equivariant maps), the orbit space `X/G` is `MulAction.orbitRel.Quotient G X` with the quotient
topology, the isotropy group `G_x` is `MulAction.stabilizer G x`, the fixed set `X^H` of a subgroup
`H` (1.9) is `MulAction.fixedPoints H X`, and `X_H = {x | G_x = H}` (1.7). The coset space `G/H`
is `G ⧸ H` with the left action of `G`. The Weyl group `W H = N H / H` is
`TopComb.NormalizerQuotient H`, and `TopComb.rightTranslate k q` is the right action
`(g H, n H) ↦ g n H`. The space `Y^X` of maps with the compact-open topology is `C(X, Y)`; the
adjoint map `α : Z^{X × Y} → (Z^Y)^X` (1.17) is `ContinuousMap.curry`. The group
`Homeo(X) ⊆ X^X` with the compact-open topology is `TopComb.CompactOpenHomeo X`, and
`ρ̂ : G → Homeo(X)` is `TopComb.CompactOpenHomeo.actionHom`.
-/

@[expose] public section

open Set Topology MulAction Pointwise

namespace TomDieck

variable {G : Type*} [Group G]

/-- **Example I.(1.3)** (p. 2). For a subgroup `H` of a topological group `G`, left multiplication
`H × G → G` is a free continuous action, and conjugation `G × G → G`, `(g, h) ↦ g h g⁻¹`, is
continuous. -/
theorem example_I_1_3 [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    (∀ (h : H) (g : G), h • g = g → h = 1) ∧ ContinuousSMul H G ∧
      Continuous fun p : G × G => p.1 * p.2 * p.1⁻¹ := by
  refine ⟨fun h g hg => Subtype.ext (mul_eq_right.1 hg), ⟨?_⟩, by fun_prop⟩
  exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd

/-- **Example I.(1.4)** (p. 3). The action `G × G/H → G/H`, `(g', g H) ↦ g' g H`, of a
topological group on a coset space is continuous. -/
theorem example_I_1_4 [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    ContinuousSMul G (G ⧸ H) ∧ ∀ g g' : G, g' • (g : G ⧸ H) = ((g' * g : G) : G ⧸ H) :=
  ⟨inferInstance, fun _ _ => rfl⟩

/-- **Example I.(1.5)** (p. 3). `G` acts on the set of its subgroups by conjugation; the orbit of
`H` is the conjugacy class `(H)`. -/
theorem example_I_1_5 (H K : Subgroup G) :
    K ∈ orbit (ConjAct G) H ↔ ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  TauCeti.mem_orbit_conjAct_iff

section Spaces

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

omit [TopologicalSpace X] in
/-- **Proposition I.(1.6)** (p. 3). For `x ∈ X`, the map `G → X`, `g ↦ g x`, is constant on the
cosets `g G_x` and induces an injective map `G/G_x → X` whose image is the orbit of `x`. -/
theorem proposition_I_1_6 (x : X) :
    (∀ g : G, ofQuotientStabilizer G x (g : G ⧸ stabilizer G x) = g • x) ∧
      Function.Injective (ofQuotientStabilizer G x) ∧
      range (ofQuotientStabilizer G x) = orbit G x :=
  ⟨ofQuotientStabilizer_mk G x, injective_ofQuotientStabilizer G x,
    TopComb.range_ofQuotientStabilizer x⟩

/-- The set `X_{>H} = X^H ∖ X_H` of display I.(1.10) (p. 4): the points fixed by `H` whose
isotropy group is not `H`. -/
def fixedSetGT (H : Subgroup G) : Set X :=
  fixedPoints H X \ {x | stabilizer G x = H}

omit [TopologicalSpace X] in
/-- **Display I.(1.11)** (p. 4). `X_{>H} = ⋃ X^K`, the union over the subgroups `K ⊋ H`. -/
theorem display_I_1_11 (H : Subgroup G) :
    fixedSetGT (X := X) H = ⋃ (K : Subgroup G) (_ : H < K), fixedPoints K X := by
  have h1 : fixedSetGT (X := X) H = {x : X | H < stabilizer G x} := by
    ext x
    simp only [fixedSetGT, mem_sdiff, TopComb.mem_fixedPoints_iff_le_stabilizer, mem_ofPred_eq,
      lt_iff_le_and_ne]
    exact and_congr_right fun _ => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  have h2 : ∀ K : Subgroup G, fixedPoints K X = {x : X | K ≤ stabilizer G x} := fun K => by
    ext x
    exact TopComb.mem_fixedPoints_iff_le_stabilizer K x
  simp only [h1, h2]
  exact TopComb.setOf_lt_stabilizer_eq_iUnion H

/-- **Display I.(1.12)** (p. 4). A `G`-map `f : X → Y` induces a continuous map
`f/G : X/G → Y/G`, `G x ↦ G f(x)`. -/
theorem display_I_1_12 {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G X Y) :
    ∃ F : orbitRel.Quotient G X → orbitRel.Quotient G Y, Continuous F ∧
      ∀ x : X, F (Quotient.mk _ x) = Quotient.mk _ (f x) := by
  refine ⟨Quotient.map' f fun x x' ⟨g, hg⟩ => ⟨g, ?_⟩, ?_, fun _ => rfl⟩
  · change g • f x' = f x
    rw [← f.map_smul]
    exact congrArg f hg
  · exact Continuous.quotient_map' f.continuous _

/-- **Display I.(1.13)** (p. 4). For a `G`-map `f : X → Y`, `G_x ⊆ G_{f(x)}`. -/
theorem display_I_1_13 {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G X Y) (x : X) : stabilizer G x ≤ stabilizer G (f x) := fun g hg => by
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← f.map_smul, hg]

end Spaces

/-! ### Maps between homogeneous spaces -/

section Homogeneous

variable [TopologicalSpace G] [IsTopologicalGroup G] (H K : Subgroup G)

/-- The `G`-map `R_a : G/H → G/K`, `g H ↦ g a K`, for `a⁻¹ H a ⊆ K` (Proposition I.(1.14)(ii),
p. 5). It is `TopComb.homogeneousMap H K a⁻¹`, Bredon's `R_{a⁻¹}`. -/
def homogeneousR (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ K) : EquivariantMap G (G ⧸ H) (G ⧸ K) :=
  TopComb.homogeneousMap H K a⁻¹ fun h hh => by simpa using ha h hh

variable {H K}

@[simp]
theorem homogeneousR_mk (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ K) (g : G) :
    homogeneousR H K a ha (g : G ⧸ H) = ((g * a : G) : G ⧸ K) := by
  simp [homogeneousR]

/-- **Proposition I.(1.14)(i)** (p. 5). There is a `G`-map `G/H → G/K` if and only if `H` is
conjugate to a subgroup of `K`. -/
theorem proposition_I_1_14_i :
    Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ↔ ∃ a : G, ∀ h ∈ H, a⁻¹ * h * a ∈ K := by
  rw [TopComb.nonempty_equivariantMap_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a⁻¹, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨a⁻¹, by simpa using ha⟩⟩

/-- **Proposition I.(1.14)(ii)** (p. 5). If `a⁻¹ H a ⊆ K`, then `R_a : G/H → G/K`,
`g H ↦ g a K`, is a (well-defined) `G`-map. -/
theorem proposition_I_1_14_ii (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ K) :
    ∃ f : EquivariantMap G (G ⧸ H) (G ⧸ K), ∀ g : G, f (g : G ⧸ H) = ((g * a : G) : G ⧸ K) :=
  ⟨homogeneousR H K a ha, homogeneousR_mk a ha⟩

/-- **Proposition I.(1.14)(iii)** (p. 5). Every `G`-map `G/H → G/K` is `R_a` for some `a` with
`a⁻¹ H a ⊆ K`. -/
theorem proposition_I_1_14_iii (f : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    ∃ a : G, ∃ ha : ∀ h ∈ H, a⁻¹ * h * a ∈ K, f = homogeneousR H K a ha := by
  obtain ⟨b, hb, rfl⟩ := TopComb.exists_eq_homogeneousMap f
  refine ⟨b⁻¹, fun h hh => by simpa using hb h hh, ?_⟩
  rw [homogeneousR, TopComb.homogeneousMap_eq_iff]
  simp

/-- **Proposition I.(1.14)(iv)** (p. 5). `R_a = R_b` if and only if `a⁻¹ b ∈ K`, that is,
`a K = b K`. (The printed condition reads `a b⁻¹ ∈ K`; see the README.) -/
theorem proposition_I_1_14_iv (a b : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ K)
    (hb : ∀ h ∈ H, b⁻¹ * h * b ∈ K) :
    homogeneousR H K a ha = homogeneousR H K b hb ↔ a⁻¹ * b ∈ K := by
  rw [homogeneousR, homogeneousR, TopComb.homogeneousMap_eq_iff, inv_inv]

end Homogeneous

section Weyl

variable (H : Subgroup G)

/-- **Proposition I.(1.15)** (p. 6). The action `G/H × W H → G/H`, `(g H, n H) ↦ g n H`, of the
Weyl group `W H = N H / H` is free. -/
theorem proposition_I_1_15 :
    (∀ (n : Subgroup.normalizer (H : Set G)) (g : G),
      TopComb.rightTranslate (n : TopComb.NormalizerQuotient H) (g : G ⧸ H) =
        ((g * (n : G) : G) : G ⧸ H)) ∧
      ∀ (q : G ⧸ H) (k : TopComb.NormalizerQuotient H), TopComb.rightTranslate k q = q → k = 1 :=
  ⟨fun _ _ => rfl, fun q k => (TopComb.rightTranslate_eq_self_iff H k q).1⟩

end Weyl

/-! ### The compact-open topology -/

section CompactOpen

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Display I.(1.16)** (p. 6). For continuous `f : X × Y → Z`, the adjoint map
`f̂ : X → Z^Y`, `f̂(x)(y) = f(x, y)`, is continuous for the compact-open topology on `Z^Y`. -/
theorem display_I_1_16 (f : C(X × Y, Z)) :
    Continuous (f.curry : X → C(Y, Z)) ∧ ∀ x y, f.curry x y = f (x, y) :=
  ⟨f.curry.continuous, fun _ _ => rfl⟩

/-- **Display I.(1.18)(i)** (p. 7). If `X` is a Hausdorff space, the map
`α : Z^{X × Y} → (Z^Y)^X`, `f ↦ f̂`, is continuous. -/
theorem display_I_1_18_i [T2Space X] :
    Continuous (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) :=
  TopComb.continuous_curry_of_t2Space

/-- **Display I.(1.18)(ii)** (p. 7). If `Y` is locally compact, the map
`α : Z^{X × Y} → (Z^Y)^X`, `f ↦ f̂`, is surjective. -/
theorem display_I_1_18_ii [LocallyCompactSpace Y] :
    Function.Surjective (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) :=
  fun g => ⟨ContinuousMap.uncurry g, by ext; rfl⟩

/-- **Display I.(1.18)(iii)** (p. 7). If `X` and `Y` are Hausdorff spaces, then `α` is an
embedding. -/
theorem display_I_1_18_iii [T2Space X] [T2Space Y] :
    Topology.IsEmbedding (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) :=
  TopComb.isEmbedding_curry

/-- **Display I.(1.18)(iv)** (p. 7). If `X` and `Y` are Hausdorff spaces and `Y` is locally
compact, then `α` is a homeomorphism. -/
theorem display_I_1_18_iv [T2Space X] [T2Space Y] [LocallyCompactSpace Y] :
    IsHomeomorph (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) :=
  TopComb.isHomeomorph_curry

/-- **Display I.(1.19)** (p. 7). If `X` is locally compact, the evaluation
`ε : Y^X × X → Y`, `(f, x) ↦ f(x)`, is continuous. -/
theorem display_I_1_19 [LocallyCompactSpace X] : Continuous fun p : C(X, Y) × X => p.1 p.2 :=
  continuous_eval

/-- **Display I.(1.20)** (p. 7). If `X` and `Y` are locally compact, composition
`Z^Y × Y^X → Z^X`, `(g, f) ↦ g ∘ f`, is continuous. -/
theorem display_I_1_20 [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    Continuous fun p : C(Y, Z) × C(X, Y) => p.1.comp p.2 :=
  ContinuousMap.continuous_comp'.comp continuous_swap

/-- **Display I.(1.23)** (p. 8). For a uniform space `Y`, the sets
`N(f₀, K, U) = {f | (f(x), f₀(x)) ∈ U for all x ∈ K}`, for compact `K ⊆ X` and entourages `U`,
form a neighbourhood basis of `f₀` in the compact-open topology. -/
theorem display_I_1_23 {Y : Type*} [UniformSpace Y] (f₀ : C(X, Y)) :
    (𝓝 f₀).HasBasis (fun p : Set X × Set (Y × Y) => IsCompact p.1 ∧ p.2 ∈ uniformity Y)
      fun p => {f : C(X, Y) | ∀ x ∈ p.1, (f x, f₀ x) ∈ p.2} :=
  nhds_basis_uniformity ContinuousMap.hasBasis_compactConvergenceUniformity

/-! ### The homeomorphism group -/

open TopComb.CompactOpenHomeo in
/-- **Proposition I.(1.21)(i)** (p. 7). For a continuous action `ρ : G × X → X` the adjoint
`ρ̂ : G → Homeo(X)` is continuous. Conversely, if `X` is locally compact and `ρ̂` is continuous
(for an action by homeomorphisms), then `ρ` is continuous. -/
theorem proposition_I_1_21_i [TopologicalSpace G] [MulAction G X]
    [ContinuousConstSMul G X] :
    (ContinuousSMul G X → Continuous (actionHom : G → TopComb.CompactOpenHomeo X)) ∧
      (LocallyCompactSpace X → Continuous (actionHom : G → TopComb.CompactOpenHomeo X) →
        ContinuousSMul G X) :=
  ⟨fun _ => continuous_actionHom, fun _ h => continuousSMul_of_continuous_actionHom h⟩

/-- **Proposition I.(1.21)(ii)** (p. 7). If `X` is locally compact, composition
`Homeo(X) × Homeo(X) → Homeo(X)` and evaluation `Homeo(X) × X → X` are continuous. -/
theorem proposition_I_1_21_ii [LocallyCompactSpace X] :
    Continuous (fun p : TopComb.CompactOpenHomeo X × TopComb.CompactOpenHomeo X => p.1 * p.2) ∧
      Continuous fun p : TopComb.CompactOpenHomeo X × X => p.1.toHomeomorph p.2 :=
  ⟨TopComb.CompactOpenHomeo.continuous_mul, TopComb.CompactOpenHomeo.continuous_eval⟩

/-- **Proposition I.(1.22)** (p. 7). For a compact Hausdorff space `X`, `Homeo(X)` is a
topological group in the compact-open topology. -/
theorem proposition_I_1_22 [CompactSpace X] [T2Space X] :
    IsTopologicalGroup (TopComb.CompactOpenHomeo X) :=
  inferInstance

/-- **Exercise I.(1.25).14** (p. 9). For `G`-spaces `X` and `Y`, `(g f)(x) = g f(g⁻¹ x)` defines
an action of `G` on the maps `X → Y`, whose fixed points are the `G`-maps; for locally compact `X`
the action `G × Y^X → Y^X` is continuous for the compact-open topology. -/
theorem exercise_I_1_25_14 [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y] :
    (∀ f : C(X, Y), TopComb.conjMap (1 : G) f = f) ∧
      (∀ (g h : G) (f : C(X, Y)),
        TopComb.conjMap (g * h) f = TopComb.conjMap g (TopComb.conjMap h f)) ∧
      (∀ f : C(X, Y), (∀ g : G, TopComb.conjMap g f = f) ↔
        ∀ (g : G) (x : X), f (g • x) = g • f x) ∧
      (LocallyCompactSpace X → Continuous fun p : G × C(X, Y) => TopComb.conjMap p.1 p.2) :=
  ⟨TopComb.conjMap_one, TopComb.conjMap_mul, TopComb.forall_conjMap_eq_iff,
    fun _ => TopComb.continuous_conjMap⟩

end CompactOpen

end TomDieck
