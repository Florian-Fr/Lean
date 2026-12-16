module

public import TopComb.TransformationGroups.OrbitSpace
public import TopComb.TransformationGroups.Extension
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.TransformationGroups.TubeExistence
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.Pullback

/-!
# Chapter I, Sections 1–4: group actions, orbit spaces and homogeneous spaces

Statements of Sections 1–4 of Chapter I of G. E. Bredon, *Introduction to Compact Transformation
Groups*, and of Exercises 5, 8, 10 and 11 of Chapter I (used in Sections II.5 and II.7). A `G`-space
is a Hausdorff space `X` with a continuous action `G × X → X` of a (Hausdorff) topological group `G`
(p. 32): every statement assumes
`[IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]`, and the same for a second
`G`-space `Y`. "Map" means continuous map. The orbit space `X/G` is
`MulAction.orbitRel.Quotient G X` with the quotient topology, `π : X → X/G` is
`Quotient.mk (MulAction.orbitRel G X)`, the saturation `G(A)` is `(univ : Set G) • A`, the orbit
`G(x)` is `MulAction.orbit G x` and the isotropy group `G_x` is `MulAction.stabilizer G x`.
Equivariant maps and equivalences of `G`-spaces are `EquivariantMap G X Y` and
`EquivariantHomeomorph G X Y`. A completely regular space is `CompletelyRegularSpace X`.

The set `𝒪_G` of orbit types is `OrbitType G`, the conjugacy classes of subgroups of `G`;
the orbit structure `τ : X/G → 𝒪_G` of a `G`-space is `TopComb.orbitStructure G`. An orbit
structure on a space `Y` is a function `Y → OrbitType G`: the book asks it to be continuous
for the topology of Exercise I.4, and these statements do not use that topology. A map
`f : Y₁ → Y₂` preserves orbit structures `t₁`, `t₂` when `t₂ ∘ f = t₁`
(`TopComb.PreservesOrbitStructure`). The map of orbit spaces induced by an equivariant `f` is
`TopComb.orbitSpaceMap f f.map_smul`. The pull-back `f*X` of `X` along `f : Y → X/G` (Section
I.6(B)) is `TopComb.Pullback f`, and the canonical homeomorphism `(f*X)/G ≈ Y` is
`TopComb.Pullback.orbitHomeomorph f`.
-/

@[expose] public section

open Set Topology Pointwise MulAction

namespace CompactTransformationGroups

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-! ### Section 1: group actions -/

/-- **Proposition I.1.1** (p. 33). The kernel `N = ker θ = {g | g(x) = x for all x}` of an action is
a closed normal subgroup, and `(gN)(x) = g(x)` defines a (continuous) effective action of `G ⧸ N` on
`X`. -/
theorem proposition_I_1_1 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] :
    IsClosed (TopComb.actionKernel G X : Set G) ∧ (TopComb.actionKernel G X).Normal ∧
      letI := TopComb.quotientActionKernelMulAction G X
      ContinuousSMul (G ⧸ TopComb.actionKernel G X) X ∧
        FaithfulSMul (G ⧸ TopComb.actionKernel G X) X ∧
        ∀ (g : G) (x : X), (g : G ⧸ TopComb.actionKernel G X) • x = g • x :=
  ⟨TopComb.isClosed_actionKernel, inferInstance, TopComb.continuousSMul_quotientActionKernel,
    TopComb.faithfulSMul_quotientActionKernel, TopComb.quotientActionKernel_smul_mk⟩

/-- **Theorem I.1.2** (p. 34). The action map `G × X → X` of a compact group is closed. -/
theorem theorem_I_1_2 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G] :
    IsClosedMap fun p : G × X => p.1 • p.2 :=
  TopComb.isClosedMap_smul_of_compactSpace

/-- **Corollary I.1.3** (p. 34). For a compact group `G`, the saturation `G(A)` is closed for closed
`A` and compact for compact `A`. -/
theorem corollary_I_1_3 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    (A : Set X) :
    (IsClosed A → IsClosed ((univ : Set G) • A)) ∧
      (IsCompact A → IsCompact ((univ : Set G) • A)) :=
  ⟨TopComb.isClosed_univ_smul_of_compactSpace, fun hA => isCompact_univ.smul_set hA⟩

/-! ### Section 2: equivariant maps and isotropy groups -/

/-- **Proposition I.2.2** (p. 36). For an equivariant map `φ : X → Y`, `G_x ⊆ G_{φ(x)}`. -/
theorem proposition_I_2_2 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (φ : EquivariantMap G X Y) (x : X) : stabilizer G x ≤ stabilizer G (φ x) := fun g hg => by
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← φ.map_smul, hg]

/-- **Theorem I.2.3** (Tietze–Gleason, p. 36). Let a compact group `G` act on a normal space `X`,
let `A ⊆ X` be closed and invariant (`G(A) = A`), let `ρ : G → GL(n, ℝ)` be a representation and
`φ : A → ℝⁿ` an equivariant map, `φ(g(a)) = ρ(g) φ(a)`. Then `φ` has an equivariant extension
`ψ : X → ℝⁿ`. -/
theorem theorem_I_2_3 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    [NormalSpace X] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hρ : Continuous ρ)
    (A : Set X) (hA : IsClosed A) (hAG : (univ : Set G) • A = A) (φ : C(A, Fin n → ℝ))
    (hφ : ∀ (g : G) (a b : A), (b : X) = g • (a : X) →
      φ b = (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec (φ a)) :
    ∃ ψ : C(X, Fin n → ℝ),
      (∀ (g : G) (x : X), ψ (g • x) = (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec (ψ x)) ∧
        ∀ a : A, ψ a = φ a := by
  have hmem : ∀ g : G, ∀ a ∈ A, g • a ∈ A := fun g a ha =>
    hAG ▸ smul_mem_smul (mem_univ g) ha
  exact TopComb.exists_equivariant_extension_of_compactSpace ρ hρ hA hmem φ
    fun g a => hφ g a _ rfl

/-- **Exercise I.8** (p. 69). The Tietze–Gleason theorem (Theorem I.2.3) holds for a completely
regular space `X` and a compact invariant subspace `A`: for a compact group `G`, a representation
`ρ : G → GL(n, ℝ)` and an equivariant map `φ : A → ℝⁿ`, `φ(g(a)) = ρ(g) φ(a)`, there is an
equivariant extension `ψ : X → ℝⁿ` of `φ`. -/
theorem exercise_I_8 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] [CompletelyRegularSpace X] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hρ : Continuous ρ) (A : Set X)
    (hA : IsCompact A) (hAG : (univ : Set G) • A = A) (φ : C(A, Fin n → ℝ))
    (hφ : ∀ (g : G) (a b : A), (b : X) = g • (a : X) →
      φ b = (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec (φ a)) :
    ∃ ψ : C(X, Fin n → ℝ),
      (∀ (g : G) (x : X), ψ (g • x) = (ρ g : Matrix (Fin n) (Fin n) ℝ).mulVec (ψ x)) ∧
        ∀ a : A, ψ a = φ a := by
  have hmem : ∀ g : G, ∀ a ∈ A, g • a ∈ A := fun g a ha =>
    hAG ▸ smul_mem_smul (mem_univ g) ha
  exact TopComb.exists_equivariant_extension_of_isCompact ((Units.coeHom _).comp ρ)
    (Units.continuous_val.comp hρ) hA hmem φ fun g a => hφ g a _ rfl

/-! ### Section 3: orbits and orbit spaces -/

/-- **Theorem I.3.1(1)** (p. 38). For compact `G`, the orbit space `X/G` is Hausdorff. -/
theorem theorem_I_3_1_part1 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G] :
    T2Space (orbitRel.Quotient G X) :=
  TopComb.t2Space_orbitRel_quotient

/-- **Theorem I.3.1(2)** (p. 38). For compact `G`, the orbit projection `π : X → X/G` is closed. -/
theorem theorem_I_3_1_part2 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G] :
    IsClosedMap (Quotient.mk (orbitRel G X)) :=
  TopComb.isClosedMap_orbitRel_mk

/-- **Theorem I.3.1(3)** (p. 38). For compact `G`, the orbit projection `π : X → X/G` is proper:
`π⁻¹(K)` is compact for compact `K`. -/
theorem theorem_I_3_1_part3 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    (K : Set (orbitRel.Quotient G X)) (hK : IsCompact K) :
    IsCompact (Quotient.mk (orbitRel G X) ⁻¹' K) :=
  TopComb.isProperMap_orbitRel_mk.isCompact_preimage hK

/-- **Theorem I.3.1(4)** (p. 38). For compact `G`, `X` is compact if and only if `X/G` is
compact. -/
theorem theorem_I_3_1_part4 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G] :
    CompactSpace X ↔ CompactSpace (orbitRel.Quotient G X) :=
  TopComb.compactSpace_iff_orbitRel_quotient

/-- **Theorem I.3.1(5)** (p. 38). For compact `G`, `X` is locally compact if and only if `X/G` is
locally compact. -/
theorem theorem_I_3_1_part5 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G] :
    LocallyCompactSpace X ↔ LocallyCompactSpace (orbitRel.Quotient G X) :=
  TopComb.locallyCompactSpace_iff_orbitRel_quotient

/-- **Proposition I.3.2** (p. 39). For compact `G`, let `C ⊆ X` be closed and meet each orbit in
exactly one point. Then the map `σ : X/G → X` with `{σ(x*)} = G(x) ∩ C` is a cross section: it is
continuous and `π ∘ σ` is the identity. -/
theorem proposition_I_3_2 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    (C : Set X) (hC : IsClosed C) (h : ∀ x : X, ∃! c, c ∈ C ∧ c ∈ orbit G x) :
    ∃ σ : C(orbitRel.Quotient G X, X), (∀ q, Quotient.mk (orbitRel G X) (σ q) = q) ∧
      ∀ x : X, σ (Quotient.mk (orbitRel G X) x) ∈ orbit G x ∩ C :=
  TopComb.exists_continuous_section_of_isClosed hC h

/-- **Proposition I.3.2**, converse (p. 39). The image of a cross section `σ : X/G → X` is
closed. -/
theorem proposition_I_3_2_converse [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X]
    [CompactSpace G] (σ : C(orbitRel.Quotient G X, X))
    (hσ : ∀ q, Quotient.mk (orbitRel G X) (σ q) = q) : IsClosed (range σ) :=
  TopComb.isClosed_range_of_section σ hσ

/-- **Theorem I.3.3** (p. 39). Let a compact group `G` act on `X` and `Y`, let `C ⊆ X` be closed and
let `φ : C → Y` be a map with `φ(g(c)) = g(φ(c))` whenever `c` and `g(c)` lie in `C`. Then `φ`
extends uniquely to an equivariant map `φ' : G(C) → Y`. -/
theorem theorem_I_3_3 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (C : Set X) (hC : IsClosed C) (φ : C(C, Y))
    (hφ : ∀ (g : G) (c c' : C), (c' : X) = g • (c : X) → φ c' = g • φ c) :
    ∃! φ' : C(↥((univ : Set G) • C), Y),
      (∀ (g : G) (x y : ↥((univ : Set G) • C)), (y : X) = g • (x : X) → φ' y = g • φ' x) ∧
        ∀ (c : C) (x : ↥((univ : Set G) • C)), (x : X) = c → φ' x = φ c :=
  TopComb.existsUnique_equivariant_extension_of_isClosed hC φ fun g c _ => hφ g c _ rfl

/-- **Corollary I.3.4** (p. 40). Let a compact group `G` act on `X` and `Y`, let `C ⊆ X` be a cross
section of `π` (a closed set meeting each orbit in exactly one point, Proposition I.3.2) and let
`φ : C → Y` be a map with `G_c ⊆ G_{φ(c)}` for all `c ∈ C`. Then `φ` extends uniquely to an
equivariant map `X → Y`. -/
theorem corollary_I_3_4 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (C : Set X) (hC : IsClosed C) (hCs : ∀ x : X, ∃! c, c ∈ C ∧ c ∈ orbit G x) (φ : C(C, Y))
    (hφ : ∀ c : C, stabilizer G (c : X) ≤ stabilizer G (φ c)) :
    ∃! φ' : C(X, Y), (∀ (g : G) (x : X), φ' (g • x) = g • φ' x) ∧ ∀ c : C, φ' c = φ c :=
  TopComb.existsUnique_equivariant_extension_of_section hC hCs φ hφ

/-! ### Section 4: homogeneous spaces and orbit types -/

/-- **Proposition I.4.1** (p. 40). For compact `G`, the map `α_x : G ⧸ G_x → G(x)`, `g G_x ↦ g(x)`,
is a homeomorphism. -/
theorem proposition_I_4_1 [IsTopologicalGroup G] [T2Space G] [T2Space X]
    [ContinuousSMul G X] [CompactSpace G]
    (x : X) :
    ∃ α : G ⧸ stabilizer G x ≃ₜ orbit G x, ∀ g : G, (α (g : G ⧸ stabilizer G x) : X) = g • x :=
  ⟨TopComb.quotientStabilizerHomeomorphOrbit x, TopComb.quotientStabilizerHomeomorphOrbit_mk x⟩

/-- **Theorem I.4.2(1)** (p. 41). For compact `G` and closed subgroups `H`, `K`, there is an
equivariant map `G ⧸ H → G ⧸ K` if and only if `H` is conjugate to a subgroup of `K`. -/
theorem theorem_I_4_2_part1 [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (H K : Subgroup G)
    (_hH : IsClosed (H : Set G)) (_hK : IsClosed (K : Set G)) :
    Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) ↔ ∃ a : G, ∀ h ∈ H, a * h * a⁻¹ ∈ K :=
  TopComb.nonempty_equivariantMap_iff

/-- **Theorem I.4.2(2)** (p. 41). If `a H a⁻¹ ⊆ K`, then `R_a(g H) = g a⁻¹ K` is a well-defined
equivariant map `R_a : G ⧸ H → G ⧸ K` (`TopComb.homogeneousMap H K a ha`). -/
theorem theorem_I_4_2_part2 [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (H K : Subgroup G)
    (_hH : IsClosed (H : Set G)) (_hK : IsClosed (K : Set G)) (a : G)
    (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) :
    ∃ R : EquivariantMap G (G ⧸ H) (G ⧸ K), ∀ g : G, R (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ K) :=
  ⟨TopComb.homogeneousMap H K a ha, TopComb.homogeneousMap_mk a ha⟩

/-- **Theorem I.4.2(3)** (p. 41). Every equivariant map `G ⧸ H → G ⧸ K` has the form `R_a` for some
`a ∈ G` with `a H a⁻¹ ⊆ K`. -/
theorem theorem_I_4_2_part3 [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (H K : Subgroup G)
    (_hH : IsClosed (H : Set G)) (_hK : IsClosed (K : Set G))
    (f : EquivariantMap G (G ⧸ H) (G ⧸ K)) :
    ∃ a : G, (∀ h ∈ H, a * h * a⁻¹ ∈ K) ∧ ∀ g : G, f (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ K) := by
  obtain ⟨a, ha, rfl⟩ := TopComb.exists_eq_homogeneousMap f
  exact ⟨a, ha, TopComb.homogeneousMap_mk a ha⟩

/-- **Theorem I.4.2(4)** (p. 41). `R_a = R_b` if and only if `a b⁻¹ ∈ K`. -/
theorem theorem_I_4_2_part4 [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (H K : Subgroup G)
    (_hH : IsClosed (H : Set G)) (_hK : IsClosed (K : Set G)) (a b : G)
    (ha : ∀ h ∈ H, a * h * a⁻¹ ∈ K) (hb : ∀ h ∈ H, b * h * b⁻¹ ∈ K) :
    TopComb.homogeneousMap H K a ha = TopComb.homogeneousMap H K b hb ↔ a * b⁻¹ ∈ K :=
  TopComb.homogeneousMap_eq_iff ha hb

/-- **Corollary I.4.3**, first sentence (p. 41). For compact `G` and closed `H`, every equivariant
map `G ⧸ H → G ⧸ H` is right translation `R_a` by an element `a ∈ N(H)` and is an equivalence of
`G`-spaces. -/
theorem corollary_I_4_3_selfMap [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (f : EquivariantMap G (G ⧸ H) (G ⧸ H)) :
    ∃ a ∈ Subgroup.normalizer (H : Set G),
      (∀ g : G, f (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ H)) ∧
        ∃ e : EquivariantHomeomorph G (G ⧸ H) (G ⧸ H), ⇑e = ⇑f :=
  TopComb.exists_mem_normalizer_of_equivariantMap hH f

/-- **Corollary I.4.3** (p. 41). For compact `G` and closed `H`, `a ↦ R_a` induces an isomorphism of
`N(H) ⧸ H` onto the group `Homeo_G(G ⧸ H)` of self-equivalences of the `G`-space `G ⧸ H`
(`TopComb.equivariantHomeomorphSubgroup`), and this isomorphism is a homeomorphism for the
compact-open topology: composed with `Homeo_G(G ⧸ H) → C(G ⧸ H, G ⧸ H)` it is a topological
embedding. -/
theorem corollary_I_4_3 [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    ∃ Φ : Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G)) ≃*
        TopComb.equivariantHomeomorphSubgroup G (G ⧸ H),
      (∀ (a : Subgroup.normalizer (H : Set G)) (g : G),
        (Φ a : G ⧸ H ≃ₜ G ⧸ H) (g : G ⧸ H) = ((g * (a : G)⁻¹ : G) : G ⧸ H)) ∧
      IsEmbedding fun q => ((Φ q : G ⧸ H ≃ₜ G ⧸ H) : C(G ⧸ H, G ⧸ H)) :=
  ⟨TopComb.normalizerQuotientMulEquiv hH, fun _ _ => rfl,
    TopComb.isEmbedding_normalizerQuotientMulEquiv hH⟩

/-- **Corollary I.4.4** (p. 42). For compact `G` and closed `H`, `K`: if there are equivariant maps
`G ⧸ H → G ⧸ K` and `G ⧸ K → G ⧸ H`, then each is an equivalence and `H` is conjugate to `K`. -/
theorem corollary_I_4_4 [IsTopologicalGroup G] [T2Space G] [CompactSpace G] (H K : Subgroup G)
    (hH : IsClosed (H : Set G)) (_hK : IsClosed (K : Set G))
    (f : EquivariantMap G (G ⧸ H) (G ⧸ K)) (f' : EquivariantMap G (G ⧸ K) (G ⧸ H)) :
    (∃ e : EquivariantHomeomorph G (G ⧸ H) (G ⧸ K), ⇑e = ⇑f) ∧
      (∃ e : EquivariantHomeomorph G (G ⧸ K) (G ⧸ H), ⇑e = ⇑f') ∧
        ∃ a : G, H.map (MulAut.conj a).toMonoidHom = K :=
  TopComb.equivariantHomeomorph_of_equivariantMap_of_equivariantMap hH f f'

/-! ### Exercises 5, 10 and 11: orbit structures and pull-backs -/

open TopComb in
/-- **Exercise I.5**, first part (p. 68). For a compact group `G`, a `G`-space `X` and a map
`f : Y → X/G`, the orbit structure of the `G`-space `f*X` is canonically equivalent to
`τ ∘ f : Y → 𝒪_G`: the canonical homeomorphism `(f*X)/G ≈ Y` carries the orbit structure of
`f*X` to `τ ∘ f`. -/
theorem exercise_I_5_part1 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : C(Y, orbitRel.Quotient G X)) :
    PreservesOrbitStructure G (orbitStructure G) (orbitStructure G ∘ f)
      (Pullback.orbitHomeomorph f) := fun q =>
  (Pullback.orbitStructure_eq q).symm

open TopComb in
/-- **Exercise I.5**, second part (p. 68). For a compact group `G`, an equivariant map
`f : X₁ → X₂` of `G`-spaces preserves the orbit structure (its induced map `X₁/G → X₂/G` does) if
and only if its restriction to each orbit of `X₁` is a homeomorphism onto its image in `X₂`. -/
theorem exercise_I_5_part2 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G X Y) :
    PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
        (orbitSpaceMap f f.map_smul) ↔
      ∀ x : X, IsEmbedding fun y : orbit G x => f (y : X) :=
  preservesOrbitStructure_iff_forall_isEmbedding f.continuous f.map_smul

open TopComb in
/-- **Exercise I.10** (p. 69). For a compact group `G`, an equivariant orbit structure preserving
map `f : X → Y` of `G`-spaces is open if and only if the induced map `f' : X/G → Y/G` is open. -/
theorem exercise_I_10 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G X Y)
    (hf : PreservesOrbitStructure G (orbitStructure G) (orbitStructure G)
      (orbitSpaceMap f f.map_smul)) :
    IsOpenMap f ↔ IsOpenMap (orbitSpaceMap f f.map_smul) :=
  ⟨isOpenMap_orbitSpaceMap f.map_smul, isOpenMap_of_isOpenMap_orbitSpaceMap f.continuous
    f.map_smul fun x => ((preservesOrbitStructure_iff_stabilizer_eq f.map_smul).1 hf x).le⟩

open TopComb in
/-- **Exercise I.11** (p. 69). For a compact group `G` and a `G`-space `X`, an equivariant map
`f : X → X` with `π ∘ f = π` is an equivalence of `G`-spaces. -/
theorem exercise_I_11 [IsTopologicalGroup G] [T2Space G] [T2Space X] [ContinuousSMul G X]
    [CompactSpace G] (f : EquivariantMap G X X)
    (hf : ∀ x, Quotient.mk (orbitRel G X) (f x) = Quotient.mk (orbitRel G X) x) :
    ∃ e : EquivariantHomeomorph G X X, ⇑e = ⇑f :=
  exists_equivariantHomeomorph_of_orbitRel_mk_eq f hf

end CompactTransformationGroups
