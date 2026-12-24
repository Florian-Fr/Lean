module

public import TomDieck.ChapterII.Section7Splitting
public import TopComb.EquivariantHomotopy.StableStemSplitting.FreePowers
public import TopComb.EquivariantHomotopy.StableStemSplitting.GSetBasis
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemModule
public import TopComb.EquivariantHomotopy.StableStemSplitting.Transfer

/-!
# tom Dieck, Chapter II, Section 8: the splitting of `ω₀ᴳ` and the elements `x_H`

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, pp. 156–158, for a
finite group `G`.

For a subgroup `H` of `G` let `W = NH/H` (`TopComb.NormalizerQuotient H`), and let `EW` be a
classifying space of the family `{1}` of subgroups of `W`. The splitting (8.1) is the case `X = S⁰`,
`n = 0` of Theorem (7.7).

**The two forms of** `ω₀ᴳ`. Theorem (7.7) is stated with `S⁰ = pt⁺` (`TopComb.ZeroSphere`), and the
ring `ω₀ᴳ` of (8.4) is `TopComb.StableStem G`, where `S⁰ = {0, ∞}` is the sphere of the zero
representation. The isomorphism between them is `TopComb.zeroStemEquiv G`; it sends the class of the
identity to `1`. The maps `ζ_H` for `X = S⁰` with values in the ring are `TomDieck.zeta_II_8`.

**The element** `1_H ∈ ω₀ᵂ(EW⁺)` is `TopComb.freeUnit e`, for a point `e ∈ EW`. It does not depend
on `e` (`TomDieck.unit_II_8_2_unique`).

**Exercises (8.13), 7–9**, p. 160. Exercises 7 and 8 are stated for finite `G`-sets, the
`G`-complexes of dimension zero with finitely many cells; Exercise 9 is stated for the groups
`ω₀ᴳ(X; Y)`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TopComb
open scoped DirectSum

namespace TomDieck

universe u v w

/-! ### The splitting of `ω₀ᴳ`, p. 156 -/

section Splitting

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The map** `ζ_H : ω₀ᵂ(EW⁺) → ω₀ᴳ`, `W = NH/H`, of (8.1): the map `ζ_H` of p. 153 for `X = S⁰`
and `n = 0`, where `EW⁺ = EW⁺ ∧ (S⁰)^H`, with values in the ring `ω₀ᴳ`. -/
def zeta_II_8 (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW] :
    StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := EW)) →+ StableStem G :=
  (zeroStemEquiv G).toAddMonoidHom.comp
    ((zeta_II_7 (ZeroSphere.fix.{u} G) H EW (.ofNat 0) : StableClasses _ _ →+ _).comp
      (halfSmashZeroSphereEquiv H EW).toAddMonoidHom)

/-- The map `ζ_H` for `X = S⁰` in terms of the map `ζ_H` of Section 7. -/
theorem zeta_II_8_apply (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
    (z : StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := EW))) :
    zeta_II_8 H EW z = zeroStemEquiv G (zeta_II_7 (ZeroSphere.fix.{u} G) H EW (.ofNat 0)
      (halfSmashZeroSphereEquiv H EW z)) := rfl

/-- The map `ζ_H` for `X = S⁰` is the map `TopComb.stemSplitting` of the library. -/
theorem zeta_II_8_eq (H : Subgroup G) (EW : Type u) [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW] :
    zeta_II_8 H EW = stemSplitting H EW :=
  AddMonoidHom.ext fun z ↦ congrArg (fun F : GradedStableClasses _ _ (.ofNat 0) →+ _ ↦
    zeroStemEquiv G (F (halfSmashZeroSphereEquiv H EW z)))
      (zeta_II_7_eq (ZeroSphere.fix.{u} G) H EW (.ofNat 0))

variable {J : Type w} {H : J → Subgroup G} (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- **Display II(8.1)**, p. 156, for a finite group `G`, in terms of elements: if `H j`, `j ∈ J`, is
a complete set of representatives of the conjugacy classes of subgroups of `G`, then each element
of `ω₀ᴳ` is `∑ ζ_H(a_H)` for exactly one family of elements `a_H ∈ ω₀^{WH}(EWH⁺)`. -/
theorem display_II_8_1_elements [Fintype J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    (z : StableStem G) :
    ∃! a : ∀ j, StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
      (AddBasepoint.smul_base (G := NormalizerQuotient (H j)) (Z := EW j)),
        ∑ j, zeta_II_8 (H j) (EW j) (a j) = z := by
  simp only [zeta_II_8_eq]
  exact (bijective_sum_stemSplitting EW hH hEW).existsUnique z

/-- **Display II(8.1)**, p. 156, for a finite group `G`: the map
`(ζ_H) : ⨁_{(H)} ω₀^{WH}(EWH⁺) → ω₀ᴳ` is an isomorphism. -/
theorem display_II_8_1 [DecidableEq J] (hH : IsConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) :
    Function.Bijective (DirectSum.toAddMonoid (fun j ↦ zeta_II_8 (H j) (EW j)) :
      (⨁ j, StableClasses (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (AddBasepoint.smul_base (G := NormalizerQuotient (H j)) (Z := EW j))) →+
          StableStem G) := by
  simp only [zeta_II_8_eq]
  exact bijective_toAddMonoid_stemSplitting EW hH hEW

end Splitting

/-! ### The summands, p. 156 -/

section Summands

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The definition of** `1_H`, p. 157: the element `1_H` is the image of the class of the identity
under `ω₀ → ω₀ᵂ(W⁺) → ω₀ᵂ(EW⁺)`. The first map is the extension homomorphism (6.13) for the trivial
subgroup of `W`, with `W₊ ∧ S⁰ = W⁺`; the second one is induced by `W → EW`, `w ↦ we`. -/
theorem unit_II_8_2 (H : Subgroup G) {EW : Type} [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] (e : EW) :
    freeUnit.{0} (W := NormalizerQuotient H) e = StableClasses.map (.id _ _) (freeOrbitMap e)
      (StableClasses.orbitExtension (ZeroSphere.fix.{0} (NormalizerQuotient H)) isOrbitPoint_one
        (StableClasses.classOfMap _ _ (.id (⊥ : Subgroup (NormalizerQuotient H)) _))) := rfl

/-- The element `1_H ∈ ω₀ᵂ(EW⁺)` does not depend on the point `e` of `EW`. -/
theorem unit_II_8_2_unique (H : Subgroup G) {EW : Type} [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
    (hEW : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW) (e e' : EW) :
    freeUnit.{0} (W := NormalizerQuotient H) e = freeUnit.{0} (W := NormalizerQuotient H) e' :=
  IsFamilyClassifying.freeUnit_eq hEW e e'

/-- **Proposition II(8.2)**, p. 156, for a finite group `G`, that is, in the case `dim WH = 0`: the
group `ω₀ᵂ(EW⁺)`, `W = NH/H`, is infinite cyclic, and `1_H` is a generator. -/
theorem proposition_II_8_2 (H : Subgroup G) {EW : Type} [TopologicalSpace EW]
    [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW]
    (hEW : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} EW) (e : EW) :
    ∃ φ : ℤ ≃+ StableClasses (ZeroSphere.fix.{0} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := EW)),
        ∀ n : ℤ, φ n = n • freeUnit.{0} (W := NormalizerQuotient H) e :=
  ⟨freeUnitEquiv H hEW e, freeUnitEquiv_apply H hEW e⟩

/-- **The nonequivariant group** `ω₀ ≅ ℤ`, p. 157: for the group with one element `ω₀ᴳ` is infinite
cyclic, and the class of the identity is a generator. -/
theorem proposition_II_8_2_trivial {G : Type} [Group G] [Subsingleton G] :
    Function.Bijective fun n : ℤ ↦ n • (1 : StableStem G) := by
  have : Finite G := inferInstance
  exact bijective_zsmul_one_stableStem

end Summands

/-- **Display II(8.3)**, p. 156, for a finite group `W`, where the tangent space `M` is zero: for
each integer `q` the groups `ω_qᵂ((W^{p+1})⁺)`, with the diagonal action, and `ω_q((W^p)⁺)` are
isomorphic. The isomorphism is the inverse of (6.14) for the trivial subgroup of `W`, together with
the homeomorphisms `W₊ ∧ (W^p)⁺ ≅ (W × W^p)⁺`, `[w, y] ↦ (w, w y)`, see
`TopComb.freeProductEquiv_apply`, and `W × W^p ≅ W^{p+1}`, `(w, y) ↦ (w, y_1, …, y_p)`. The group on
the right hand side is the equivariant one for the trivial subgroup of `W`. -/
theorem display_II_8_3 {W : Type u} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
    (p : ℕ) (q : ℤ) : ∃ φ : GradedStableClasses (ZeroSphere.fix.{u} W)
      (AddBasepoint.smul_base (G := W) (Z := Fin (p + 1) → W)) q ≃+
        GradedStableClasses (resFix (⊥ : Subgroup W) (ZeroSphere.fix.{u} W))
          (resFix (⊥ : Subgroup W) (AddBasepoint.smul_base (G := W) (Z := Fin p → W))) q,
    ∀ z, φ.symm z = gradedMapHom (.id W _) (AddBasepoint.map (consPower W p)) q
      (freeProductEquiv (Fin p → W) (ZeroSphere.fix.{u} W) q z) :=
  ⟨freePowerEquiv (ZeroSphere.fix.{u} W) p q, fun _ ↦ rfl⟩

/-! ### The basis `(x_H)` and the index, pp. 156–158 -/

section Basis

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The basis** `(x_H)` **of** `ω₀ᴳ`, p. 156, for a finite group `G`: the elements
`x_H = ζ_H(1_H)`, where `H` runs through a complete set of representatives of the conjugacy classes
of subgroups of `G`, form a basis of the abelian group `ω₀ᴳ`. -/
theorem basis_II_8 {J : Type*} {H : J → Subgroup G} (hH : IsConjugacyRepresentatives H)
    {EW : J → Type} [∀ j, TopologicalSpace (EW j)]
    [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
    [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)] (e : ∀ j, EW j) :
    ∃ b : Basis J ℤ (StableStem G), ∀ j,
      b j = zeta_II_8 (H j) (EW j) (freeUnit.{0} (W := NormalizerQuotient (H j)) (e j)) :=
  ⟨hH.stemIndexBasis, fun j ↦ by rw [zeta_II_8_eq, hH.stemIndexBasis_eq_stemSplitting e]⟩

variable (H : Subgroup G) {EW : Type} [TopologicalSpace EW]
  [MulAction (NormalizerQuotient H) EW] [ContinuousSMul (NormalizerQuotient H) EW] (e : EW)

/-- **Proposition II(8.5)**, p. 157, for a finite group `G`: the image of `1_H ∈ ω₀^{WH}(EWH⁺)`
under `ζ_H` is the index `I(G/H)`. -/
theorem proposition_II_8_5 :
    zeta_II_8 H EW (freeUnit.{0} (W := NormalizerQuotient H) e) = stemIndex G (G ⧸ H) := by
  rw [zeta_II_8_eq, stemSplitting_freeUnit]

/-- **The isomorphism** `I : A(G) → ω₀ᴳ` of (8.4) sends the class of `G/H` to `x_H = ζ_H(1_H)`,
p. 157. -/
theorem display_II_8_4_basis : burnsideStemEquiv G (BurnsideRing.classOf (G ⧸ H)) =
    zeta_II_8 H EW (freeUnit.{0} (W := NormalizerQuotient H) e) := by
  rw [zeta_II_8_eq, burnsideStemEquiv_quotient H e]

end Basis

/-! ### The transfer map, pp. 157–158 -/

section Transfer

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- **The transfer map**, p. 157, for a finite `G`-set `S ⊆ V` in place of the manifold `M`: the
composite of the transfer map `S^V → S^V ∧ S⁺` with the projection `S^V ∧ S⁺ → S^V` represents the
index `I(S)`. The representation `V` is complex and has a non-zero fixed vector. -/
theorem transfer_II_8_projection {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    [MulAction G S] [Finite S] (a : SeparatedPoints G S V)
    (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) :
    zeroStemEquiv G (StableClasses.map (.id G _) (AddBasepoint.toZeroSphere.{0} G S)
      a.transferClass) = stemIndex G S :=
  a.zeroStemEquiv_map_transferClass hV

/-- **The representative of** `1_H`, p. 158: for an embedding of the orbit `W = NH/H` in a complex
representation `U` of `W` the element `1_H` is represented by the composite
`S^U → S^U ∧ W⁺ → S^U ∧ EW⁺` of the transfer map and the map of `W → EW`, `w ↦ we`. -/
theorem transfer_II_8_unit (H : Subgroup G) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [DistribMulAction (NormalizerQuotient H) U]
    [SMulCommClass (NormalizerQuotient H) ℂ U]
    (a : SeparatedPoints (NormalizerQuotient H) (NormalizerQuotient H) U) {EW : Type}
    [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW] (e : EW) :
    StableClasses.map (.id _ _) (freeOrbitMap e) a.transferClass =
      freeUnit.{0} (W := NormalizerQuotient H) e :=
  a.map_transferClass_eq_freeUnit e

/-- **The representative of** `ζ_H(1_H)`, p. 158: for each embedding of `G/H` in a complex
representation `V` the element `ζ_H(1_H)` is represented by the composite
`S^V → S^V ∧ (G/H)⁺ → S^V` of the transfer map of `G/H` and the projection. -/
theorem transfer_II_8_5 (H : Subgroup G) (a : SeparatedPoints G (G ⧸ H) V) {EW : Type}
    [TopologicalSpace EW] [MulAction (NormalizerQuotient H) EW]
    [ContinuousSMul (NormalizerQuotient H) EW] (e : EW) :
    zeta_II_8 H EW (freeUnit.{0} (W := NormalizerQuotient H) e) =
      zeroStemEquiv G (StableClasses.map (.id G _) (AddBasepoint.toZeroSphere.{0} G (G ⧸ H))
        a.transferClass) := by
  rw [zeta_II_8_eq, stemSplitting_freeUnit_eq_transferClass H a e]

end Transfer

/-! ### Exercises (8.13), p. 160 -/

section Exercises

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **The transfer homomorphism** `tr_H : ω₀ᴴ → ω₀ᴳ((G/H)⁺)` of II(8.13), Exercise 7: the element
`x(f) ∈ ω₀ᴳ(X⁺)` of a `G`-map `f : G/H → X`, `f(g) = gx`, is `f_* tr_H(1)`. Here `tr_H` is the
extension homomorphism (6.13). -/
theorem element_II_8_13_7 {X : Type*} [TopologicalSpace X]
    [MulAction G X] (H : Subgroup G) (x : X) (hx : ∀ h ∈ H, h • x = x) :
    pointClass.{0} H x hx = StableClasses.map (.id G _)
      ((isOrbitPoint_quotient H).lift AddBasepoint.smul_base (Sum.inl x)
        fun h hh ↦ congrArg Sum.inl (hx h hh))
      (StableClasses.orbitExtension (ZeroSphere.fix.{0} G) (isOrbitPoint_quotient H)
        (StableClasses.classOfMap _ _ (.id H _))) := rfl

/-- **Exercise II(8.13), 7**, p. 160, for a finite `G`-set `X`: the group `ω₀ᴳ(X⁺)` is free abelian
on the elements `x(f)`, where `f : G/K_a → X`, `f(g) = g x_a`, runs through representatives of the
isomorphism classes of objects of `π₀(G, X)`. -/
theorem exercise_II_8_13_7 {X : Type*} [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] {A : Type*} {K : A → Subgroup G} {x : A → X} (hx : IsObjectRepresentatives K x) :
    ∃ b : Basis A ℤ (StableClasses (ZeroSphere.fix.{0} G)
      (AddBasepoint.smul_base (G := G) (Z := X))),
        ∀ a, b a = pointClass.{0} (K a) (x a) (hx.smul_eq a) :=
  ⟨hx.pointBasis, hx.pointBasis_apply⟩

/-- The isomorphism `ω₀ᴳ((G/H)⁺; (G/K)⁺) ≅ ω₀ᴴ((G/K)⁺)` of II(8.13), Exercise 8: restriction to `H`
followed by the map induced by the inclusion `S⁰ → (G/H)⁺` of the point `eH`. -/
theorem isomorphism_II_8_13_8 (H K : Subgroup G) :
    ∃ φ : StableClasses (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
      (AddBasepoint.smul_base (G := G) (Z := G ⧸ K)) ≃+
        StableClasses (resFix H (ZeroSphere.fix.{0} G))
          (resFix H (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))),
      ∀ z, φ z = StableClasses.map (orbitPointMap (isOrbitPoint_quotient H).smul_eq)
        (.id H _) (StableClasses.res H z) :=
  ⟨StableClasses.orbitSourceEquiv (isOrbitPoint_quotient H) AddBasepoint.smul_base,
    StableClasses.orbitSourceEquiv_apply (isOrbitPoint_quotient H) AddBasepoint.smul_base⟩

/-- **Exercise II(8.13), 8**, p. 160: a `ℤ`-basis of the group `ω₀ᴳ((G/H)⁺; (G/K)⁺)` of stable
`G`-maps `G/H → G/K`. Let `(L_a, x_a)`, `a ∈ A`, be representatives of the pairs of a subgroup
`L ≤ H` and a point `x ∈ (G/K)^L` up to conjugation by `H`. The member `a` of the basis corresponds
to the element `x(f_a) ∈ ω₀ᴴ((G/K)⁺)`, `f_a : H/L_a → G/K`, `h ↦ h x_a`, of Exercise 7. -/
theorem exercise_II_8_13_8 (H K : Subgroup G) {A : Type*} {L : A → Subgroup H} {x : A → G ⧸ K}
    (hx : IsObjectRepresentatives (G := H) L x) :
    ∃ b : Basis A ℤ (StableClasses (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
      (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))), ∀ a,
        (StableClasses.map (orbitPointMap.{0} (isOrbitPoint_quotient H).smul_eq) (.id H _)
          (StableClasses.res H (b a)) : StableClasses (ZeroSphere.fix.{0} H)
            (AddBasepoint.smul_base (G := H) (Z := G ⧸ K))) =
              pointClass.{0} (L a) (x a) (hx.smul_eq a) :=
  ⟨hx.orbitMapBasis, hx.map_res_orbitMapBasis⟩

end Exercises

section Modules

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **Exercise II(8.13), 9**, p. 160, first part: the group `ω₀ᴳ(X; Y)` is a module over the ring
`ω₀ᴳ`. The product of the class of `f : S^U → S^U` and the class of `F : S^V ∧ X → S^V ∧ Y` is
represented by the smash product `f ∧ F = (f ∧ id) ∘ (id ∧ F)`, for `U ⊕ V ≅ W`. -/
theorem exercise_II_8_13_9 {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
    [SMulCommClass G ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W] (φ : (U × V) ≃ₗ[ℂ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G U) (c : RepClasses hx₀ hy₀ V) :
    letI : Module (StableStem G) (StableClasses hx₀ hy₀) := StableClasses.stemModule
    stemClass f • (stableClass c : StableClasses hx₀ hy₀) =
      stableClass (sphereActLeft (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞))
        (stab φ hφ c)) :=
  stemSMul_smash φ hφ f c

/-- The maps `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')` induced by pointed `G`-maps are linear for the module
structures of Exercise 9. -/
theorem linearity_II_8_13_9 {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
    {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
    {hy₀' : ∀ g : G, g • y₀' = y₀'} (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (a : StableStem G) (z : StableClasses hx₀ hy₀) :
    letI : Module (StableStem G) (StableClasses hx₀ hy₀) := StableClasses.stemModule
    letI : Module (StableStem G) (StableClasses hx₀' hy₀') := StableClasses.stemModule
    (StableClasses.map α β (a • z) : StableClasses hx₀' hy₀') = a • StableClasses.map α β z :=
  StableClasses.map_stemSMul α β a z

/-- For `X = Y = S⁰` the module structure of Exercise 9 is the product of the ring `ω₀ᴳ`. -/
theorem product_II_8_13_9 (a b : StableStem G) : StableClasses.stemSMul a b = a * b :=
  stemSMul_eq_mul a b

end Modules

end TomDieck
