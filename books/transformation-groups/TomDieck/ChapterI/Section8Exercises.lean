module

public import TopComb.TransformationGroups.BundleExercises.GraphSubgroups
public import TopComb.TransformationGroups.BundleExercises.HomomorphismBundles
public import TopComb.TransformationGroups.BundleExercises.PrincipalSubgroups
public import TopComb.TransformationGroups.FreeActionBundle

/-!
# Chapter I, Section 8: exercises

Exercises of (8.22) of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 65–66).

* `exercise_I_8_22_1`: conjugacy of homotopic homomorphisms from the homotopy theorem (8.15);
* `exercise_I_8_22_2`: a numerable principal bundle is universal if and only if its total space is
  contractible;
* `exercise_I_8_22_3`: the orbit map of a space with one orbit type;
* `exercise_I_8_22_4`: `E(𝔉)` as a model for `E(Γ, α, G)`;
* `exercise_I_8_22_7`: when `G → G/H` is an `H`-principal bundle;
* `exercise_I_8_22_8_i`, `exercise_I_8_22_8_ii`, `exercise_I_8_22_8_iii`: the bundles `E → E/H`
  and `E/H → B`.

Groups act from the left; a right action is read through inverses. So `H` acts on `G` by
`h · g = g h⁻¹` (`TopComb.cosetRightAction H`) in the bundle `G → G/H`. A principal `G`-bundle is a
map `p` with `TopComb.HasEquivariantCharts G p`, and it is numerable if its total space has a
`G`-map to Milnor's `EG` (`TopComb.MilnorJoin.IsNumerablePrincipal`).
-/

public section

noncomputable section

open Set Topology MulAction TopComb TopComb.MilnorJoin TopComb.TwistedBundle SemidirectProduct

open scoped ContDiff Manifold unitInterval

namespace TomDieck

/-- **Exercise I.(8.22) 1** (p. 65). Exercise 1 of (5.18) as a special case of (8.15): the
projection `I × K → I`, with `H` acting by `γ (t, x) = (t, x h(γ, t)⁻¹)`, is a numerable
`(H, K)`-bundle, and (8.15) applied to it gives `c ∈ K` with `h(γ, 0) = c h(γ, 1) c⁻¹`. -/
theorem exercise_I_8_22_1 {H K : Type*} [Group H] [Group K] [TopologicalSpace H]
    [TopologicalSpace K] [IsTopologicalGroup H] [IsTopologicalGroup K] [CompactSpace H]
    [CompactSpace K] (hH : TopologicalGroup.IsFiniteDimRealLieGroup H)
    (hK : TopologicalGroup.IsFiniteDimRealLieGroup K) (h : I → H →* K)
    (hh : Continuous fun z : H × I => h z.2 z.1) :
    (letI := cylinderLeftAction K
     letI := cylinderHomAction h
     letI := intervalTrivialAction H
     ∃ b : IsTwistedBundle (1 : H →* MulAut K) (Prod.fst : I × K → I), b.IsNumerable) ∧
      ∃ c : K, ∀ γ : H, h 0 γ = c * h 1 γ * c⁻¹ :=
  ⟨exists_isNumerable_homomorphismBundle hH hK h hh,
    exists_conj_of_homotopy_of_transport hH hK h hh⟩

section Principal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E : Type*}
  [TopologicalSpace E] [MulAction G E]

/-- **Exercise I.(8.22) 2, last statement** (p. 65). A numerable principal `G`-bundle `E → B` is
universal if and only if `E` is contractible. -/
theorem exercise_I_8_22_2 [ContinuousSMul G E] (hE : IsNumerablePrincipal G E) :
    IsUniversalPrincipal G E ↔ ContractibleSpace E := by
  rw [isUniversalPrincipal_iff, and_iff_right hE]

variable {H : Subgroup G}

/-- **Exercise I.(8.22) 7** (p. 65). `G → G/H` is an `H`-principal bundle if and only if it has a
local section. -/
theorem exercise_I_8_22_7 :
    letI := cosetRightAction H
    HasEquivariantCharts H (QuotientGroup.mk : G → G ⧸ H) ↔ TwistedProduct.HasLocalSection H :=
  hasEquivariantCharts_coset_iff

/-- **Exercise I.(8.22) 8 (i)** (p. 65). Let `G → G/H` have a local section and let `E → B` be a
`G`-principal bundle. Then `E → E/H` is an `H`-principal bundle. -/
theorem exercise_I_8_22_8_i {B : Type*} [TopologicalSpace B] {p : E → B}
    (hs : TwistedProduct.HasLocalSection H) (hp : HasEquivariantCharts G p) :
    HasEquivariantCharts H (Quotient.mk (orbitRel H E)) :=
  hp.restrictSubgroup hs

/-- **Exercise I.(8.22) 8 (ii)** (p. 66). If the principal bundle `E → B` is numerable and
`G → G/H` is numerable, then `E → E/H` is numerable. -/
theorem exercise_I_8_22_8_ii (hE : IsNumerablePrincipal G E)
    (hG : letI := cosetRightAction H; IsNumerablePrincipal H G) : IsNumerablePrincipal H E :=
  hE.restrictSubgroup (isNumerablePrincipal_coset_iff.1 hG)

/-- **Exercise I.(8.22) 8 (iii)** (p. 66). If `E → B` is universal and `G → G/H` is numerable, then
`E → E/H` is universal. The map `E/H → B` is a fibre bundle with fibre `G/H` and structure group
`G`. -/
theorem exercise_I_8_22_8_iii [ContinuousSMul G E] {B : Type*} [TopologicalSpace B] {p : E → B}
    (hp : HasEquivariantCharts G p) (hE : IsUniversalPrincipal G E)
    (hG : letI := cosetRightAction H; IsNumerablePrincipal H G) :
    IsUniversalPrincipal H E ∧
      IsStructureBundle (fun (q : G ⧸ H) (g : G) => g⁻¹ • q) (orbitQuotientProj H hp.proj_smul)
        (orbitQuotientCharts (H := H) hp) :=
  ⟨hE.restrictSubgroup (isNumerablePrincipal_coset_iff.1 hG), hp.isStructureBundle_orbitQuotient⟩

end Principal

/-- **Exercise I.(8.22) 3** (p. 65). Let `X` be a completely regular (Hausdorff) `G`-space, `G` a
compact Lie group, and let all orbits of `X` be isomorphic to `G/H`. Then `X → X/G` is a fibre
bundle with fibre `G/H` and structure group `NH/H`, acting on `G/H` from the right. -/
theorem exercise_I_8_22_3 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Type*} [TopologicalSpace M] (J : ModelWithCorners ℝ V M)
    {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup J ∞ G] [CompactSpace G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompletelyRegularSpace X]
    [T2Space X] {H : Subgroup G} (hX : ∀ x : X, IsOrbitOfType (orbit G x) H) :
    IsStructureBundle (fun (q : G ⧸ H) (k : NormalizerQuotient H) => rightTranslate k q)
      (Quotient.mk (orbitRel G X)) (orbitCharts G X H) :=
  isStructureBundle_orbitMap_of_lieGroup J hX

/-- **Exercise I.(8.22) 4** (p. 65). Let `Γ` and `G` be compact Lie groups and let `𝔉` be the family
of the closed subgroups `H` of `Γ ×_α G` for which `G` acts freely on `(Γ ×_α G)/H`. Then `E(𝔉)` is
a model for `E(Γ, α, G)`: the orbit map `E(𝔉) → E(𝔉)/G` is a universal `(Γ, α, G)`-bundle. For the
group `G` it is enough here that it is compact and Hausdorff. -/
theorem exercise_I_8_22_4 {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G] [CompactSpace Γ]
    [CompactSpace G] [T2Space G] (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {α : Γ →* MulAut G} (hα : Continuous fun z : Γ × G => α z.1 z.2)
    {𝔉 : Set (Subgroup (G ⋊[α] Γ))} (h𝔉 : ∀ H, H ∈ 𝔉 ↔ IsClosed (H : Set (G ⋊[α] Γ)) ∧
      ∀ (g : G) (x : (G ⋊[α] Γ) ⧸ H), (inl g : G ⋊[α] Γ) • x = x → g = 1) :
    letI := leftAction α (FamilyClassifyingSpace 𝔉)
    letI := rightAction α (FamilyClassifyingSpace 𝔉)
    letI := orbitBaseAction (smul_twist (α := α) (X := FamilyClassifyingSpace 𝔉))
    ∃ h : IsTwistedBundle α (Quotient.mk (orbitRel G (FamilyClassifyingSpace 𝔉))),
      h.IsUniversal := by
  obtain rfl : 𝔉 = graphFamily α := by
    ext H
    rw [h𝔉, mem_graphFamily_iff_free hΓ hα]
  exact isUniversal_familyClassifyingSpace hα

end TomDieck
