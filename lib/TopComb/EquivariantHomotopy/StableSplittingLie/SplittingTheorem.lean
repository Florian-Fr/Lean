module

public import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSplittingLie

/-!
# The splitting theorem for compact Lie groups

Let `G` be a compact Lie group with a complete set `H_j`, `j ∈ J`, of representatives of the
conjugacy classes of closed subgroups, `W_j = NH_j/H_j`, and let `EW_j` be classifying spaces of the
trivial families of `W_j`. For a pointed Hausdorff `G`-space `X` and `n ∈ ℤ` the sum of the maps
`ζ_j` (`TopComb.weylSplittingSumLie`)

`⨁_j ω_n^{W_j}(EW_j⁺ ∧ X^{H_j}) → ω_nᴳ(X)`

is an isomorphism (`TopComb.bijective_weylSplittingSumLie`). This is Theorem II.(7.7) of T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, p. 154. It is the case of the family of all closed
subgroups in `TopComb.familySplits_isClosed`, for which a point is a classifying space.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold DirectSum

namespace TopComb

universe u v w

/-- A point is a classifying space for the family of all closed subgroups. -/
theorem isFamilyClassifying_isClosed_punit (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsFamilyClassifying (G := G) {L : Subgroup G | IsClosed (L : Set G)} PUnit.{u + 1} :=
  (isFamilyClassifying_iff_univ isClosed_univ).2 (isFamilyClassifying_univ_punit G)

/-- The isomorphism `ω₀ᴳ(T; S⁰ ∧ Y) → ω₀ᴳ(T; Y)`. -/
theorem bijective_mapHom_deleteZeroSphere {G : Type*} [Group G] {𝒜 : AdmissibleReps G}
    {T Y : Type*} [TopologicalSpace T] [MulAction G T] {t₀ : T} (ht₀ : ∀ g : G, g • t₀ = t₀)
    [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) :
    Function.Bijective (StableClassesOver.mapHom (.id G t₀) (deleteZeroSphere hy₀) :
      StableClassesOver 𝒜 ht₀ (trivialBase 0 hy₀) →+ StableClassesOver 𝒜 ht₀ hy₀) :=
  (StableClassesOver.homeoEquiv (.id G t₀) (deleteZeroSphere hy₀) (.id G t₀) (insertZeroSphere hy₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun q ↦ congrArg (fun f ↦ f.1 q) (insertZeroSphere_deleteZeroSphere hy₀))
        fun _ ↦ rfl).bijective

section Theorem

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ F M} [I.Boundaryless]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {J : Type w} [DecidableEq J]
  {H : J → Subgroup G} (A : ∀ j, NormalizerTangent I (H j)) {X : Type v} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (EW : J → Type u) [∀ j, TopologicalSpace (EW j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (EW j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (EW j)]

/-- The splitting theorem for the sources `T` and the targets `Sᵇ ∧ X`. -/
theorem bijective_sphereWeylSplittingLie [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    (S : SphereSourceSystem H) (b : ℕ) : Function.Bijective (DirectSum.toAddMonoid fun j ↦
      sphereWeylSplittingLie (A j) (EW j) hx₀ S.fix (S.fix' j) (S.model j) b) := by
  refine bijective_toAddMonoid_of_bijective
    (f := fun j ↦ familySplittingLie (A j) hx₀ b (EW j) (S.model j) PUnit.{u + 1})
    (fun j ↦ StableClassesOver.mapHom (.id _ (S.pt' j)) (SphereHalfSmash.map
      (fixedBase_fix (H j) hx₀) b (prodPointMap (H j) (EW j)))) (fun j ↦ ?_)
    (StableClassesOver.mapHom (.id G S.pt) (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G b)
      (HalfSmash.proj hx₀ PUnit.{u + 1}))) ?_ (fun j z ↦ ?_)
    (familySplits_isClosed (A := A) (hx₀ := hx₀) (b := b) hG hH hEW S PUnit.{u + 1}
      (isFamilyClassifying_isClosed_punit G))
  · refine (StableClassesOver.homeoEquiv (.id _ (S.pt' j)) (SphereHalfSmash.map
      (fixedBase_fix (H j) hx₀) b (prodPointMap (H j) (EW j))) (.id _ (S.pt' j))
        (SphereHalfSmash.map (fixedBase_fix (H j) hx₀) b (prodPointInv (H j) (EW j)))
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun q ↦ ?_) fun q ↦ ?_).bijective
    · induction q using SphereHalfSmash.induction with
      | hbase => rfl
      | hmk s e x => rfl
    · induction q using SphereHalfSmash.induction with
      | hbase => rfl
      | hmk s e x => rfl
  · refine (StableClassesOver.homeoEquiv (.id G S.pt) (repSmashMap (HalfSmash.fix _ hx₀) hx₀
      (TrivialRep G b) (HalfSmash.proj hx₀ PUnit.{u + 1})) (.id G S.pt) (repSmashMap hx₀
        (HalfSmash.fix _ hx₀) (TrivialRep G b) (HalfSmash.ofPoint.{u} hx₀)) (fun _ ↦ rfl)
          (fun _ ↦ rfl) (fun q ↦ ?_) fun q ↦ ?_).bijective
    · induction q using SphereHalfSmash.induction with
      | hbase => exact (repSmashMap _ _ _ _).2
      | hmk s e x => rfl
    · induction q using Smash.mk_induction with
      | h s x => rfl
  · have := (A j).continuousSMul_source hx₀ b (EW j) PUnit.{u + 1}
    have := (A j).continuousSMul_sphereHalfSmash (EW j) hx₀ b
    have := continuousSMul_trivialSuspension_of_compactGroup hx₀ b
    have := SphereHalfSmash.continuousSMul_of_compactGroup PUnit.{u + 1} hx₀ b
    refine (A j).splitting_mapHom (p := (S.model j).proj) (c := familyWeylMap (H j) hx₀ b (EW j)
      PUnit.{u + 1}) _ _ (fun q ↦ ?_) z
    induction q using SphereHalfSmash.induction with
    | hbase => rfl
    | hmk s e x => rfl

/-- The splitting theorem for the sources `T` and the target `X`. -/
theorem bijective_sourceWeylSplittingLie [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j))
    (S : SphereSourceSystem H) : Function.Bijective (DirectSum.toAddMonoid fun j ↦
      sourceWeylSplittingLie (A j) (EW j) hx₀ S.fix (S.fix' j) (S.model j)) := by
  refine bijective_toAddMonoid_of_bijective
    (f := fun j ↦ sphereWeylSplittingLie (A j) (EW j) hx₀ S.fix (S.fix' j) (S.model j) 0)
    (fun j ↦ StableClassesOver.mapHom (.id _ (S.pt' j)) (deleteZeroSphere _))
    (fun j ↦ bijective_mapHom_deleteZeroSphere _ _)
    (StableClassesOver.mapHom (.id G S.pt) (deleteZeroSphere hx₀))
    (bijective_mapHom_deleteZeroSphere _ _) (fun j z ↦ ?_)
    (bijective_sphereWeylSplittingLie A hx₀ EW hG hH hEW S 0)
  have := (A j).continuousSMul_halfSmash (EW j) hx₀
  have := (A j).continuousSMul_sphereHalfSmash (EW j) hx₀ 0
  have := continuousSMul_trivialSuspension_of_compactGroup hx₀ 0
  refine (A j).splitting_mapHom (p := (S.model j).proj) _ _ (fun q ↦ ?_) z
  induction q using Smash.mk_induction with
  | h s q => cases s <;> rfl

/-- **The sum of the splitting maps** `ζ = ⨁ ζ_j : ⨁_j ω_n^{W_j}(EW_j⁺ ∧ X^{H_j}) → ω_nᴳ(X)` for a
compact Lie group `G` (T. tom Dieck, *Transformation Groups*, (7.6), p. 154). -/
def weylSplittingSumLie (n : ℤ) :
    (⨁ j, GradedStableClassesOver (AdmissibleReps.continuous (NormalizerQuotient (H j)))
      (ZeroSphere.fix.{u} (NormalizerQuotient (H j)))
        (HalfSmash.fix (EW j) (fixedBase_fix (H j) hx₀)) n) →+
          GradedStableClassesOver (AdmissibleReps.continuous G) (ZeroSphere.fix.{u} G) hx₀ n :=
  DirectSum.toAddMonoid fun j ↦ weylSplittingLie (A j) (EW j) hx₀ n

/-- **The splitting theorem** (T. tom Dieck, *Transformation Groups*, Theorem II.(7.7), p. 154): for
a compact Lie group `G`, a complete set `H_j` of representatives of the conjugacy classes of closed
subgroups and a pointed Hausdorff `G`-space `X` the map
`ζ : ⨁_j ω_n^{W_j}(EW_j⁺ ∧ X^{H_j}) → ω_nᴳ(X)` is an isomorphism for each `n ∈ ℤ`. -/
theorem bijective_weylSplittingSumLie [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosedConjugacyRepresentatives H)
    (hEW : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j)) (n : ℤ) :
    Function.Bijective (weylSplittingSumLie A hx₀ EW n) :=
  match n with
  | .ofNat 0 => bijective_sourceWeylSplittingLie A hx₀ EW hG hH hEW (.zeroSphere H)
  | .ofNat (n + 1) =>
    bijective_sourceWeylSplittingLie A hx₀ EW hG hH hEW
      ((SphereSourceSystem.zeroSphere H).suspension (n + 1))
  | .negSucc n => bijective_sphereWeylSplittingLie A hx₀ EW hG hH hEW (.zeroSphere H) (n + 1)

end Theorem

end TopComb
