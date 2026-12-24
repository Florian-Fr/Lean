module

public import TopComb.TransformationGroups.InvolutionCylinderManifold
public import TopComb.TransformationGroups.InvolutionCylinderOrientation
public import TopComb.TransformationGroups.SemifreeSphereCohomology
public import TopComb.TransformationGroups.SmoothActions.BoundaryFixedPoints
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Involutions on `Sⁿ × I`

Bredon, *Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338).

* `fixedPoints_cylinder_isManifoldWithBoundary`: let a finite `2`-group `G` act by `C¹` maps on a
  compact manifold `M` whose boundary is the disjoint union of closed invariant sets `A`, `B` with
  `Ȟ*(M, A; ℤ₂) = 0 = Ȟ*(M, B; ℤ₂)`, `A` a mod `2` cohomology `n`-sphere. Then `M^G` is empty, or
  for some `k ≤ n` it is a manifold of dimension `k + 1` with boundary `A^G ∪ B^G` and orientable
  interior, `A^G` is a mod `2` cohomology `k`-sphere and `Ȟ*(M^G, A^G; ℤ₂) = 0 = Ȟ*(M^G, B^G; ℤ₂)`.
* `cohomology_equiv_sphere_cylinder`: a space with such cohomology has the cohomology of `Sᵏ × I`,
  with the ends and the pairs formed from them.
* `involution_sphere_cylinder`: the case of a `C¹` involution of `Sⁿ × I` that preserves both ends.

The proof of the orientability evaluates cohomology with integral coefficients, for all `k ≥ 0` at
once; Bredon uses the universal coefficient theorem for `k ≠ 1` and the classification of surfaces
for `k = 1`. Only first derivatives of the action are used.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise Metric
open scoped Manifold ContDiff

universe u

namespace TopComb

open Cech

/-- **Fixed points of `2`-groups on manifolds that look like a cylinder over a sphere** (Bredon,
*Introduction to Compact Transformation Groups*, Lemma VI.8.1 (p. 338), for finite `2`-groups and
`C¹` actions). Let `M` be a compact Hausdorff, second countable manifold modelled on the half-space
`0 ≤ ℓ`, whose boundary is the union of disjoint closed sets `A`, `B` with
`Ȟ*(M, A; ℤ₂) = 0 = Ȟ*(M, B; ℤ₂)`, `A` a mod `2` cohomology `n`-sphere, and let a finite `2`-group
`G` act on `M` by `C¹` maps preserving `A` and `B`. Then `M^G` is empty, or there is `k ≤ n` such
that `A^G` is a mod `2` cohomology `k`-sphere, `Ȟ*(M^G, A^G; ℤ₂) = 0 = Ȟ*(M^G, B^G; ℤ₂)`, `M^G` is a
manifold with boundary `A^G ∪ B^G` of dimension `k + 1`, and its interior is `ℤ`-orientable. -/
theorem fixedPoints_cylinder_isManifoldWithBoundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    {ℓ : E →L[ℝ] ℝ} (hl : ℓ ≠ 0) (hI : range I = {v | 0 ≤ ℓ v})
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) [MulAction G M]
    (hsm : ∀ a : G, ContMDiff I I 1 fun y : M => a • y) {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) (hbd : I.boundary M = A ∪ B)
    (hAi : ∀ g : G, g • A ⊆ A) (hBi : ∀ g : G, g • B ⊆ B)
    (h₀ : ∀ i, Subsingleton (cohomology PUnit.{1} M A (Smith.fieldCoeff.{0, u} (ZMod 2)) i))
    (h₁ : ∀ i, Subsingleton (cohomology PUnit.{1} M B (Smith.fieldCoeff.{0, u} (ZMod 2)) i))
    {n : ℕ} (hS : IsModCohomologySphere 2 A n) :
    IsEmpty (fixedPoints G M) ∨ ∃ k ≤ n,
      IsModCohomologySphere 2 (Subtype.val ⁻¹' A : Set (fixedPoints G M)) k ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} (fixedPoints G M) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod 2)) i)) ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} (fixedPoints G M) (Subtype.val ⁻¹' B)
        (Smith.fieldCoeff.{0, u} (ZMod 2)) i)) ∧
      IsManifoldWithBoundaryOfDim (fixedPoints G M) k ∧
      manifoldBoundary (fixedPoints G M) k = Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B ∧
      IsOrientable ℤ (k + 1)
        ↥(Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B : Set (fixedPoints G M))ᶜ := by
  have : ContinuousConstSMul G M := ⟨fun a => (hsm a).continuous⟩
  have hF : IsClosed (fixedPoints G M) := TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1 hF.isCompact
  rcases fixedPoints_cylinder hG finitistic_of_compactSpace hA hB hAi hBi h₀ h₁ hS with
    h | ⟨k, hk, hSk, hF₀, hF₁⟩
  · exact Or.inl h
  have hA' := hA.preimage (continuous_subtype_val (p := (· ∈ fixedPoints G M)))
  have hB' := hB.preimage (continuous_subtype_val (p := (· ∈ fixedPoints G M)))
  have hAB' : Disjoint (Subtype.val ⁻¹' A : Set (fixedPoints G M)) (Subtype.val ⁻¹' B) :=
    hAB.preimage _
  have hbd' (x : fixedPoints G M) :
      x ∈ (Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B : Set (fixedPoints G M)) ↔
        I.IsBoundaryPoint x.1 := (Set.ext_iff.1 hbd x.1).symm
  obtain ⟨hm, hmb⟩ := isManifoldWithBoundaryOfDim_of_sphere hA' hB' hAB' (fun x hx => by
      obtain ⟨m, O, hO, hxO, j, hj, hjb⟩ :=
        exists_fixedPoints_chart_of_isBoundaryPoint hsm x.2 hl hI ((hbd' x).1 hx)
      exact ⟨m, O, hO, hxO, j, hj, fun y => (hbd' y).trans (hjb y)⟩)
    (fun x hx => exists_isLocallyEuclideanAt_of_isInteriorPoint hsm x.2
      ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2 (mt (hbd' x).2 hx))) (hF₀ 0) hSk
  have hne : (Subtype.val ⁻¹' A : Set (fixedPoints G M)).Nonempty := by
    refine nonempty_iff_ne_empty.2 fun he => ?_
    have := isEmpty_coe_sort.2 he
    have h0 := hSk 0
    rw [rankENat_cohomology_of_isEmpty] at h0
    exact absurd (add_eq_zero.1 (Nat.cast_eq_zero.1 h0.symm)).1 (by simp)
  exact Or.inr ⟨k, hk, hSk, hF₀, hF₁, hm, hmb, isOrientable_compl_union_of_sphere hA' hB' hAB' hF₁
    hSk hne (hmb ▸ isLocallyEuclidean_compl_manifoldBoundary hm)⟩

/-- The action of the group `ℤˣ` of order `2` given by an involution. -/
@[implicit_reducible]
def involutionAction {X : Type*} (T : X → X) (hT : Function.Involutive T) : MulAction ℤˣ X where
  smul g x := if g = 1 then x else T x
  one_smul x := ite_eq_left rfl
  mul_smul g h x := by
    change ite (g * h = 1) x (T x) = ite (g = 1) (ite (h = 1) x (T x)) (T (ite (h = 1) x (T x)))
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [hT x]

/-- **Involutions on manifolds that look like a cylinder over a sphere** (Bredon, *Introduction to
Compact Transformation Groups*, Lemma VI.8.1 (p. 338)): the case `|G| = 2` of
`fixedPoints_cylinder_isManifoldWithBoundary`, for a `C¹` involution `T` of `M` with `T(A) ⊆ A` and
`T(B) ⊆ B` and its fixed set `{z | T z = z}`. -/
theorem involution_cylinder_isManifoldWithBoundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    {ℓ : E →L[ℝ] ℝ} (hl : ℓ ≠ 0) (hI : range I = {v | 0 ≤ ℓ v}) {T : M → M}
    (hsm : ContMDiff I I 1 T) (hT : Function.Involutive T) {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) (hbd : I.boundary M = A ∪ B) (hTA : MapsTo T A A)
    (hTB : MapsTo T B B)
    (h₀ : ∀ i, Subsingleton (cohomology PUnit.{1} M A (Smith.fieldCoeff.{0, u} (ZMod 2)) i))
    (h₁ : ∀ i, Subsingleton (cohomology PUnit.{1} M B (Smith.fieldCoeff.{0, u} (ZMod 2)) i))
    {n : ℕ} (hS : IsModCohomologySphere 2 A n) :
    IsEmpty {z | T z = z} ∨ ∃ k ≤ n,
      IsModCohomologySphere 2 (Subtype.val ⁻¹' A : Set {z | T z = z}) k ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} {z | T z = z} (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod 2)) i)) ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} {z | T z = z} (Subtype.val ⁻¹' B)
        (Smith.fieldCoeff.{0, u} (ZMod 2)) i)) ∧
      IsManifoldWithBoundaryOfDim {z | T z = z} k ∧
      manifoldBoundary {z | T z = z} k = Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B ∧
      IsOrientable ℤ (k + 1) ↥(Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B : Set {z | T z = z})ᶜ := by
  let := involutionAction T hT
  have hneg (z : M) : (-1 : ℤˣ) • z = T z := ite_eq_right (by decide)
  have hfix : fixedPoints ℤˣ M = {z | T z = z} := by
    ext z
    refine ⟨fun h => (hneg z).symm.trans (h (-1)), fun h g => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ z
    · exact (hneg z).trans h
  have hinv {C : Set M} (hC : MapsTo T C C) (g : ℤˣ) : g • C ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact mem_of_eq_of_mem (one_smul ℤˣ z) hz
    · exact mem_of_eq_of_mem (hneg z) (hC hz)
  have h := fixedPoints_cylinder_isManifoldWithBoundary hl hI
    (IsPGroup.of_card (p := 2) (n := 1) (G := ℤˣ) (by simp)) (fun g => by
      rcases Int.units_eq_one_or g with rfl | rfl
      · simpa only [one_smul] using! contMDiff_id
      · simpa only [hneg] using hsm) hA hB hAB hbd (hinv hTA) (hinv hTB) h₀ h₁ hS
  rw [hfix] at h
  exact h

section Cylinder

variable {n : ℕ}

/-- The functional whose half-space is the range of the model of `Sⁿ × I`. -/
def cylinderFunctional (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

theorem cylinderFunctional_ne_zero (n : ℕ) : cylinderFunctional n ≠ 0 := fun h => by
  have := DFunLike.congr_fun h (0, EuclideanSpace.single 0 1)
  simp [cylinderFunctional] at this

theorem range_modelWithCorners_cylinder (n : ℕ) :
    range ((𝓡 n).prod (𝓡∂ 1)) = {v | 0 ≤ cylinderFunctional n v} := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace,
    ModelWithCorners.range_eq_univ, univ_prod]
  rfl

/-- **Comparison with `Sᵏ × I`** (Bredon, *Introduction to Compact Transformation Groups*, p. 338):
let `A`, `B` be disjoint closed sets of a paracompact Hausdorff space `X` with
`Ȟ*(X, A; ℤ_p) = 0 = Ȟ*(X, B; ℤ_p)`, `A` a mod `p` cohomology `k`-sphere. Then in every degree the
mod `p` cohomology groups of `X`, `A`, `B`, `(X, A)`, `(X, B)` and `(X, A ∪ B)` are isomorphic to
those of `Sᵏ × I`, `Sᵏ × 0`, `Sᵏ × 1` and the corresponding pairs. -/
theorem cohomology_equiv_sphere_cylinder {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B)
    (h₀ : ∀ i, Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, 0} (ZMod p)) i))
    (h₁ : ∀ i, Subsingleton (cohomology PUnit.{1} X B (Smith.fieldCoeff.{0, 0} (ZMod p)) i))
    {k : ℕ} (hS : IsModCohomologySphere p A k) (i : ℕ) :
    letI S := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × Icc (0 : ℝ) 1
    letI S₀ : Set S := {z | z.2 = 0}
    letI S₁ : Set S := {z | z.2 = 1}
    letI K := Smith.fieldCoeff.{0, 0} (ZMod p)
    Nonempty (cohomology PUnit.{1} X ∅ K i ≃ₗ[ZMod p] cohomology PUnit.{1} S ∅ K i) ∧
    Nonempty (cohomology PUnit.{1} A ∅ K i ≃ₗ[ZMod p] cohomology PUnit.{1} S₀ ∅ K i) ∧
    Nonempty (cohomology PUnit.{1} B ∅ K i ≃ₗ[ZMod p] cohomology PUnit.{1} S₁ ∅ K i) ∧
    Nonempty (cohomology PUnit.{1} X A K i ≃ₗ[ZMod p] cohomology PUnit.{1} S S₀ K i) ∧
    Nonempty (cohomology PUnit.{1} X B K i ≃ₗ[ZMod p] cohomology PUnit.{1} S S₁ K i) ∧
    Nonempty (cohomology PUnit.{1} X (A ∪ B) K i ≃ₗ[ZMod p]
      cohomology PUnit.{1} S (S₀ ∪ S₁) K i) :=
  have hsphere : IsModCohomologySphere p (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) k :=
    (SemifreeSphere.sphere_cech p k).of_homeomorph Homeomorph.ulift
  cylinder_cohomology_equiv _ hA hB hAB h₀ h₁ (isClosed_eq continuous_snd continuous_const)
    (isClosed_eq continuous_snd continuous_const)
    (disjoint_left.2 fun z (hz : z.2 = 0) hz' => zero_ne_one (hz.symm.trans hz'))
    (subsingleton_cohomology_prod_unitInterval _ 0) (subsingleton_cohomology_prod_unitInterval _ 1)
    (hS.nonempty_linearEquiv (hsphere.of_homeomorph (levelHomeomorph _ 0))) i

/-- **Involutions on `Sⁿ × I`** (Bredon, *Introduction to Compact Transformation Groups*,
Lemma VI.8.1 (p. 338), for `C¹` involutions). Let `T` be a `C¹` involution of `Sⁿ × I`, `n ≥ 0`,
that preserves the two ends, with fixed set `F` and `Fⱼ = F ∩ (Sⁿ × {j})`, `j = 0, 1`. Then `F` is
empty, or there is `k ≤ n` such that

* `F₀` is a mod `2` Čech cohomology `k`-sphere and `Ȟ*(F, F₀; ℤ₂) = 0 = Ȟ*(F, F₁; ℤ₂)`;
* `F` is a manifold of dimension `k + 1` with boundary `F₀ ∪ F₁`, and `F - (F₀ ∪ F₁)` is
  `ℤ`-orientable. -/
theorem involution_sphere_cylinder
    {T : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1}
    (hsm : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) 1 T) (hT : Function.Involutive T)
    (h₀ : ∀ x, (T (x, 0)).2 = 0) (h₁ : ∀ x, (T (x, 1)).2 = 1) :
    IsEmpty {z | T z = z} ∨ ∃ k ≤ n,
      IsModCohomologySphere 2 {z : {z | T z = z} | z.1.2 = 0} k ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} {z | T z = z} {z | z.1.2 = 0}
        (Smith.fieldCoeff.{0, 0} (ZMod 2)) i)) ∧
      (∀ i, Subsingleton (cohomology PUnit.{1} {z | T z = z} {z | z.1.2 = 1}
        (Smith.fieldCoeff.{0, 0} (ZMod 2)) i)) ∧
      IsManifoldWithBoundaryOfDim {z | T z = z} k ∧
      manifoldBoundary {z | T z = z} k = {z | z.1.2 = 0} ∪ {z | z.1.2 = 1} ∧
      IsOrientable ℤ (k + 1) ↥({z | z.1.2 = 0} ∪ {z | z.1.2 = 1} : Set {z | T z = z})ᶜ := by
  have hsphere : IsModCohomologySphere 2 (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n :=
    (SemifreeSphere.sphere_cech 2 n).of_homeomorph Homeomorph.ulift
  refine involution_cylinder_isManifoldWithBoundary (cylinderFunctional_ne_zero n)
    (range_modelWithCorners_cylinder n) hsm hT (A := {z | z.2 = 0}) (B := {z | z.2 = 1})
    (isClosed_eq continuous_snd continuous_const) (isClosed_eq continuous_snd continuous_const)
    (disjoint_left.2 fun z (hz : z.2 = 0) hz' => zero_ne_one (hz.symm.trans hz')) ?_
    ?_ ?_ (subsingleton_cohomology_prod_unitInterval _ 0)
    (subsingleton_cohomology_prod_unitInterval _ 1) (hsphere.of_homeomorph (levelHomeomorph _ 0))
  · rw [boundary_product]
    ext z
    exact and_iff_right (mem_univ z.1)
  · rintro ⟨x, t⟩ (rfl : t = 0)
    exact h₀ x
  · rintro ⟨x, t⟩ (rfl : t = 1)
    exact h₁ x

end Cylinder

end TopComb
