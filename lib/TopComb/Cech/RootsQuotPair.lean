module

public import TopComb.Cech.SmithGysinRational
public import TopComb.Cech.FinitisticOrbit
public import TopComb.Cech.QuotientVanishing

/-!
# Pairs in `X/μ_N`: fixed sets, orbit spaces and rational cohomology

Bredon, *Introduction to Compact Transformation Groups*, proofs of Proposition III.10.7 (p. 162)
and Theorem III.10.13 (p. 165): for a finite subgroup `K` of the circle `T` containing the finite
isotropy groups, `T/K ≅ T` acts semifreely on `X/K` "with the same orbit space and fixed set",
which "reduces the proposition to the semifree case". Here `K = μ_N` (`Cech.RootsQuot X N`), and
`A ⊆ X` is closed and invariant, with image `A/μ_N = rootsMk '' A`.

* `Cech.isClosed_image_rootsMk`, `Cech.smul_image_rootsMk_subset`: `A/μ_N` is closed and
  invariant; `Cech.finitistic_rootsQuot`: `X/μ_N` is finitistic when `X` is.
* `Cech.rootsFixedHomeomorph`: `x ↦ μ_N x` is a homeomorphism `X^T ≃ₜ (X/μ_N)^T`, carrying `A^T`
  to `(A/μ_N)^T` (`Cech.preimage_rootsFixedHomeomorph`), so that
  `Ȟⁱ((X/μ_N)^T, (A/μ_N)^T; M) ≅ Ȟⁱ(X^T, A^T; M)` (`Cech.rootsFixedCohomologyIso`).
* `Cech.rootsQuotOrbitHomeomorph` (`(X/μ_N)* ≃ₜ X*`) carries `(A/μ_N)*` and
  `(A/μ_N)* ∪ (X/μ_N)^T*` to `A*` and `A* ∪ X^T*`
  (`Cech.preimage_rootsQuotOrbitHomeomorph_image`,
  `Cech.preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints`), so that
  `Ȟⁱ(X*, A*; M) ≅ Ȟⁱ((X/μ_N)*, (A/μ_N)*; M)` (`Cech.rootsQuotOrbitCohomologyIso`) and
  `Ȟⁱ(X*, A* ∪ X^T; M) ≅ Ȟⁱ((X/μ_N)*, (A/μ_N)* ∪ (X/μ_N)^T; M)`
  (`Cech.rootsQuotOrbitFixedCohomologyIso`).
* **Rational comparison** (`Cech.bijective_rootsMkCohomologyMap`, `Cech.rootsMkCohomologyIso`):
  for coefficients in a `ℚ`-algebra, `rootsMk^* : Ȟⁱ(X/μ_N, A/μ_N; M) → Ȟⁱ(X, A; M)` is bijective
  (Theorem III.7.2 for `μ_N`, whose order is a unit, the connected circle acting trivially on
  `Ȟ(X, A; M)` by homotopy invariance).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Pointwise CategoryTheory

universe u v

namespace TopComb.Cech

section Pair

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] {N : ℕ} [NeZero N] {A : Set X}

omit [NeZero N] in
/-- **Points of `X/μ_N` over an invariant set**: for `A` invariant under the circle,
`μ_N x ∈ A/μ_N` exactly when `x ∈ A`. -/
theorem rootsMk_mem_image_iff (hA : ∀ g : Circle, g • A ⊆ A) {x : X} :
    (rootsMk x : RootsQuot X N) ∈ rootsMk '' A ↔ x ∈ A :=
  mk_mem_image_mk_iff (G := circleRoots N) fun g => hA g

/-- **`A/μ_N` is invariant** under the circle acting on `X/μ_N`, for `A` invariant. -/
theorem smul_image_rootsMk_subset (hA : ∀ g : Circle, g • A ⊆ A) (z : Circle) :
    z • (rootsMk '' A : Set (RootsQuot X N)) ⊆ rootsMk '' A := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨w, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero N) z
  refine ⟨w • a, hA w (smul_mem_smul_set ha), ?_⟩
  exact (pow_smul_rootsMk w a).symm

omit [NeZero N] in
/-- **`A/μ_N` is closed** for `A` closed and invariant. -/
theorem isClosed_image_rootsMk (hAc : IsClosed A) (hA : ∀ g : Circle, g • A ⊆ A) :
    IsClosed (rootsMk '' A : Set (RootsQuot X N)) :=
  isClosed_image_mk (G := circleRoots N) hAc fun g => hA g

variable [ContinuousSMul Circle X]

/-- **The fixed set of `X/μ_N` is the image of `X^T`.** -/
theorem image_rootsMk_fixedPoints [T1Space X] :
    (rootsMk '' fixedPoints Circle X : Set (RootsQuot X N)) =
      fixedPoints Circle (RootsQuot X N) := by
  ext ξ
  induction ξ using Quotient.inductionOn with
  | h x =>
    refine ⟨?_, fun h => ⟨x, rootsMk_mem_fixedPoints_iff.1 h, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    exact rootsMk_mem_fixedPoints_iff.2 hy

/-- **The orbit map `X → X/μ_N` is closed**, `μ_N` being finite. -/
theorem isClosedMap_rootsMk : IsClosedMap (rootsMk : X → RootsQuot X N) :=
  haveI := finite_circleRoots (Nat.pos_of_neZero N)
  haveI : CompactSpace (circleRoots N) := Finite.compactSpace
  isClosedMap_orbitRel_mk (G := circleRoots N) (X := X)

/-- **`X/μ_N` is finitistic** when `X` is (for `X` paracompact and Hausdorff). -/
theorem finitistic_rootsQuot [T2Space X] [ParacompactSpace X] (hX : Finitistic X) :
    Finitistic (RootsQuot X N) :=
  haveI := finite_circleRoots (Nat.pos_of_neZero N)
  finitistic_orbitRel_quotient (G := circleRoots N) hX

/-- The map `X^T → (X/μ_N)^T`, `x ↦ μ_N x`. -/
def rootsFixedMap [T1Space X] (x : fixedPoints Circle X) : fixedPoints Circle (RootsQuot X N) :=
  ⟨rootsMk x.1, rootsMk_mem_fixedPoints_iff.2 x.2⟩

theorem continuous_rootsFixedMap [T1Space X] : Continuous (rootsFixedMap (X := X) (N := N)) :=
  (rootsMk.continuous.comp continuous_subtype_val).subtype_mk _

theorem bijective_rootsFixedMap [T1Space X] :
    Function.Bijective (rootsFixedMap (X := X) (N := N)) := by
  refine ⟨fun x y hxy => Subtype.ext ?_, fun ξ => ?_⟩
  · have h : orbitMk (circleRoots N) X x.1 = orbitMk (circleRoots N) X y.1 :=
      congrArg Subtype.val hxy
    exact eq_of_orbitMk_eq_of_mem_fixedPoints (G := circleRoots N) (fun g => y.2 (g : Circle)) h
  · obtain ⟨x, hx, hξ⟩ := (Set.ext_iff.1 image_rootsMk_fixedPoints ξ.1).2 ξ.2
    exact ⟨⟨x, hx⟩, Subtype.ext hξ⟩

theorem isClosedMap_rootsFixedMap [T2Space X] :
    IsClosedMap (rootsFixedMap (X := X) (N := N)) := by
  intro C hC
  have hF : IsClosed (fixedPoints Circle X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have he : rootsFixedMap (X := X) (N := N) '' C =
      Subtype.val ⁻¹' (rootsMk '' (Subtype.val '' C)) := by
    ext ξ
    refine ⟨?_, fun ⟨x, ⟨y, hy, hyx⟩, hxξ⟩ => ⟨y, hy, Subtype.ext ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
    · rw [← hxξ, ← hyx]
      rfl
  rw [he]
  exact (isClosedMap_rootsMk _ (hF.isClosedMap_subtype_val C hC)).preimage
    continuous_subtype_val

/-- **`X^T ≃ₜ (X/μ_N)^T`** (Bredon, p. 161: `X/K` has the same fixed set): `x ↦ μ_N x` is a
homeomorphism of the fixed sets of the circle. -/
def rootsFixedHomeomorph [T2Space X] :
    fixedPoints Circle X ≃ₜ fixedPoints Circle (RootsQuot X N) :=
  (Equiv.ofBijective _ bijective_rootsFixedMap).toHomeomorphOfContinuousClosed
    continuous_rootsFixedMap isClosedMap_rootsFixedMap

theorem coe_rootsFixedHomeomorph [T2Space X] :
    ⇑(rootsFixedHomeomorph (X := X) (N := N)) = rootsFixedMap :=
  rfl

/-- **`rootsFixedHomeomorph` carries `A^T` to `(A/μ_N)^T`**, for `A` invariant. -/
theorem preimage_rootsFixedHomeomorph [T2Space X] (hA : ∀ g : Circle, g • A ⊆ A) :
    rootsFixedHomeomorph ⁻¹' (Subtype.val ⁻¹' (rootsMk '' A : Set (RootsQuot X N))) =
      Subtype.val ⁻¹' A :=
  Set.ext fun _ => rootsMk_mem_image_iff hA

omit [ContinuousSMul Circle X] in
/-- **The orbit spaces carry the images of a set to each other**: `(X/μ_N)* ≃ₜ X*` carries the
image of `ρ(S)`, `ρ : X → X/μ_N`, to the image of `S`. -/
theorem preimage_rootsQuotOrbitHomeomorph_image (S : Set X) :
    rootsQuotOrbitHomeomorph (N := N) ⁻¹' (orbitMk Circle X '' S) =
      orbitMk Circle (RootsQuot X N) '' (rootsMk '' S) := by
  rw [← Homeomorph.image_symm, image_image, image_image]
  rfl

/-- **`(X/μ_N)* ≃ₜ X*` carries `(A/μ_N)* ∪ (X/μ_N)^T` to `A* ∪ X^T`.** -/
theorem preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints [T1Space X] (S : Set X) :
    rootsQuotOrbitHomeomorph (N := N) ⁻¹'
        (orbitMk Circle X '' S ∪ orbitMk Circle X '' fixedPoints Circle X) =
      orbitMk Circle (RootsQuot X N) '' (rootsMk '' S) ∪
        orbitMk Circle (RootsQuot X N) '' fixedPoints Circle (RootsQuot X N) := by
  rw [preimage_union, preimage_rootsQuotOrbitHomeomorph_image,
    preimage_rootsQuotOrbitHomeomorph_image, image_rootsMk_fixedPoints]

variable [T2Space X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **`Ȟⁱ((X/μ_N)^T, (A/μ_N)^T; M) ≅ Ȟⁱ(X^T, A^T; M)`**, induced by `x ↦ μ_N x`
(`Cech.rootsFixedCohomologyIso_hom`), for `A` invariant. -/
def rootsFixedCohomologyIso (hA : ∀ g : Circle, g • A ⊆ A) :
    cohomology PUnit.{1} ↥(fixedPoints Circle (RootsQuot X N))
        (Subtype.val ⁻¹' (rootsMk '' A : Set (RootsQuot X N))) M i ≅
      cohomology PUnit.{1} ↥(fixedPoints Circle X) (Subtype.val ⁻¹' A) M i :=
  cohomologyIsoOfHomeomorph .rel M i rootsFixedHomeomorph (preimage_rootsFixedHomeomorph hA)

/-- **The isomorphism of the fixed sets is the map of `x ↦ μ_N x`.** -/
theorem rootsFixedCohomologyIso_hom (hA : ∀ g : Circle, g • A ⊆ A) :
    (rootsFixedCohomologyIso (N := N) M i hA).hom =
      cohomologyMap (G := PUnit.{1}) .rel M i continuous_rootsFixedMap (fun _ _ => rfl)
        (preimage_rootsFixedHomeomorph hA).ge :=
  rfl

omit [T2Space X] [ContinuousSMul Circle X] in
/-- **`Ȟⁱ(X*, S*; M) ≅ Ȟⁱ((X/μ_N)*, ρ(S)*; M)`**, induced by the map `(X/μ_N)* → X*`,
`T μ_N x ↦ T x` (`Cech.rootsQuotOrbitCohomologyIso_hom`); for `S = A` this is
`Ȟⁱ(X*, A*; M) ≅ Ȟⁱ((X/μ_N)*, (A/μ_N)*; M)`. -/
def rootsQuotOrbitCohomologyIso (S : Set X) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M i ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle (RootsQuot X N))
        (orbitMk Circle (RootsQuot X N) '' (rootsMk '' S)) M i :=
  cohomologyIsoOfHomeomorph .rel M i rootsQuotOrbitHomeomorph
    (preimage_rootsQuotOrbitHomeomorph_image S)

omit [T2Space X] [ContinuousSMul Circle X] in
/-- **The isomorphism of the orbit spaces is the map of `(X/μ_N)* → X*`.** -/
theorem rootsQuotOrbitCohomologyIso_hom (S : Set X) :
    (rootsQuotOrbitCohomologyIso (N := N) M i S).hom =
      cohomologyMap (G := PUnit.{1}) .rel M i rootsQuotOrbitHomeomorph.continuous
        (fun _ _ => rfl) (preimage_rootsQuotOrbitHomeomorph_image S).ge :=
  rfl

/-- **`Ȟⁱ(X*, A* ∪ X^T; M) ≅ Ȟⁱ((X/μ_N)*, (A/μ_N)* ∪ (X/μ_N)^T; M)`**, induced by the map
`(X/μ_N)* → X*` (`Cech.rootsQuotOrbitFixedCohomologyIso_hom`). -/
def rootsQuotOrbitFixedCohomologyIso (S : Set X) :
    cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' S ∪ orbitMk Circle X '' fixedPoints Circle X) M i ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle (RootsQuot X N))
        (orbitMk Circle (RootsQuot X N) '' (rootsMk '' S) ∪
          orbitMk Circle (RootsQuot X N) '' fixedPoints Circle (RootsQuot X N)) M i :=
  cohomologyIsoOfHomeomorph .rel M i rootsQuotOrbitHomeomorph
    (preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints S)

/-- **The isomorphism of the orbit spaces relative to the fixed sets is the map of
`(X/μ_N)* → X*`.** -/
theorem rootsQuotOrbitFixedCohomologyIso_hom (S : Set X) :
    (rootsQuotOrbitFixedCohomologyIso (N := N) M i S).hom =
      cohomologyMap (G := PUnit.{1}) .rel M i rootsQuotOrbitHomeomorph.continuous
        (fun _ _ => rfl) (preimage_rootsQuotOrbitHomeomorph_image_union_fixedPoints S).ge :=
  rfl

end Pair

section Rational

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] {N : ℕ} [NeZero N] (A : Set X) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **`rootsMk^* : Ȟⁱ(X/μ_N, A/μ_N; M) → Ȟⁱ(X, A; M)`**, the map of the orbit map
`ρ : X → X/μ_N`. -/
def rootsMkCohomologyMap :
    cohomology PUnit.{1} (RootsQuot X N) (rootsMk '' A) M i ⟶ cohomology PUnit.{1} X A M i :=
  cohomologyMap (G := PUnit.{1}) .rel M i rootsMk.continuous (fun _ _ => rfl)
    (subset_preimage_image _ A)

variable {A}

/-- **`Ȟ*(X/μ_N, A/μ_N) ≅ Ȟ*(X, A)` rationally** (Bredon, proof of Proposition III.10.7, p. 162,
"for rational coefficients, this follows from 7.2"): for a continuous action of the circle on a
paracompact Hausdorff space `X`, `A` invariant and coefficients in a `ℚ`-algebra `R`,
`rootsMk^* : Ȟⁱ(X/μ_N, A/μ_N; M) → Ȟⁱ(X, A; M)` is bijective. -/
theorem bijective_rootsMkCohomologyMap [Algebra ℚ R] (hA : ∀ g : Circle, g • A ⊆ A) :
    Function.Bijective (rootsMkCohomologyMap (N := N) A M i).hom := by
  have := finite_circleRoots (Nat.pos_of_neZero N)
  let := Fintype.ofFinite (circleRoots N)
  have hH : IsUnit (Fintype.card (circleRoots N) : R) := by
    have h : ((Fintype.card (circleRoots N) : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using h.isUnit.map (algebraMap ℚ R)
  exact bijective_quotientProjCohomologyMap_subgroup M i hA (circleRoots N) hH

/-- **`Ȟⁱ(X/μ_N, A/μ_N; M) ≅ Ȟⁱ(X, A; M)` rationally**, the map `rootsMk^*`
(`Cech.rootsMkCohomologyIso_hom`). -/
def rootsMkCohomologyIso [Algebra ℚ R] (hA : ∀ g : Circle, g • A ⊆ A) :
    cohomology PUnit.{1} (RootsQuot X N) (rootsMk '' A) M i ≅ cohomology PUnit.{1} X A M i :=
  (LinearEquiv.ofBijective _ (bijective_rootsMkCohomologyMap M i hA)).toModuleIso

theorem rootsMkCohomologyIso_hom [Algebra ℚ R] (hA : ∀ g : Circle, g • A ⊆ A) :
    (rootsMkCohomologyIso (N := N) M i hA).hom = rootsMkCohomologyMap A M i :=
  rfl

end Rational

end TopComb.Cech
