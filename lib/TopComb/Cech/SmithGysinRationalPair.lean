module

public import TopComb.Cech.SmithGysinParacompact
public import TopComb.Cech.RootsQuotPair

/-!
# Lemma III.10.4 with rational coefficients relative to a closed invariant subspace

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.4 (p. 160) and the
Smith–Gysin sequence (10.6) (p. 162): for a continuous action of the circle on a paracompact
Hausdorff space `X` whose isotropy groups other than `T` lie in a cyclic group `μ_N`, a closed
invariant `A ⊆ X` and coefficients in a `ℚ`-algebra,
`Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)`. The proof is that of the case `A = ∅`: the orbit
map `M_π → M_π/μ_N ≅ M_ρ`, for the orbit map `ρ` of the circle space `X/μ_N`, carries `X' ∪ M_A` to
`X'_ρ ∪ M_{A/μ_N}`, Theorem III.7.2 applies to every invariant subset of `M_π`, and the circle acts
semifreely on `X/μ_N`. There is no assumption on the orbit space `X*`.

* `TopComb.Cech.rootsAugPairIso`: `Ȟⁿ(M_π, X' ∪ M_A; M) ≅ Ȟⁿ(M_ρ, X'_ρ ∪ M_{A/μ_N}; M)`.
* `TopComb.Cech.rationalPairIso`: Lemma III.10.4 with rational coefficients relative to `A`.
* `TopComb.Cech.subsingleton_orbitCylAug_union_of_rational`: its degrees `0` and `1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

section Cylinder

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {N : ℕ} [NeZero N] {A : Set X}

/-- `X' ∪ M_A` is invariant, for `A` invariant. -/
theorem smul_orbitCylAug_union_subset {G : Type*} [Group G] {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] {B : Set Y} (hB : ∀ g : G, g • B ⊆ B) (g : G) :
    g • (orbitCylAug G Y ∪ orbitCylOver G Y B) ⊆ orbitCylAug G Y ∪ orbitCylOver G Y B := by
  rw [smul_set_union]
  exact union_subset_union (smul_orbitCylAug_subset g) (smul_orbitCylOver_subset hB g)

/-- `M_π/μ_N ≅ M_ρ` is `μ_N [t, x] ↦ [t, μ_N x]`. -/
theorem orbitCylRootsHomeomorph_mkCyl (t : unitInterval) (x : X) :
    orbitCylRootsHomeomorph (N := N)
        (orbitMk (circleRoots N) (OrbitCyl Circle X) (mkCyl (orbitMk Circle X) (t, x))) =
      mkCyl (orbitMk Circle (RootsQuot X N)) (t, rootsMk x) := by
  rw [coe_orbitCylRootsHomeomorph, Function.comp_apply, coe_orbitCylQuotHomeomorph,
    Function.comp_apply, orbitCylQuotientHomeomorph_mk, orbitCylToSub_mkCyl]
  exact (congrArg rootsCylHomeomorph (MappingCylinder.cylMap_mkCyl _ _
    (subCyl_square (circleRoots N)) (t, orbitMk (circleRoots N) X x))).trans
      (MappingCylinder.cylMap_mkCyl _ _ rootsCyl_square _)

/-- `M_π/μ_N ≅ M_ρ` is the homeomorphism `X* ≅ (X/μ_N)*` on the bases. -/
theorem orbitCylRootsHomeomorph_mkBase (y : orbitRel.Quotient Circle X) :
    orbitCylRootsHomeomorph (N := N)
        (orbitMk (circleRoots N) (OrbitCyl Circle X) (mkBase (orbitMk Circle X) y)) =
      mkBase (orbitMk Circle (RootsQuot X N)) (rootsQuotOrbitHomeomorph.symm y) := by
  rw [coe_orbitCylRootsHomeomorph, Function.comp_apply, coe_orbitCylQuotHomeomorph,
    Function.comp_apply, orbitCylQuotientHomeomorph_mk, orbitCylToSub_mkBase]
  refine (congrArg rootsCylHomeomorph (MappingCylinder.cylMap_mkBase _ _
    (subCyl_square (circleRoots N)) y)).trans
      ((MappingCylinder.cylMap_mkBase _ _ rootsCyl_square _).trans ?_)
  exact congrArg
    (fun z => mkBase (orbitMk Circle (RootsQuot X N)) (rootsQuotOrbitHomeomorph.symm z))
    ((quotOrbitHomeomorph (circleRoots N)).apply_symm_apply y)

/-- **`M_A/μ_N` is the part of `M_ρ` over `A/μ_N`**, for `A` invariant. -/
theorem preimage_orbitCylRootsHomeomorph_orbitCylOver (hA : ∀ g : Circle, g • A ⊆ A) :
    orbitCylRootsHomeomorph ⁻¹' orbitCylOver Circle (RootsQuot X N) (rootsMk '' A) =
      orbitMk (circleRoots N) (OrbitCyl Circle X) '' orbitCylOver Circle X A := by
  have hinv : ∀ h : circleRoots N, h • orbitCylOver Circle X A ⊆ orbitCylOver Circle X A :=
    fun h => smul_orbitCylOver_subset hA (h : Circle)
  ext q
  obtain ⟨m, rfl⟩ : ∃ m, orbitMk (circleRoots N) (OrbitCyl Circle X) m = q :=
    ⟨q.out, Quotient.out_eq q⟩
  rw [mem_preimage, ← mem_preimage (f := orbitMk (circleRoots N) (OrbitCyl Circle X)),
    orbitMk_preimage_image hinv]
  induction m using ind with
  | cyl p =>
    rw [orbitCylRootsHomeomorph_mkCyl, mkCyl_mem_orbitCylOver (smul_image_rootsMk_subset hA),
      rootsMk_mem_image_iff hA, mkCyl_mem_orbitCylOver hA]
  | base y =>
    rw [orbitCylRootsHomeomorph_mkBase, mkBase_mem_orbitCylOver, mkBase_mem_orbitCylOver,
      ← preimage_rootsQuotOrbitHomeomorph_image, mem_preimage, Homeomorph.apply_symm_apply]

/-- **`(X' ∪ M_A)/μ_N` is the set `X' ∪ M_{A/μ_N}` of the circle space `X/μ_N`**, for a
continuous action of the circle on a `T₁` space and `A` invariant. -/
theorem preimage_orbitCylRootsHomeomorph_union [T1Space X] (hA : ∀ g : Circle, g • A ⊆ A) :
    orbitCylRootsHomeomorph ⁻¹' (orbitCylAug Circle (RootsQuot X N) ∪
        orbitCylOver Circle (RootsQuot X N) (rootsMk '' A)) =
      orbitMk (circleRoots N) (OrbitCyl Circle X) ''
        (orbitCylAug Circle X ∪ orbitCylOver Circle X A) := by
  rw [preimage_union, preimage_orbitCylRootsHomeomorph,
    preimage_orbitCylRootsHomeomorph_orbitCylOver hA, image_union]

end Cylinder

section Rational

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R] [Algebra ℚ R]
  (M : ModuleCat.{max u v} R) (N : ℕ) [NeZero N] {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A)

/-- **The map `Ȟⁿ(M_ρ, X'_ρ ∪ M_{A/μ_N}) → Ȟⁿ(M_π, X' ∪ M_A)`** of `M_π → M_π/μ_N ≅ M_ρ`, for the
orbit map `ρ` of the circle space `X/μ_N`. -/
def rootsCylPairCohomologyMap (n : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle (RootsQuot X N))
        (orbitCylAug Circle (RootsQuot X N) ∪ orbitCylOver Circle (RootsQuot X N) (rootsMk '' A))
        M n ⟶
      cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X A)
        M n :=
  haveI := finite_circleRoots (Nat.pos_of_neZero N)
  haveI := Fintype.ofFinite (circleRoots N)
  (cohomologyIsoOfHomeomorph .rel M n orbitCylRootsHomeomorph
      (preimage_orbitCylRootsHomeomorph_union (N := N) hA)).hom ≫
    quotientProjCohomologyMap (circleRoots N) (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M n

/-- **`Ȟ*(M_π, X' ∪ M_A) ≅ Ȟ*(M_ρ, X'_ρ ∪ M_{A/μ_N})` rationally** (Bredon, p. 161, by Theorem
III.7.2): for coefficients in a `ℚ`-algebra the map of `M_π → M_π/μ_N ≅ M_ρ` is bijective. -/
theorem bijective_rootsCylPairCohomologyMap (n : ℕ) :
    Function.Bijective (rootsCylPairCohomologyMap M N hA n).hom := by
  have := finite_circleRoots (Nat.pos_of_neZero N)
  let := Fintype.ofFinite (circleRoots N)
  have hH : IsUnit (Fintype.card (circleRoots N) : R) := by
    have h : ((Fintype.card (circleRoots N) : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using h.isUnit.map (algebraMap ℚ R)
  exact (bijective_quotientProjCohomologyMap_orbitCyl M n (circleRoots N) hH
    (smul_orbitCylAug_union_subset hA)).comp (ConcreteCategory.bijective_of_isIso _)

/-- **`Ȟⁿ(M_π, X' ∪ M_A; M) ≅ Ȟⁿ(M_ρ, X'_ρ ∪ M_{A/μ_N}; M)` rationally** (Bredon, p. 161, by
Theorem III.7.2), for the orbit map `ρ` of the circle space `X/μ_N` and `A` invariant. -/
def rootsAugPairIso (n : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M n ≅
      cohomology PUnit.{1} (OrbitCyl Circle (RootsQuot X N))
        (orbitCylAug Circle (RootsQuot X N) ∪ orbitCylOver Circle (RootsQuot X N) (rootsMk '' A))
        M n :=
  (LinearEquiv.ofBijective _ (bijective_rootsCylPairCohomologyMap M N hA n)).toModuleIso.symm

variable (hfin : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N)
  (hAc : IsClosed A)

/-- **Lemma III.10.4 with rational coefficients relative to `A`** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 160–162): for a continuous action of the circle on a paracompact
Hausdorff space `X` whose isotropy groups other than `T` lie in `μ_N`, a closed invariant `A ⊆ X`
and coefficients in a `ℚ`-algebra, `Ȟⁱ⁺²(M_π, X' ∪ M_A; M) ≅ Ȟⁱ(X*, A* ∪ X^T; M)`: the isomorphism
of Theorem III.7.2 to the pair of the semifree circle space `X/μ_N`, the semifree case there, and
`(X/μ_N)* ≅ X*`. -/
def rationalPairIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M
        (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i :=
  haveI := t2Space_rootsQuot (X := X) (N := N)
  haveI := paracompactSpace_rootsQuot (X := X) (N := N)
  haveI := t2Space_rootsQuot_orbit (X := X) (N := N)
  haveI := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  rootsAugPairIso M N hA (i + 2) ≪≫
    semifreeIso M (rootsQuot_semifree hfin) (smul_image_rootsMk_subset hA)
      (isClosed_image_rootsMk hAc hA) i ≪≫
    (rootsQuotOrbitFixedCohomologyIso (N := N) M i A).symm

include hfin hA hAc in
/-- **Lemma III.10.4 with rational coefficients relative to `A` in degrees `0` and `1`** (Bredon,
p. 161): `Ȟᵏ(M_π, X' ∪ M_A; M) = 0` for `k < 2`. -/
theorem subsingleton_orbitCylAug_union_of_rational {k : ℕ} (hk : k < 2) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M k) := by
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have := subsingleton_orbitCylAug_union_of_semifree M (rootsQuot_semifree hfin)
    (smul_image_rootsMk_subset hA) (isClosed_image_rootsMk hAc hA) hk
  exact (rootsAugPairIso M N hA k).toLinearEquiv.injective.subsingleton

end Rational

end TopComb.Cech
