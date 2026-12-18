module

public import TopComb.Cech.SmithGysin

/-!
# Lemma III.10.4 with rational coefficients

Bredon, *Introduction to Compact Transformation Groups*, Lemma III.10.4, second part (p. 161): for
a continuous action of the circle with finitely many orbit types on a paracompact Hausdorff space
`X` with finitistic orbit space, `Ȟⁱ⁺²(M_π, X'; M) ≅ Ȟⁱ(X*, X^T; M)` for coefficients in a
`ℚ`-algebra. As in the book: the isotropy groups other than `T` lie in a cyclic group `μ_N`,
`Ȟ(M_π, X') ≅ Ȟ(M_π/μ_N, X'/μ_N)` rationally (Theorem III.7.2), `M_π/μ_N` is the mapping cylinder of
the orbit map of `X/μ_N`, on which `T/μ_N ≅ T` acts semifreely, and the semifree case applies.

* `TopComb.Cech.rootsAugIso`: `Ȟⁿ(M_π, X'; M) ≅ Ȟⁿ(M_ρ, X'_ρ; M)` for the orbit map `ρ` of the
  circle space `X/μ_N`.
* `TopComb.Cech.rationalThomIso`: Lemma III.10.4 with rational coefficients.
* `TopComb.Cech.subsingleton_cohomology_orbitCylAug_rational`: its degrees `0` and `1`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

section Empty

/-- The empty set is invariant. -/
theorem smul_empty_subset {G : Type*} [Group G] {Y : Type*} [MulAction G Y] (g : G) :
    g • (∅ : Set Y) ⊆ ∅ := by
  rw [smul_set_empty]

end Empty

section Instances

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  {N : ℕ} [NeZero N]

/-- `X/μ_N` is Hausdorff. -/
theorem t2Space_rootsQuot [T2Space X] : T2Space (RootsQuot X N) :=
  have := finite_circleRoots (Nat.pos_of_neZero N)
  t2Space_orbitRel_quotient_of_finite (G := circleRoots N) (X := X)

/-- `X/μ_N` is paracompact. -/
theorem paracompactSpace_rootsQuot [ParacompactSpace X] : ParacompactSpace (RootsQuot X N) :=
  have := finite_circleRoots (Nat.pos_of_neZero N)
  paracompactSpace_orbitRel_quotient_of_finite (G := circleRoots N) (X := X)

/-- The orbit space of the circle space `X/μ_N` is Hausdorff. -/
theorem t2Space_rootsQuot_orbit [T2Space X] :
    T2Space (orbitRel.Quotient Circle (RootsQuot X N)) :=
  have := t2Space_rootsQuot (X := X) (N := N)
  t2Space_orbitRel_quotient

/-- The orbit space of the circle space `X/μ_N` is paracompact. -/
theorem paracompactSpace_rootsQuot_orbit [ParacompactSpace X] :
    ParacompactSpace (orbitRel.Quotient Circle (RootsQuot X N)) :=
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  paracompactSpace_orbitRel_quotient

omit [ContinuousSMul Circle X] in
/-- The orbit space of the circle space `X/μ_N` is finitistic when `X*` is. -/
theorem finitistic_rootsQuot_orbit (hB : Finitistic (orbitRel.Quotient Circle X)) :
    Finitistic (orbitRel.Quotient Circle (RootsQuot X N)) :=
  hB.of_homeomorph rootsQuotOrbitHomeomorph.symm

/-- **`ρ(X_ρ^T)` corresponds to `π(X^T)`** under `X_ρ* ≅ X*`, for a `T₁` space `X`. -/
theorem preimage_rootsQuotOrbitHomeomorph [T1Space X] :
    rootsQuotOrbitHomeomorph (X := X) (N := N) ⁻¹'
        (orbitMk Circle X '' ∅ ∪ orbitMk Circle X '' fixedPoints Circle X) =
      orbitMk Circle (RootsQuot X N) '' ∅ ∪
        orbitMk Circle (RootsQuot X N) '' fixedPoints Circle (RootsQuot X N) := by
  ext q
  induction q using Quotient.inductionOn with
  | h ξ =>
    induction ξ using Quotient.inductionOn with
    | h x =>
      simp only [image_empty, empty_union, mem_preimage]
      change orbitMk Circle X x ∈ orbitMk Circle X '' fixedPoints Circle X ↔
        orbitMk Circle (RootsQuot X N) (rootsMk x) ∈
          orbitMk Circle (RootsQuot X N) '' fixedPoints Circle (RootsQuot X N)
      rw [← mem_preimage, orbitMk_preimage_image smul_fixedPoints_subset, ← mem_preimage,
        orbitMk_preimage_image smul_fixedPoints_subset, rootsMk_mem_fixedPoints_iff]

end Instances

section Rational

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R] [Algebra ℚ R]
  (M : ModuleCat.{max u v} R) (N : ℕ) [NeZero N]

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]
  [T2Space (orbitRel.Quotient Circle X)] [ParacompactSpace (orbitRel.Quotient Circle X)] in
theorem orbitCylAug_union_empty {Y : Type u} [TopologicalSpace Y] [MulAction Circle Y] :
    orbitCylAug Circle Y = orbitCylAug Circle Y ∪ orbitCylOver Circle Y ∅ := by
  rw [orbitCylOver_empty, union_empty]

/-- **`Ȟⁿ(M_π, X'; M) ≅ Ȟⁿ(M_ρ, X'_ρ; M)` rationally** (Bredon, p. 161, by Theorem III.7.2), for
the orbit map `ρ` of the circle space `X/μ_N`, written with the empty `A`. -/
def rootsAugIso (n : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X ∅) M n ≅
      cohomology PUnit.{1} (OrbitCyl Circle (RootsQuot X N))
        (orbitCylAug Circle (RootsQuot X N) ∪ orbitCylOver Circle (RootsQuot X N) ∅) M n :=
  (cohomologyIsoOfHomeomorph .rel M n (Homeomorph.refl (OrbitCyl Circle X))
      (B := orbitCylAug Circle X) orbitCylAug_union_empty).symm ≪≫
    (LinearEquiv.ofBijective _ (bijective_rootsCylCohomologyMap X M n N)).toModuleIso.symm ≪≫
    cohomologyIsoOfHomeomorph .rel M n (Homeomorph.refl (OrbitCyl Circle (RootsQuot X N)))
      (B := orbitCylAug Circle (RootsQuot X N)) orbitCylAug_union_empty

variable (hfin : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ circleRoots N)
  (hB : Finitistic (orbitRel.Quotient Circle X))

/-- **Lemma III.10.4 with rational coefficients** (Bredon, *Introduction to Compact Transformation
Groups*, p. 161): for a continuous action of the circle on a paracompact Hausdorff space `X` with
finitistic orbit space whose isotropy groups other than `T` lie in `μ_N`, and coefficients in a
`ℚ`-algebra, `Ȟⁱ⁺²(M_π, X'; M) ≅ Ȟⁱ(X*, X^T; M)` (written with the empty `A`): the isomorphism of
Theorem III.7.2 to `Ȟⁱ⁺²(M_ρ, X'_ρ)` for the semifree circle space `X/μ_N`, the semifree case
there, and `X_ρ* ≅ X*`. -/
def rationalThomIso (i : ℕ) :
    cohomology PUnit.{1} (OrbitCyl Circle X) (orbitCylAug Circle X ∪ orbitCylOver Circle X ∅) M
        (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' ∅ ∪ orbitMk Circle X '' fixedPoints Circle X) M i :=
  haveI := t2Space_rootsQuot (X := X) (N := N)
  haveI := paracompactSpace_rootsQuot (X := X) (N := N)
  haveI := t2Space_rootsQuot_orbit (X := X) (N := N)
  haveI := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  rootsAugIso M N (i + 2) ≪≫
    semifreeThomIso M (rootsQuot_semifree hfin) (finitistic_rootsQuot_orbit hB)
      smul_empty_subset isClosed_empty i ≪≫
    (cohomologyIsoOfHomeomorph .rel M i rootsQuotOrbitHomeomorph
      preimage_rootsQuotOrbitHomeomorph).symm

include hfin hB in
/-- **Lemma III.10.4 with rational coefficients in degrees `0` and `1`** (Bredon, p. 161):
`Ȟᵏ(M_π, X'; M) = 0` for `k < 2`. -/
theorem subsingleton_cohomology_orbitCylAug_rational {k : ℕ} (hk : k < 2) :
    Subsingleton (cohomology PUnit.{1} (OrbitCyl Circle X)
      (orbitCylAug Circle X ∪ orbitCylOver Circle X ∅) M k) := by
  have := t2Space_rootsQuot (X := X) (N := N)
  have := paracompactSpace_rootsQuot (X := X) (N := N)
  have := t2Space_rootsQuot_orbit (X := X) (N := N)
  have := paracompactSpace_rootsQuot_orbit (X := X) (N := N)
  have := subsingleton_cohomology_orbitCylAug_union M (rootsQuot_semifree hfin)
    (finitistic_rootsQuot_orbit hB) (A := ∅) smul_empty_subset isClosed_empty hk
  exact (rootsAugIso M N k).toLinearEquiv.injective.subsingleton

end Rational

end TopComb.Cech
