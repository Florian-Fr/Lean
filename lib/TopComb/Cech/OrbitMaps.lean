module

public import TopComb.Cech.MappingCylinderOrbits
public import TopComb.Cech.QuotientVanishing

/-!
# Maps of orbit spaces inducing isomorphisms in low degrees

Bredon, *Introduction to Compact Transformation Groups*, Corollary III.7.14 (pp. 146–147): for an
equivariant map `f : X → Y` of paracompact Hausdorff spaces with an action of a finite group `G`
and a prime `p`, if `(f^P)^* : Ȟⁱ(Y^P; ℤ_p) → Ȟⁱ(X^P; ℤ_p)` is an isomorphism for `i < n` and a
monomorphism for `i = n` for all `p`-subgroups `P`, then so is
`(f/G)^* : Ȟⁱ(Y/G; ℤ_p) → Ȟⁱ(X/G; ℤ_p)` (`TopComb.Cech.orbitMap_cohomology_of_pSubgroups`). If
this holds for all primes and `f^* : Ȟⁱ(Y; ℤ) → Ȟⁱ(X; ℤ)` is an isomorphism for `i < n` and a
monomorphism for `i = n`, then so is `(f/G)^*` with integral coefficients
(`TopComb.Cech.orbitMap_cohomology_int_of_pSubgroups`).

**Proof.** Theorem III.7.13 (`TopComb.Cech.subsingleton_quotient_cohomology_of_pSubgroups`)
applied to the mapping cylinder `M_f` modulo its closed invariant bottom face `X`, read through
the exact sequences of the pairs `((M_f)^P, X^P)`, `(M_f, X)` and `(M_f/G, X/G)`
(`TopComb.Cech.subsingleton_cohomology_fixedPoints_mappingCylinder_iff`,
`TopComb.Cech.subsingleton_cohomology_mappingCylinder_iff`,
`TopComb.Cech.subsingleton_cohomology_orbits_mappingCylinder_iff`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TauCeti.MappingCylinder MulAction
open scoped Pointwise

universe u v

namespace TopComb.Cech

open TopComb.MappingCylinder

variable {G : Type v} [Group G] [Finite G] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

omit [Finite G] [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y] in
/-- The bottom face of the mapping cylinder of an equivariant map is invariant. -/
theorem smul_range_incl_subset (φ : EquivariantMap G X Y) (g : G) :
    g • range (incl φ.toContinuousMap) ⊆ range (incl φ.toContinuousMap) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨g • x, incl_smul g x⟩

/-- **Corollary III.7.14, mod `p`** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary III.7.14, p. 146): let `f : X → Y` be an equivariant map of paracompact Hausdorff
spaces with an action of a finite group `G` and let `p` be a prime. If
`(f^P)^* : Ȟⁱ(Y^P; M) → Ȟⁱ(X^P; M)` is an isomorphism for `i < n` and a monomorphism for `i = n`
for all `p`-subgroups `P` of `G`, then so is `(f/G)^* : Ȟⁱ(Y/G; M) → Ȟⁱ(X/G; M)`, for every
`ℤ_p`-module `M`. -/
theorem orbitMap_cohomology_of_pSubgroups (p : ℕ) [Fact p.Prime] (M : ModuleCat.{u} (ZMod p))
    (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ)
    (h : ∀ P : Subgroup G, IsPGroup p P →
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel M n (fixedPointsMap P f hf).continuous
        (fun _ _ => rfl) (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅)))) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel M i
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G f hf ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel M n
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G f hf ⁻¹' ∅))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : EquivariantMap G X Y, φ.toContinuousMap = f := ⟨⟨f, hf⟩, rfl⟩
  have hfix := fun P hP =>
    (subsingleton_cohomology_fixedPoints_mappingCylinder_iff φ P M n).2 (h P hP)
  exact (subsingleton_cohomology_orbits_mappingCylinder_iff φ M n).1
    (subsingleton_quotient_cohomology_of_pSubgroups (G := G)
      (X := MappingCylinder φ.toContinuousMap) isClosed_range_incl
      (smul_range_incl_subset φ) p M hfix)

/-- **Corollary III.7.14, integral clause** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary III.7.14, p. 146): if the hypothesis of the mod `p` clause
(`TopComb.Cech.orbitMap_cohomology_of_pSubgroups`) holds for every prime `p` and
`f^* : Ȟⁱ(Y; ℤ) → Ȟⁱ(X; ℤ)` is an isomorphism for `i < n` and a monomorphism for `i = n`, then
so is `(f/G)^* : Ȟⁱ(Y/G; ℤ) → Ȟⁱ(X/G; ℤ)`. -/
theorem orbitMap_cohomology_int_of_pSubgroups (f : C(X, Y))
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsPGroup p P →
      (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) i
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n
        (fixedPointsMap P f hf).continuous (fun _ _ => rfl)
        (empty_subset (⇑(fixedPointsMap P f hf) ⁻¹' ∅))))
    (hZ : (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i f.continuous
        (fun _ _ => rfl) (empty_subset (⇑f ⁻¹' ∅)))) ∧
      Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n f.continuous (fun _ _ => rfl)
        (empty_subset (⇑f ⁻¹' ∅)))) :
    (∀ i < n, IsIso (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} i
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G f hf ⁻¹' ∅)))) ∧
    Mono (cohomologyMap (G := PUnit.{1}) .rel intCoeff.{u} n
      (GCovering.continuous_orbitMap f.continuous hf) (fun _ _ => rfl)
      (empty_subset (GCovering.orbitMap G f hf ⁻¹' ∅))) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : EquivariantMap G X Y, φ.toContinuousMap = f := ⟨⟨f, hf⟩, rfl⟩
  have hfix := fun p (hp : p.Prime) P hP =>
    (subsingleton_cohomology_fixedPoints_mappingCylinder_iff φ P
      (Smith.fieldCoeff.{0, u} (ZMod p)) n).2 (h p hp P hP)
  have hint :=
    (subsingleton_cohomology_mappingCylinder_iff intCoeff.{u} φ.toContinuousMap n).2 hZ
  exact (subsingleton_cohomology_orbits_mappingCylinder_iff φ intCoeff.{u} n).1
    (subsingleton_quotient_cohomology_int_of_pSubgroups (G := G)
      (X := MappingCylinder φ.toContinuousMap) isClosed_range_incl
      (smul_range_incl_subset φ) hfix hint)

end TopComb.Cech
