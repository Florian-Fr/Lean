module

public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.Acyclic
public import TopComb.Cech.FreeActions

@[expose] public section

/-!
# Acyclicity and cohomology spheres in Čech and singular cohomology

The singular counterparts of `Cech.IsAcyclic`, `Cech.IsModCohomologyDisk p X ∅ n` and
`Cech.IsIntCohomologySphere`: `Cech.IsSingularAcyclic`, `Cech.IsSingularModCohomologyDisk` and
`Cech.IsSingularIntCohomologySphere`. Each is equivalent to its Čech form when the comparison
maps `Ȟ^q(X; M) → H^q(X; M)` are isomorphisms for the relevant coefficients
(`Cech.isAcyclic_iff_isSingularAcyclic`, `Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk`,
`Cech.isIntCohomologySphere_iff_isSingularIntCohomologySphere`), in particular on Hausdorff, second
countable topological manifolds (`Cech.isAcyclic_iff_isSingularAcyclic_of_chartedSpace`,
`Cech.isModCohomologyDisk_iff_isSingularModCohomologyDisk_of_chartedSpace`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology

namespace TopComb.Cech

/-- **The map to a point**, `X → pt`, as a morphism of `TopCat`. -/
abbrev toPoint (X : Type) [TopologicalSpace X] : TopCat.of X ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- **Acyclic over the integers in singular cohomology**: `X` is nonempty and `X → pt` induces
isomorphisms `Hⁿ(pt; ℤ) → Hⁿ(X; ℤ)` in integral singular cohomology. -/
def IsSingularAcyclic (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ n, IsIso (singularMap ℤ intCoeff.{0} n (toPoint X))

/-- **Singular mod `p` cohomology disks**: `Hⁱ(X; 𝔽_p)` has rank `1` for `i = n` and `0` for
`i ≠ n`, in singular cohomology. -/
def IsSingularModCohomologyDisk (p : ℕ) (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, rankENat (ZMod p)
    (singularCohomologyOf (TopCat.of X) (ZMod p) (Smith.fieldCoeff.{0, 0} (ZMod p)) i) =
      ((if i = n then 1 else 0 : ℕ) : ℕ∞)

/-- **Integral singular cohomology spheres**: `Hⁱ(X; ℤ) ≅ ℤ^{[i = 0] + [i = n]}`. -/
def IsSingularIntCohomologySphere (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, Nonempty (singularCohomologyOf (TopCat.of X) ℤ intCoeff.{0} i ≃ₗ[ℤ]
    (Fin ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) → ℤ))

variable (R : Type) [CommRing R] (M : ModuleCat.{0} R)

/-- **Čech and singular cohomology agree on a point.** -/
instance isIso_cechToSingular_point (q : ℕ) :
    IsIso (cechToSingular (TopCat.of PUnit.{1}) R M q) :=
  isIso_cechToSingular_of_retract_isOpen R M q (isOpen_univ : IsOpen (univ : Set ℝ))
    (TopCat.ofHom ⟨fun _ => ⟨0, trivial⟩, continuous_const⟩)
    (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) rfl

variable {X : Type} [TopologicalSpace X]

/-- **Acyclicity in Čech and singular cohomology**: if the comparison maps
`Ȟ^q(X; ℤ) → H^q(X; ℤ)` are isomorphisms, `X` is acyclic over the integers in Čech cohomology if
and only if it is so in singular cohomology. -/
theorem isAcyclic_iff_isSingularAcyclic
    (h : ∀ q, IsIso (cechToSingular (TopCat.of X) ℤ intCoeff.{0} q)) :
    IsAcyclic X ↔ IsSingularAcyclic X := by
  refine and_congr_right fun _ => forall_congr' fun n => ?_
  have hsq := cechMap_comp_cechToSingular ℤ intCoeff.{0} n (toPoint X)
  have hc : pointCohomologyMap X intCoeff.{0} n = cechMap ℤ intCoeff.{0} n (toPoint X) := rfl
  rw [hc]
  constructor
  · intro hi
    have : IsIso (cechToSingular (TopCat.of PUnit.{1}) ℤ intCoeff.{0} n ≫
        singularMap ℤ intCoeff.{0} n (toPoint X)) := hsq ▸ inferInstance
    exact IsIso.of_isIso_comp_left (cechToSingular (TopCat.of PUnit.{1}) ℤ intCoeff.{0} n) _
  · intro hi
    have : IsIso (cechMap ℤ intCoeff.{0} n (toPoint X) ≫
        cechToSingular (TopCat.of X) ℤ intCoeff.{0} n) := hsq.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (cechToSingular (TopCat.of X) ℤ intCoeff.{0} n)

/-- **Mod `p` cohomology disks in Čech and singular cohomology**: if the comparison maps
`Ȟ^q(X; 𝔽_p) → H^q(X; 𝔽_p)` are isomorphisms, `X` is a mod `p` Čech cohomology `n`-disk relative
to `∅` if and only if it is a mod `p` singular cohomology `n`-disk. -/
theorem isModCohomologyDisk_iff_isSingularModCohomologyDisk (p : ℕ) [Fact p.Prime] (n : ℕ)
    (h : ∀ q, IsIso (cechToSingular (TopCat.of X) (ZMod p) (Smith.fieldCoeff.{0, 0} (ZMod p)) q)) :
    IsModCohomologyDisk p X ∅ n ↔ IsSingularModCohomologyDisk p X n :=
  forall_congr' fun i => by
    rw [rankENat_congr (asIso (cechToSingular (TopCat.of X) (ZMod p)
      (Smith.fieldCoeff.{0, 0} (ZMod p)) i)).toLinearEquiv]

/-- **Integral cohomology spheres in Čech and singular cohomology**: if the comparison maps
`Ȟ^q(X; ℤ) → H^q(X; ℤ)` are isomorphisms, `X` is an integral Čech cohomology `n`-sphere if and only
if it is an integral singular cohomology `n`-sphere. -/
theorem isIntCohomologySphere_iff_isSingularIntCohomologySphere (n : ℕ)
    (h : ∀ q, IsIso (cechToSingular (TopCat.of X) ℤ intCoeff.{0} q)) :
    IsIntCohomologySphere X n ↔ IsSingularIntCohomologySphere X n :=
  forall_congr' fun i => by
    let e := (asIso (cechToSingular (TopCat.of X) ℤ intCoeff.{0} i)).toLinearEquiv
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

variable [T2Space X] [SecondCountableTopology X] (E : Type) [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]

include E

/-- **Acyclicity of manifolds in Čech and singular cohomology**: a Hausdorff, second countable
topological manifold modelled on a finite-dimensional real normed space is acyclic over the
integers in Čech cohomology if and only if it is so in singular cohomology. -/
theorem isAcyclic_iff_isSingularAcyclic_of_chartedSpace : IsAcyclic X ↔ IsSingularAcyclic X :=
  isAcyclic_iff_isSingularAcyclic fun q => isIso_cechToSingular_of_chartedSpace ℤ _ E q

/-- **Mod `p` cohomology disks of manifolds in Čech and singular cohomology**: a Hausdorff,
second countable topological manifold modelled on a finite-dimensional real normed space is a mod
`p` Čech cohomology `n`-disk relative to `∅` if and only if it is a mod `p` singular cohomology
`n`-disk. -/
theorem isModCohomologyDisk_iff_isSingularModCohomologyDisk_of_chartedSpace (p : ℕ)
    [Fact p.Prime] (n : ℕ) : IsModCohomologyDisk p X ∅ n ↔ IsSingularModCohomologyDisk p X n :=
  isModCohomologyDisk_iff_isSingularModCohomologyDisk p n fun q =>
    isIso_cechToSingular_of_chartedSpace (ZMod p) _ E q

/-- **Integral cohomology spheres among manifolds in Čech and singular cohomology**: a Hausdorff,
second countable topological manifold modelled on a finite-dimensional real normed space is an
integral Čech cohomology `n`-sphere if and only if it is an integral singular cohomology
`n`-sphere. -/
theorem isIntCohomologySphere_iff_isSingularIntCohomologySphere_of_chartedSpace (n : ℕ) :
    IsIntCohomologySphere X n ↔ IsSingularIntCohomologySphere X n :=
  isIntCohomologySphere_iff_isSingularIntCohomologySphere n fun q =>
    isIso_cechToSingular_of_chartedSpace ℤ _ E q

end TopComb.Cech
