module

public import TopComb.GCW.OrbitSpaceCW
public import TopComb.GCW.OrbitFree
public import TopComb.GCW.OrbitFunctor

/-!
# Chapter II, Section 3. Passing to the component group

T. tom Dieck, *Transformation Groups*, Exercise II.1.17.2 (p. 103) and
II(3.1)–(3.5) (pp. 111–113). The group may be compact and locally path-connected,
in particular compact Lie. The chains on the original space are the singular
homology of successive skeleta. Translation acts through the component group
by homotopy invariance. Projection to the quotient induces an isomorphism
because it preserves the path components of the parameter space of each
family of attached disks.

We allow arbitrary cell isotropy in the comparison. Freeness off the base
gives the free module description and the formula for equivariant cochains.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open CategoryTheory Limits Topology Set TopComb TopComb.RelGCWComplex
open TopComb.OrbitProjection

attribute [local instance] OrbitProjection.continuousSMul discrete_components
  pathConnected_component t2_orbits

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D)

omit [IsTopologicalGroup G] in
/-- **Exercise II.1.17.2.** A relative complex for a compact group
has an ordinary relative CW structure on the orbit pair, with the
images of the skeleta as its skeleta. -/
theorem exercise_II_1_17_2 [CompactSpace G] [T2Space X] :
    letI : T2Space (MulAction.orbitRel.Quotient G X) := t2Space_orbitRel_quotient
    ∃ _ : RelCWComplex (full G '' C) (full G '' D),
      ∀ i : ℕ, (RelCWComplex.skeletonLT (full G '' C) (i : ℕ∞) : Set _) =
        full G '' K.skeletonLT i :=
  letI : T2Space (MulAction.orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  K.orbitCW

variable [LocallyPathConnectedSpace G]

local notation "G₀" => Subgroup.connectedComponentOfOne G

/-- **Display II(3.1).** The actual skeletal homology groups carry the
action of the components by translation. The differential is the boundary
of the triple of three consecutive skeleta. -/
theorem display_II_3_1_components (n : ℕ) (g : G) :
    ((K.componentChains ℤ G₀).X n).ρ (g : G ⧸ G₀) =
      (TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of ℤ ℤ) n).hom ∧
    ((K.componentChains ℤ G₀).d (n + 1) n).hom.toLinearMap =
      ((K.filteredTriple n).singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n).hom :=
  ⟨K.componentAction_mk ℤ G₀ n g, K.componentChains_d ℤ G₀ n⟩

variable (M : Rep ℤ (G ⧸ Subgroup.connectedComponentOfOne G))

/-- **Display II(3.2).** Precomposition with the cellular boundary. -/
theorem display_II_3_2_components (n : ℕ)
    (a : (K.componentChains ℤ G₀).X n ⟶ M) :
    (K.componentCochains ℤ G₀ M).d n (n + 1) a =
      (K.componentChains ℤ G₀).d (n + 1) n ≫ a := rfl

/-- **Display II(3.3).** Equivariant cohomology with component group coefficients. -/
theorem display_II_3_3_components (n : ℕ) :
    K.componentCohomology ℤ G₀ M n = (K.componentCochains ℤ G₀ M).homology n := rfl

omit [ContinuousSMul G X] in
/-- **Display II(3.4), orbit complex.** The quotient pair inherits a
component group complex whose skeleta are precisely the images of the original ones. -/
theorem display_II_3_4_skeleta (n : ℕ) :
    (K.orbitComplex G₀).skeletonLT n = proj G₀ '' K.skeletonLT n := rfl

omit [TopologicalSpace X] [ContinuousSMul G X] [LocallyPathConnectedSpace G] in
/-- **Display II(3.4), free action.** If G acts freely outside the base,
the component group acts freely outside the quotient base. -/
theorem display_II_3_4_free (h : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) :
    ∀ y ∈ proj G₀ '' C, y ∉ proj G₀ '' D → MulAction.stabilizer (G ⧸ G₀) y = ⊥ :=
  orbit_free G₀ h

section Compact

variable [CompactSpace G] [T2Space X]

/-- **Display II(3.4), chains.** Projection is an isomorphism of chain
complexes of modules over the component group. -/
def display_II_3_4_chains :
    K.componentChains ℤ G₀ ≅ (K.orbitComplex G₀).cellularChains ℤ :=
  K.componentChainsIso G₀ ℤ

/-- The isomorphism is the homology map of the orbit projection on each pair. -/
theorem display_II_3_4_projection (n : ℕ) :
    letI := (K.orbitComplex G₀).toRelCWComplex
    ((display_II_3_4_chains K).hom.f n).hom.toLinearMap =
      (TopPair.singularHomologyMap (K.componentProjection G₀ n) (ModuleCat.of ℤ ℤ) n).hom :=
  K.componentChainsIso_hom G₀ ℤ n

/-- **Display II(3.4), cochains.** The inverse comparison is pullback. -/
theorem display_II_3_4_cochains (n : ℕ)
    (a : ((K.orbitComplex G₀).cellularChains ℤ).X n ⟶ M) :
    (K.componentCochainsIso G₀ ℤ M).hom.f n a = (display_II_3_4_chains K).hom.f n ≫ a :=
  K.componentCochainsIso_apply G₀ ℤ M n a

/-- **Display II(3.4).** Equivariant cellular cohomology of the original pair
and of the orbit pair by the identity component are isomorphic in all degrees. -/
def display_II_3_4 (n : ℕ) :
    K.componentCohomology ℤ G₀ M n ≅ (K.orbitComplex G₀).cellularCohomology ℤ M n :=
  K.componentCohomologyIso G₀ ℤ M n

theorem display_II_3_4_inv (n : ℕ) :
    (display_II_3_4 K M n).inv =
      HomologicalComplex.homologyMap (K.componentCochainsIso G₀ ℤ M).hom n :=
  K.componentCohomologyIso_inv G₀ ℤ M n

end Compact

/-- **p. 113.** The cellular basis consists of translated characteristic images
of the disk generator. Its orientation is given by iterated suspension. -/
theorem display_II_3_4_generator (n : ℕ) (j : K.cell n) (g : G) :
    K.componentBasis G₀ ℤ n ⟨j, (g : G ⧸ G₀)⟩ =
      TopPair.singularHomologyMap (K.componentDisk n j g) (ModuleCat.of ℤ ℤ) n
        (DiskFamily.gen ℤ Unit n ()) :=
  K.componentBasis_apply G₀ ℤ n j g

/-- **p. 113.** The action permutes the basis through the component group. -/
theorem display_II_3_4_basis (n : ℕ) (q : G ⧸ G₀) (i : K.componentIndex G₀ n) :
    ((K.componentChains ℤ G₀).X n).ρ q (K.componentBasis G₀ ℤ n i) =
      K.componentBasis G₀ ℤ n ⟨i.1, q • i.2⟩ :=
  K.componentBasis_smul G₀ ℤ n q i

/-- **p. 113.** Freeness on the original equivariant cells. -/
def display_II_3_4_free_module (n : ℕ) (hf : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) :
    Rep.free ℤ (G ⧸ G₀) (K.cell n) ≅ (K.componentChains ℤ G₀).X n :=
  K.componentChainsIsoFree G₀ ℤ n (K.isotropy_eq_bot_of_free hf n)

/-- **p. 113.** Equivariant cochains on a relatively free complex are
functions on the original equivariant cells. -/
def display_II_3_4_functions (n : ℕ) (hf : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥) :
    (K.componentCochains ℤ G₀ M).X n ≃+ (K.cell n → M) :=
  { (K.componentCochainsEquiv G₀ ℤ M n (K.isotropy_eq_bot_of_free hf n)).toEquiv with
    map_add' := (K.componentCochainsEquiv G₀ ℤ M n (K.isotropy_eq_bot_of_free hf n)).map_add }

theorem display_II_3_4_vanishing (n : ℕ) [IsEmpty (K.cell n)] :
    IsZero (K.componentCohomology ℤ G₀ M n) :=
  K.isZero_componentCohomology_of_isEmpty G₀ ℤ M n

/-- **Display II(3.5).** Pullback for equivariant cellular maps on the
original spaces with their component group actions on chains. -/
theorem display_II_3_5_components {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {E F : Set Y} {L : RelGCWComplex G E F}
    (f : K.CellularGMap L) (n : ℕ) (a : (L.componentChains ℤ G₀).X n ⟶ M) :
    (f.componentCochainsMap ℤ G₀ M).f n a = (f.componentChainsMap ℤ G₀).f n ≫ a :=
  f.componentCochainsMap_apply ℤ G₀ M n a

end TomDieck
