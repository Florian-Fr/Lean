module

public import TopComb.Cohomology.SpherePeriodCellular
public import TopComb.GCW.FreeExtension
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Free actions on oriented integral homology spheres

For a free action the cellular chains are free over the group ring.
The ordinary integral orientation identifies the top homology with
`ℤ` and invariance of the orientation makes this equivariant.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology Set

namespace TopComb.SpherePeriod

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

local notation "Z" => (𝟙_ (Rep ℤ G))
local notation "A" => ModuleCat.of ℤ ℤ

/-- The augmentation is equivariant on zeroth homology. -/
def augmentation (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [PathConnectedSpace X] :
    homologyRep G ℤ X 0 ≅ 𝟙_ (Rep ℤ G) := by
  have : PathConnectedSpace (TopCat.of X) := inferInstanceAs (PathConnectedSpace X)
  let e := asIso ((TopCat.of X).singularHomology₀ε A)
  refine repIso e (fun g => ?_)
  change _ = (TopCat.of X).singularHomology₀ε A ≫ 𝟙 _
  rw [Category.comp_id]
  exact TauCeti.singularHomologyMap_singularHomology₀ε A (smulTop G X g)

/-- A generator of the integral homology of the sphere which is fixed by the action. -/
def orientation {n : ℕ} (e : (homologyRep G ℤ X n).V ≃ₗ[ℤ] ℤ)
    (ho : ∀ (g : G) x, (homologyRep G ℤ X n).ρ g x = x) :
    homologyRep G ℤ X n ≅ Z :=
  Rep.mkIso (ρ := (homologyRep G ℤ X n).ρ) (σ := (Z).ρ)
    (Representation.Equiv.mk e fun g => LinearMap.ext fun x => congrArg e (ho g x))

/-- An oriented integral homology sphere, specified in singular homology. -/
structure Sphere (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (n : ℕ) where
  positive : 0 < n
  connected : PathConnectedSpace X
  generator : (homologyRep G ℤ X n).V ≃ₗ[ℤ] ℤ
  preserves : ∀ (g : G) x, (homologyRep G ℤ X n).ρ g x = x
  vanish : ∀ i, i ≠ 0 → i ≠ n → IsZero (homologyRep G ℤ X i)

end TopComb.SpherePeriod

namespace TopComb.SpherePeriod

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  (K : GCWComplex G (univ : Set X)) (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥)
  (hbounded : ∃ m : ℕ, ∀ i > m, IsEmpty (K.cell i))

include hfree in
/-- Cellular chains of a free action are projective over the integral group ring. -/
theorem projective_chains (i : ℕ) : Projective ((K.cellularChains ℤ).X i) :=
  Projective.of_iso (K.cellularChainsIsoFree ℤ i
    (K.isotropy_eq_bot_of_free (fun x _ _ => hfree x) i)) inferInstance

include hbounded in
theorem bounded_chains : ∃ m : ℕ, ∀ i > m, IsZero ((K.cellularChains ℤ).X i) := by
  obtain ⟨m, hm⟩ := hbounded
  refine ⟨m, fun i hi => ?_⟩
  have := hm i hi
  exact K.isZero_cellularChains_X_of_isEmpty ℤ i

variable {n : ℕ} (h : Sphere G X n)

/-- The spherical projective complex attached to the action. -/
def resolution : Oriented (K.cellularChains ℤ) n where
  positive := h.positive
  bounded := bounded_chains K hbounded
  projective := projective_chains K hfree
  free i := Module.Free.of_basis (K.cellularBasis ℤ i)
  augmentation := letI := h.connected
                  equivariantComparison K 0 ≪≫ augmentation G X
  orientation := equivariantComparison K n ≪≫ orientation h.generator h.preserves
  vanish i hi hj := (h.vanish i hi hj).of_iso (equivariantComparison K i)

variable [Fintype G]

/-- The transgressed integral Euler class in the degree one higher than the sphere. -/
def euler : tateCohomology (𝟙_ (Rep ℤ G)) ((n : ℤ) + 1) :=
  (resolution K hfree hbounded h).euler

/-- **tom Dieck III (4.44).** For an oriented free finite-dimensional action
on an integral homology sphere, cup product by its Euler class gives
periodicity for every integral coefficient representation in all Tate degrees. -/
theorem periodicity : IsPeriod (euler K hfree hbounded h) :=
  (resolution K hfree hbounded h).euler_period

end TopComb.SpherePeriod
