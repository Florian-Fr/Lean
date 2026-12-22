module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.AbsoluteRelative
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative

/-!
# Cap products on excisive triads

For three spaces `(X, U, V)` with `U, V ⊆ X`, the Alexander–Whitney diagonal with
relative targets factors through chains modulo the **sum** of the subcomplexes
of `U` and `V`. The small-chain comparison identifies the homology of this
quotient with `Hₙ(X, U ∪ V)` for excisive triads. This gives the projection formula
used in Chapter 3 of Kushkuley and Balanov.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopCat TopPair

universe w v u

namespace TopComb.EquivHopf

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  {X Y : TopCat.{w}} {U V : Set X} {U' V' : Set Y}

/-- The excision condition for a triad with coefficients in `T`. The quotient by
chains in either member computes homology relative to the union. -/
def IsExcisiveTriad (T : C) (U V : Set X) : Prop :=
  ∀ n : ℕ, IsIso (SSetPair.homologyMap (smallSingularSubcomplexPairToUnion U V) T n)

/-- It suffices for both members to be open in their union. -/
theorem isExcisiveTriad_of_isOpen_in_union (T : C)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    IsExcisiveTriad T U V := by
  intro n
  let i := smallSingularSubcomplexPairToUnion U V
  have hl : QuasiIso (SSet.chainComplexMap i.left T) := by
    dsimp only [i]
    rw [smallSingularSubcomplexPairToUnion_left]
    exact quasiIso_chainComplexMap_smallSingularSubcomplexToUnion T U V hU hV
  have hi : IsIso (SSet.chainComplexMap i.right T) := by
    dsimp only [i]
    rw [chainComplexMap_smallSingularSubcomplexPairToUnion_right]
    exact IsIso.id _
  have hr : QuasiIso (SSet.chainComplexMap i.right T) := quasiIso_of_isIso _
  exact SSetPair.isIso_homologyMap_of_quasiIso i T n

/-- In particular, two open complements of closed supports form an excisive triad. -/
theorem isExcisiveTriad_of_isOpen (T : C) (hU : IsOpen U) (hV : IsOpen V) :
    IsExcisiveTriad T U V :=
  isExcisiveTriad_of_isOpen_in_union T (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val)

variable [MonoidalCategory C] [MonoidalPreadditive C] {R S T M N : C}
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]
  (k : Type*) [Ring k] [Linear k C] [MonoidalLinear k C]
  (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N)

/-- Cap product on chains modulo the sum of the two subcomplexes, on homology.
This version needs no excision assumption. -/
def smallTriadCap (U V : Set X) (p q n : ℕ) (h : p + q = n) :
    (ofSubset U).singularCohomology R k M p →ₗ[k]
      ((X.smallSingularSubcomplex ![U, V]).pair.homology T n ⟶
        (ofSubset V).singularHomology N q) :=
  TauCeti.ChainComplex.cap k (relativeAlexanderWhitneyDiagonal U V u)
    ((toSSetPair.obj (ofSubset V)).chainComplexPairing μ) p q n h

/-- Naturality before applying the small-chain comparison. -/
theorem smallTriadCap_naturality (f : X ⟶ Y) (hu : Set.MapsTo f U U')
    (hv : Set.MapsTo f V V') (p q n : ℕ) (h : p + q = n)
    (a : (ofSubset U').singularCohomology R k M p) :
    smallTriadCap k u μ U V p q n h (TopPair.singularCohomologyMap (ofSubsetMap f hu) p a) ≫
        TopPair.singularHomologyMap (ofSubsetMap f hv) N q =
      SSetPair.homologyMap (smallSingularSubcomplexPairMap f hu hv) T n ≫
        smallTriadCap k u μ U' V' p q n h a :=
  TauCeti.ChainComplex.cap_naturality _ _ _ _ _ _ _ _
    (relativeAlexanderWhitneyDiagonal_naturality f hu hv u)
    (SSetPair.chainComplexPairing_naturality (toSSetPair.map (ofSubsetMap f hv)) μ).symm
    p q n h a

/-- Cap product `Hᵖ(X, U) × Hₙ(X, U ∪ V) → H_q(X, V)` on an excisive triad. -/
def triadCap (he : IsExcisiveTriad T U V) (p q n : ℕ) (h : p + q = n) :
    (ofSubset U).singularCohomology R k M p →ₗ[k]
      ((ofSubset (U ∪ V)).singularHomology T n ⟶ (ofSubset V).singularHomology N q) := by
  have := he n
  let j := inv (SSetPair.homologyMap (smallSingularSubcomplexPairToUnion U V) T n)
  exact
    { toFun := fun a => j ≫ smallTriadCap k u μ U V p q n h a
      map_add' := by intros; rw [map_add, Preadditive.comp_add]
      map_smul' := by intros; rw [map_smul, Linear.comp_smul]; rfl }

/-- Computing the cap on the image of a small relative cycle. -/
@[reassoc]
theorem smallToUnion_triadCap (he : IsExcisiveTriad T U V) (p q n : ℕ) (h : p + q = n)
    (a : (ofSubset U).singularCohomology R k M p) :
    SSetPair.homologyMap (smallSingularSubcomplexPairToUnion U V) T n ≫
      triadCap k u μ he p q n h a = smallTriadCap k u μ U V p q n h a := by
  have := he n
  exact IsIso.hom_inv_id_assoc _ _

/-- The projection formula on excisive triads. Both members of the triad may
change under the map. -/
theorem triadCap_naturality (he : IsExcisiveTriad T U V) (he' : IsExcisiveTriad T U' V')
    (f : X ⟶ Y) (hu : Set.MapsTo f U U') (hv : Set.MapsTo f V V')
    (p q n : ℕ) (h : p + q = n) (a : (ofSubset U').singularCohomology R k M p) :
    triadCap k u μ he p q n h (TopPair.singularCohomologyMap (ofSubsetMap f hu) p a) ≫
        TopPair.singularHomologyMap (ofSubsetMap f hv) N q =
      TopPair.singularHomologyMap (ofSubsetMap f (hu.union_union hv)) T n ≫
        triadCap k u μ he' p q n h a := by
  have := he n
  rw [← cancel_epi (SSetPair.homologyMap (smallSingularSubcomplexPairToUnion U V) T n),
    smallToUnion_triadCap_assoc, smallTriadCap_naturality]
  unfold TopPair.singularHomologyMap
  rw [← Category.assoc, ← SSetPair.homologyMap_comp,
    smallSingularSubcomplexPairToUnion_comp_ofSubsetMap, SSetPair.homologyMap_comp,
    Category.assoc, smallToUnion_triadCap]

end TopComb.EquivHopf
