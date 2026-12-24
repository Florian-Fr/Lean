module

public import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationGroup
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.IntegerGradings
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.RealRepresentations
public import TopComb.KTheory.EquivariantMapDegrees.IntegerGradings

/-!
# The gradings over `RO(G)` and `ℤ` for finite groups

For a finite group `G` the homomorphisms `R(G) × ℤ → RO(G)` and `R(G) × ℤ → ℤ` over a class of
representations are the restrictions of the homomorphisms `TopComb.gradingToReal` and
`TopComb.gradingToInt` which are defined with the representation rings of `G`. If `G` has the
discrete topology, all representations are continuous, and the map `TauCeti.contRepRingToRepRing`
from the group of the continuous real representations to the real representation ring is bijective
(`TauCeti.contRepRingToRepRing_bijective`). Compare T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, II §6, p. 145.
-/

@[expose] public section

noncomputable section

open TauCeti Module

universe u

namespace TopComb

open AdmissibleReps

variable {G : Type u} [Group G] [Finite G]

/-- **The augmentation of a finite group** over a class `𝒜` of representations is the restriction of
the augmentation of `R(G) × ℤ`. -/
theorem gradingToInt_toRepRing {𝒜 : AdmissibleReps G} (x : 𝒜.RepGroup) (n : ℤ) :
    gradingToInt G (𝒜.toRepRing x, n) = intGrading 𝒜 (x, n) := by
  rw [gradingToInt_apply, intGrading_apply]
  refine congrArg (· + n) (DFunLike.congr_fun
    (f := ((gradingToInt G).comp (.inl _ _)).comp 𝒜.toRepRing)
    (g := (intGrading 𝒜).comp (.inl _ _)) (repGroup_hom_ext fun V hV ↦ ?_) x)
  exact ((congrArg (fun y ↦ gradingToInt G (y, 0)) (toRepRing_classOf hV)).trans
    (gradingToInt_repClass V)).trans (intGrading_classOf hV).symm

variable [TopologicalSpace G]

omit [Finite G] in
/-- The class of a continuous real representation maps to its class in the representation ring. -/
theorem contRepRingToRepRing_contRealClass (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] :
    contRepRingToRepRing ℝ G (contRealClass G V) = realClass (G := G) V :=
  contRepRingToRepRing_of _

/-- **The homomorphism `R(G) × ℤ → RO(G)` of a finite group** over the continuous representations is
the restriction of the homomorphism of the representation rings. -/
theorem gradingToReal_toRepRing (x : (continuous G).RepGroup) (n : ℤ) :
    gradingToReal G ((continuous G).toRepRing x, n) =
      contRepRingToRepRing ℝ G (contGradingToReal G (x, n)) := by
  let φ : (continuous G).RepGroup × ℤ →+ repRing ℂ G × ℤ := (continuous G).toRepRing.prodMap (.id ℤ)
  refine DFunLike.congr_fun (f := (gradingToReal G).comp φ)
    (g := (contRepRingToRepRing ℝ G).toAddMonoidHom.comp (contGradingToReal G))
    ((AddMonoidHom.coprod_unique _).symm.trans ((congrArg₂ AddMonoidHom.coprod ?_ ?_).trans
      (AddMonoidHom.coprod_unique _))) (x, n)
  · refine repGroup_hom_ext fun V hV ↦ ?_
    have : ContinuousSMul G V := mem_continuous_iff.1 hV
    refine ((congrArg (fun y ↦ gradingToReal G (y, 0)) (toRepRing_classOf hV)).trans
      (gradingToReal_repClass V)).trans ?_
    refine ((contRepRingToRepRing_contRealClass (G := G) V).symm.trans
      (congrArg _ (contRealification_classOf hV).symm)).trans ?_
    exact congrArg _ (contGradingToReal_fst (classOf hV)).symm
  · refine AddMonoidHom.ext_int ?_
    refine ((congrArg (fun y ↦ gradingToReal G (y, 1)) (map_zero (continuous G).toRepRing)).trans
      (gradingToReal_int 1)).trans ?_
    refine Eq.trans ?_ (congrArg (contRepRingToRepRing ℝ G) (contGradingToReal_snd 1).symm)
    refine (one_zsmul _).trans ((contRepRingToRepRing_contRealClass (G := G)
      (TrivialRep G 1)).symm.trans (congrArg (contRepRingToRepRing ℝ G) ?_))
    exact (one_zsmul (contRealClass G (TrivialRep G 1))).symm

end TopComb
