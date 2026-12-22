module

public import TopComb.TransformationGroups.FreeOrbitDimension
public import TopComb.TransformationGroups.StrataEstimates

/-!
# Dimension of inverse images for locally smooth actions

On a single stratum, restrict the orbit map to its image and apply the
bundle dimension bound. Bredon's dimension formula for a union of strata
then gives the bound for an arbitrary inverse image. For an action with
principal isotropy H, all orbit dimensions are bounded by the dimension of G/H.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

local notation "π" => Quotient.mk (orbitRel G X)

include hG

/-- In a single stratum, adding the dimension of an orbit to the dimension
of a subset of the orbit space bounds the dimension of its inverse image. -/
theorem coveringDim_preimage_orbitRel_inter_pointsOfType_le [MetrizableSpace X]
    (K : Subgroup G) (B : Set (orbitRel.Quotient G X)) :
    coveringDim (π ⁻¹' B ∩ pointsOfType G K : Set X) ≤
      coveringDim B + coveringDim (G ⧸ K) := by
  have := hG.isTopologicalGroup
  rcases (pointsOfType G K : Set X).eq_empty_or_nonempty with hem | ⟨x, hx⟩
  · rw [hem, inter_empty, coveringDim_of_isEmpty]
    exact bot_le
  rw [pointsOfType_eq_of_mem hx, ← coveringDim_quotient_eq_of_mk_eq (K := stabilizer G x) hx]
  obtain ⟨d, hd, hloc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (G := G) (x := x) (continuous_id.smul continuous_const))
  rw [hd]
  let T := pointsOfTypeSubMulAction G (stabilizer G x) (X := X)
  have : MetrizableSpace T := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := T)
  have ht (y : T) : IsOrbitOfType (orbit G y) (stabilizer G x) := by
    apply orbitTypeOf_eq_mk_iff_isOrbitOfType.mp
    have he : stabilizer G y = stabilizer G y.val := by
      ext g
      simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
    change OrbitType.mk (stabilizer G y) = _
    rw [he]
    exact y.2
  let j := orbitSpaceMap ((↑) : T → X) fun g y => SubMulAction.val_smul g y
  have hb : coveringDim (j ⁻¹' B) ≤ coveringDim B :=
    ((isEmbedding_orbitSpaceMap_subtype T).restrictPreimage B).coveringDim_le
  let i : ↥(π ⁻¹' B ∩ pointsOfType G (stabilizer G x)) → T := fun y => ⟨y.1, y.2.2⟩
  have hi : IsEmbedding i := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    IsEmbedding.subtypeVal
  have he := hi.codRestrict (Quotient.mk (orbitRel G T) ⁻¹' (j ⁻¹' B)) fun y => y.2.1
  exact he.coveringDim_le.trans ((coveringDim_preimage_le_add_of_bundleCharts
    continuous_quotient_mk' (exists_bundleChart_orbitRel_of_oneType hG ht) hloc
    (j ⁻¹' B)).trans (add_le_add_left hb _))

variable [SecondCountableTopology X] [T2Space X] (hX : IsLocallySmooth G X)

include hX

/-- An upper bound on the dimensions of the orbits above B gives an additive
dimension bound for the entire inverse image, with no restriction on the
number of orbit types meeting that subset. -/
theorem coveringDim_preimage_orbitRel_le_of_locallySmooth (B : Set (orbitRel.Quotient G X))
    {d : WithBot ℕ∞} (hd : ∀ x : X, π x ∈ B → coveringDim (orbit G x) ≤ d) :
    coveringDim (π ⁻¹' B) ≤ coveringDim B + d := by
  have := hG.isTopologicalGroup
  have := hX.metrizableSpace hG
  rw [coveringDim_eq_iSup_inter_pointsOfType hG hX]
  refine iSup_le fun K => ?_
  rcases (π ⁻¹' B ∩ pointsOfType G K : Set X).eq_empty_or_nonempty with hem | ⟨x, hx, hK⟩
  · rw [hem, coveringDim_of_isEmpty]
    exact bot_le
  have h := hd x hx
  rw [coveringDim_orbit, coveringDim_quotient_eq_of_mk_eq (K := stabilizer G x) hK] at h
  exact (coveringDim_preimage_orbitRel_inter_pointsOfType_le hG K B).trans (add_le_add_right h _)

/-- An inverse image under the orbit projection has dimension at most
the dimension of the subset plus the dimension of a principal orbit. -/
theorem coveringDim_preimage_orbitRel_le_of_isPrincipalIsotropy {H : Subgroup G}
    (hH : IsPrincipalIsotropy G X H) (B : Set (orbitRel.Quotient G X)) :
    coveringDim (π ⁻¹' B) ≤ coveringDim B + coveringDim (G ⧸ H) :=
  coveringDim_preimage_orbitRel_le_of_locallySmooth hG hX B
    fun x _ => coveringDim_orbit_le_of_isPrincipalIsotropy hG hH x

end TopComb
