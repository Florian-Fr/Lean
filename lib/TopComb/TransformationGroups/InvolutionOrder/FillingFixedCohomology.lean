module

public import TopComb.Cech.HomeomorphVanishing
public import TopComb.Cech.InvolutionParity.InvariantRank
public import TopComb.Cech.RationalCoefficients
public import TopComb.EulerCharacteristic.CompactRetract
public import TopComb.EulerCharacteristicBundles.BundleRetracts
public import TopComb.EquivariantRetracts.Products
public import TopComb.TransformationGroups.InvolutionOrder.ArcsSectors
public import TopComb.TransformationGroups.InvolutionOrder.FillingFixedSet

@[expose] public section

/-!
# Rational cohomology of compact retracts of the fixed set of an involution of `ℝᴺ`

By the theorem of P. A. Smith, the fixed set `F` of a smooth involution of `ℝᴺ` has the mod `2`
cohomology of a point. It is a Euclidean neighborhood retract (`TopComb.isENR_fixed_euclidean`), so
the integral cohomology of a compact retract `Z` of `F` is finitely generated, and its rank in
positive degrees is at most the dimension of the mod `2` cohomology, which is `0`. Hence the
rational cohomology of `Z` vanishes in positive degrees
(`TopComb.subsingleton_cohomology_retract_fixed`).
-/

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- **The fixed set of a smooth involution of a euclidean space** is a Euclidean neighborhood
retract. -/
theorem isENR_fixed_euclidean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E → E} (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) :
    IsENR {x | J x = x} := by
  classical
  let F : Set E := {x | J x = x}
  have key : ∀ x : F, ∃ W : Set F, IsOpen W ∧ x ∈ W ∧ IsENR W := fun x => by
    obtain ⟨e, h1, -, -, -, h5⟩ := exists_linearizing_inverse hJ hi x.2
    let L := fderiv ℝ J x
    have hLL : ∀ z ∈ e.source, L (L (e z)) = e z := fun z hz => by
      have h6 := (h5 _ (h5 z hz).1).2
      rwa [(h5 z hz).2, hi z, eq_comm] at h6
    let W : Set F := Subtype.val ⁻¹' e.source
    have hW : IsOpen W := e.open_source.preimage continuous_subtype_val
    let a : E → E := fun z => (1 / 2 : ℝ) • (e z + L (e z))
    let U : Set E := e.source ∩ a ⁻¹' e.target
    have ha : ContinuousOn a e.source := by
      have := e.continuousOn
      exact (this.add (L.continuous.comp_continuousOn this)).const_smul _
    have hU : IsOpen U := ha.isOpen_inter_preimage e.open_source e.open_target
    have haF : ∀ z ∈ e.source, J z = z → a z = e z := fun z hz hz' => by
      have h6 := (h5 z hz).2
      rw [hz'] at h6
      change (1 / 2 : ℝ) • (e z + L (e z)) = e z
      rw [← h6]
      module
    have hfix : ∀ z ∈ U, J (e.symm (a z)) = e.symm (a z) := fun z hz => by
      refine e.injOn (h5 _ (e.map_target hz.2)).1 (e.map_target hz.2) ?_
      rw [(h5 _ (e.map_target hz.2)).2, e.right_inv hz.2]
      change L ((1 / 2 : ℝ) • (e z + L (e z))) = (1 / 2 : ℝ) • (e z + L (e z))
      rw [map_smul, map_add, hLL z hz.1, add_comm]
    let r : E → W := fun z => if h : z ∈ U then
      ⟨⟨e.symm (a z), hfix z h⟩, e.map_target h.2⟩ else ⟨x, h1⟩
    refine ⟨W, hW, h1, isENR_of_retraction (g := fun z : W => (z : E))
      (continuous_subtype_val.comp continuous_subtype_val) hU (fun z => ⟨z.2, ?_⟩) (r := r) ?_
      fun z => ?_⟩
    · change a z ∈ e.target
      rw [haF z z.2 z.1.2]
      exact e.map_source z.2
    · refine IsEmbedding.subtypeVal.continuousOn_iff.2
        (IsEmbedding.subtypeVal.continuousOn_iff.2 ?_)
      refine (e.continuousOn_symm.comp (ha.mono inter_subset_left) fun z hz => hz.2).congr ?_
      intro z hz
      exact congrArg (fun w : W => (w : E)) (dite_eq_left hz)
    · have hz : (z : E) ∈ U := ⟨z.2, by
        change a z ∈ e.target
        rw [haF z z.2 z.1.2]
        exact e.map_source z.2⟩
      refine Subtype.ext (Subtype.ext ?_)
      simp only [r, hz, dite_true]
      rw [haF z z.2 z.1.2, e.left_inv z.2]
  choose W hW hxW hE using key
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have : Countable T := hT.to_subtype
  let ψ := (toEuclidean (E := E)).toHomeomorph
  refine IsENR.of_countable_isOpen_cover (U := fun x : T => W x) (fun x => hW x) ?_
    (fun x => hE x) (n := finrank ℝ E) fun x => ?_
  · rw [← biUnion_eq_iUnion T fun x _ => W x, hTu]
    exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxW x⟩
  · exact (ψ.isEmbedding.comp (IsEmbedding.subtypeVal.comp
      IsEmbedding.subtypeVal)).hasCoveringDimLE (hasCoveringDimLE_euclideanSpace _)

/-- **Compact retracts of the fixed set** of a smooth involution of `ℝᴺ` have no rational cohomology
in positive degrees. -/
theorem subsingleton_cohomology_retract_fixed {N : ℕ} {J : Euc N → Euc N} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (i : C(Z, {x | J x = x})) (r : C({x | J x = x}, Z)) (hri : ∀ z, r (i z) = z) {j : ℕ}
    (hj : 0 < j) : Subsingleton (FieldCohomology ℚ j Z) := by
  have hZ : IsENR Z := (isENR_fixed_euclidean hJ hi).of_retract i.continuous r.continuous hri
  have hfg := hZ.cohomologyFG
  have h2 : Subsingleton (Cech.cohomology PUnit.{1} {x | J x = x} ∅
      (Smith.fieldCoeff.{0, 0} (ZMod 2)) j) :=
    Smith.subsingleton_of_rankENat_eq_zero
      ((isModCohomologyDisk_fixed (N := N) hi hJ.continuous j).trans (by simp [hj.ne']))
  have h3 : Subsingleton (Cech.cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) j) := by
    refine ⟨fun x y => ?_⟩
    have h : ∀ z, (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{0, 0} (ZMod 2)) j
        i.continuous (fun _ _ => rfl) (empty_subset _)).hom ((Cech.cohomologyMap (G := PUnit.{1})
          .rel (Smith.fieldCoeff.{0, 0} (ZMod 2)) j r.continuous (fun _ _ => rfl)
            (empty_subset _)).hom z) = z := fun z =>
      (Cech.cohomologyMap_apply_comp i.continuous r.continuous continuous_id hri
        (empty_subset _) (empty_subset _) (empty_subset _) z).trans
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_eq_id .rel _ j
          continuous_id _ rfl _)) z)
    rw [← h x, ← h y]
    congr 1
    exact Subsingleton.elim _ _
  have h4 := Cech.finrank_int_le_finrank_mod 2 hfg j
  rw [finrank_zero_of_subsingleton
    (M := Cech.cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, 0} (ZMod 2)) j)] at h4
  have : Module.Finite ℤ (Cech.cohomology PUnit.{1} Z ∅ Cech.intCoeff.{0} j) := hfg.1 j
  have h5 : Subsingleton (Cech.cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{0, 0} ℚ) j) := by
    refine rank_zero_iff.1 ((Cech.rank_rat_eq_rank_int Z ∅ j).trans ?_)
    rw [← finrank_eq_rank, Nat.le_zero.1 h4, Nat.cast_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
  exact Cech.subsingleton_cohomology_succ_of_homeomorph (Homeomorph.refl Z)
    (ULift.moduleEquiv.symm : ℚ ≃ₗ[ℚ] ULift.{0} ℚ) h5

end TopComb
