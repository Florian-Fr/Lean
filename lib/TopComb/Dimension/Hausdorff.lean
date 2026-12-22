module

public import TopComb.Dimension.EmptyInterior
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Covering dimension from Hausdorff dimension in finite-dimensional spaces

Almost every translation of a set of Hausdorff dimension less than n + 1
misses the points with more than n rational coordinates. The rational
coordinate strata then give a cover by n + 1 zero-dimensional sets.
-/

@[expose] public section

open Set TopologicalSpace Topology MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal NNReal Classical

namespace TopComb

private theorem ae_restrict_avoid_of_dimH_lt {m : ℕ} (J : Set (Fin m)) {Z : Set (J → ℝ)}
    (h : dimH Z < J.ncard) :
    ∀ᵐ t : Fin m → ℝ, (fun i : J => t i) ∉ Z := by
  classical
  have hm : ∀ᵐ z : J → ℝ, z ∉ Z := by
    apply compl_mem_ae_iff.mpr
    have hd : dimH Z < ((Fintype.card J : ℝ≥0) : ℝ≥0∞) := by
      rwa [ENNReal.coe_natCast, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simpa only [NNReal.coe_natCast, hausdorffMeasure_pi_real] using
      hausdorffMeasure_of_dimH_lt hd
  have hp : QuasiMeasurePreserving (fun t : Fin m → ℝ => fun i : J => t i) volume volume :=
    (quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
      (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) (· ∈ J)).quasiMeasurePreserving
  exact hp.ae hm

private theorem hasCoveringDimLE_euclidean_of_dimH_lt {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hd : dimH S < ↑(n + 1 : ℕ)) :
    HasCoveringDimLE S n := by
  classical
  let f (J : Set (Fin m)) (q : J → ℚ) (x : EuclideanSpace ℝ (Fin m)) :=
    fun i : J => (q i : ℝ) - x i
  have h : ∀ᵐ t : Fin m → ℝ, ∀ (J : Set (Fin m)) (q : J → ℚ), n < J.ncard →
      (fun i : J => t i) ∉ f J q '' S := by
    refine ae_all_iff.mpr fun J => ae_all_iff.mpr fun q => ae_all_iff.mpr fun hJ => ?_
    have hf : Differentiable ℝ (f J q) := differentiable_pi.mpr fun i =>
      differentiable_const _ |>.sub (EuclideanSpace.proj (𝕜 := ℝ) i.val).differentiable
    exact ae_restrict_avoid_of_dimH_lt J
      (hf.differentiableOn.dimH_image_le.trans_lt (hd.trans_le (Nat.cast_le.mpr hJ)))
  obtain ⟨t, ht⟩ := h.exists
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 t
  let Z := fun k : Fin (n + 1) => rationalCoordStratum m k.val
  have hz (x : S) : x.val + v ∈ ⋃ k, Z k := by
    let J := {i : Fin m | (x.val + v) i ∈ range ((↑) : ℚ → ℝ)}
    have hJ : J.ncard ≤ n := by
      by_contra! hlt
      choose q hq using fun i : J =>
        (show ∃ a : ℚ, (a : ℝ) = x.val i + t i from i.property)
      exact ht J q hlt ⟨x, x.property, funext fun i => by
        change (q i : ℝ) - x.val i = t i
        rw [hq i, add_sub_cancel_left]⟩
    exact mem_iUnion.mpr ⟨⟨J.ncard, Nat.lt_succ_of_le hJ⟩, rfl⟩
  have he : IsEmbedding (fun x : S => x.val + v) :=
    (Homeomorph.addRight v).isEmbedding.comp IsEmbedding.subtypeVal
  exact (he.codRestrict _ hz).hasCoveringDimLE (coveringDim_le_iff.mp
    (coveringDim_iUnion_fin_succ_le Z fun k => hasCoveringDimLE_rationalCoordStratum _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {n : ℕ}

/-- Any subset of a finite-dimensional real normed space of Hausdorff dimension
strictly below n + 1 has covering dimension at most n. -/
theorem hasCoveringDimLE_of_dimH_lt (hd : dimH S < ↑(n + 1 : ℕ)) :
    HasCoveringDimLE S n := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    (LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm).toContinuousLinearEquiv
  have he := e.toHomeomorph.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ S)))
  exact (he.codRestrict (e '' S) fun x => ⟨x, x.property, rfl⟩).hasCoveringDimLE
    (hasCoveringDimLE_euclidean_of_dimH_lt ((e.dimH_image S).trans_lt hd))

/-- The non-strict bound suffices for smooth images of manifolds. -/
theorem hasCoveringDimLE_of_dimH_le (hd : dimH S ≤ n) : HasCoveringDimLE S n :=
  hasCoveringDimLE_of_dimH_lt (hd.trans_lt (Nat.cast_lt.mpr n.lt_succ_self))

end TopComb
