module

public import TopComb.NonpositiveCurvatureGroups.Overview
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Chapter 8, Section 3: orbit metrics of regular coverings

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 282: Remark 8.3.14.

Let `f : X → Y` be a covering of length spaces that is a local isometry, or more generally preserves
the length of curves. The group `deck f` of deck transformations acts on `X` by isometries. The
covering is regular, `Deck.IsRegular f`, if this group is transitive on the fibres, that is, if `Y`
is the space of its orbits. The length of an element of the fundamental group is `loopLength`
(Definition 8.3.12).
-/

public section

open Set TauCeti Topology TopComb.LengthStructures TopComb.MetricCoverings TopComb.QuasiIsometries
open scoped ENNReal unitInterval

namespace MetricGeometry

/-- **Remark 8.3.14** (p. 282), the condition on the covering: a surjective map `f` is the
projection to the space of orbits of its group of deck transformations if and only if it is
regular. -/
theorem remark_8_3_14_isRegular {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Function.Surjective f) :
    (∀ x₁ x₂, f x₁ = f x₂ ↔ x₁ ∈ MulAction.orbit (deck f) x₂) ↔ Deck.IsRegular f := by
  refine ⟨fun h ↦ Deck.isRegular_iff_exists_apply_eq.2 ⟨hf, fun {x₁ x₂} h1 ↦ ?_⟩,
    fun h x₁ x₂ ↦ h.apply_eq_iff_mem_orbit⟩
  obtain ⟨g, hg⟩ := (h x₂ x₁).1 h1.symm
  exact ⟨g, hg⟩

private theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) : FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext b
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

section Metric

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [IsLengthSpace X] {f : X → Y}

/-- The distance of two points of a fibre is the infimum of the lengths of the elements of the
fundamental group whose monodromy takes the first point to the second one. -/
theorem edist_eq_iInf_loopLength (hc : IsCoveringMap f) (hf : IsArcwiseIsometry f) {y : Y}
    (e e' : f ⁻¹' {y}) : edist (e : X) e' =
      ⨅ (g : FundamentalGroup Y y) (_ : hc.monodromy g.toPath e = e'), loopLength g := by
  have hlen {a b : X} (Γ : Path a b) : eVariationOn (Γ.map hc.continuous) univ =
      eVariationOn Γ univ := by
    have h := hf Γ.extend 0 1 Γ.continuous_extend.continuousOn
    rw [Γ.eVariationOn_extend] at h
    rw [← h]
    exact (Γ.map hc.continuous).eVariationOn_extend.symm
  refine le_antisymm (le_iInf₂ fun g hg ↦ le_iInf₂ fun γ hγ ↦ ?_) (le_of_forall_gt fun c hc' ↦ ?_)
  · -- the lift of a loop is as long as the loop
    subst hγ
    have h0 : γ 0 = f e := γ.source.trans e.2.symm
    have h1 : hc.liftPath γ e h0 1 = (e' : X) :=
      congrArg Subtype.val hg
    let Γ : Path (e : X) e' := ⟨hc.liftPath γ e h0, hc.liftPath_zero _ _ _, h1⟩
    have h2 := eVariationOn.edist_le Γ (mem_univ 0) (mem_univ 1)
    rw [Γ.source, Γ.target, ← hlen Γ] at h2
    refine h2.trans_eq (congrArg (eVariationOn · univ) ?_)
    exact hc.liftPath_lifts γ e h0
  · obtain ⟨γ, hγ, hγc⟩ := IsLengthSpace.exists_eVariationOn_lt hc'
    let Γ : Path (e : X) e' := ⟨⟨fun t => γ t,
      hγ.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩, hγ.source, hγ.target⟩
    have h1 : eVariationOn Γ univ ≤ eVariationOn γ (Icc 0 1) :=
      eVariationOn.comp_le_of_monotoneOn γ (Subtype.val : I → ℝ) (fun _ _ _ _ h => h) fun t _ => t.2
    let δ : Path y y := (Γ.map hc.continuous).cast e.2.symm e'.2.symm
    refine (iInf₂_le (FundamentalGroup.fromPath (.mk δ)) ?_).trans_lt
      ((loopLength_fromPath_le δ).trans_lt (((hlen Γ).trans_le h1).trans_lt hγc))
    exact hc.monodromy_eq_of_map_eq (γ := .mk δ) (.mk Γ) rfl

/-- **Remark 8.3.14** (p. 282): let `f : X → Y` be a regular covering of length spaces that
preserves the length of curves, and let `x` be a point of the connected space `X`. The group of deck
transformations acts by isometries, and it is a factor group of the fundamental group of `Y`: there
is a surjective homomorphism `φ` onto it, whose kernel is the image of the fundamental group of `X`.
The distance of the points `g x` and `h x` in the orbit metric is the infimum of the lengths of the
loops that represent elements of `φ⁻¹(g⁻¹ h)`. -/
theorem remark_8_3_14 [PathConnectedSpace X] (hc : IsCoveringMap f) (hf : IsArcwiseIsometry f)
    (hr : Deck.IsRegular f) (x : X) :
    (∀ g : deck f, Isometry (g • · : X → X)) ∧
    ∃ φ : FundamentalGroup Y (f x) →* deck f, Function.Surjective φ ∧
      φ.ker = (FundamentalGroup.map ⟨f, hc.continuous⟩ x).range ∧
      ∀ g h : deck f, edist (g • x) (h • x) =
        ⨅ (a : FundamentalGroup Y (f x)) (_ : φ a = g⁻¹ * h), loopLength a := by
  have hq := hr.isQuotientCoveringMap hc
  have hiso := isIsometricSMul_deck hf
  let e : f ⁻¹' {f x} := ⟨x, rfl⟩
  let φ : FundamentalGroup Y (f x) →* deck f :=
    (MulEquiv.inv' (deck f)).symm.toMonoidHom.comp (hq.fundamentalGroupToMulOpposite e)
  have hφ (a : FundamentalGroup Y (f x)) (k : deck f) :
      φ a = k ↔ hc.monodromy a.toPath e = (k⁻¹ • x : X) := by
    have h1 : φ a = k ↔ hq.fundamentalGroupToMulOpposite e a = .op k⁻¹ :=
      MulEquiv.symm_apply_eq (MulEquiv.inv' (deck f))
    rw [h1, hq.fundamentalGroupToMulOpposite_apply_eq_iff, eq_comm]
    rfl
  refine ⟨fun g ↦ isometry_smul X g, φ, (MulEquiv.inv' (deck f)).symm.surjective.comp
    (hq.fundamentalGroupToMulOpposite_surjective e), ?_, fun g h ↦ ?_⟩
  · ext a
    have h1 : (FundamentalGroup.map ⟨f, hc.continuous⟩ x).range =
        (FundamentalGroup.mapOfEq ⟨f, hc.continuous⟩ e.2).range :=
      congrArg MonoidHom.range (mapOfEq_rfl ⟨f, hc.continuous⟩ x).symm
    rw [h1, ← IsCoveringMap.monodromy_eq_self_iff_mem_range hc e a, MonoidHom.mem_ker, hφ,
      inv_one, one_smul]
    exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  · have hk : f ((g⁻¹ * h)⁻¹ • x) = f x := deck.proj_smul _ x
    calc edist (g • x) (h • x) = edist x ((g⁻¹ * h)⁻¹ • x) := by
          rw [← edist_smul_left (g⁻¹ * h) x, smul_inv_smul, edist_comm,
            ← edist_smul_left g⁻¹ (h • x), inv_smul_smul, mul_smul]
      _ = _ := by
          rw [edist_eq_iInf_loopLength hc hf e ⟨_, hk⟩]
          exact iInf_congr fun a ↦ iInf_congr_Prop ((Subtype.ext_iff).trans (hφ a _).symm)
            fun _ ↦ rfl

end Metric

end MetricGeometry
