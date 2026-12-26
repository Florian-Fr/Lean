module

public import TauCeti.Topology.VectorBundle.IdempotentRange
public import TauCeti.Topology.VectorBundle.Orientation.Proper
public import TopComb.InvolutionSignature.IdempotentThom
public import TopComb.OrientationCovers.OddFunctions
public import TopComb.OrientationCovers.TautologicalClass

@[expose] public section

/-!
# The orientation cover of a family of projections

Let `Q : Y → End(V)` be a continuous family of idempotents of constant rank `r = dim F` over a
compact Hausdorff space `Y`, and `ν_y = Q_y(V)`. There are a compact double cover `p : Y' → Y` with
a free involution `τ` and a class `Θ ∈ Hʳ(p^*ν, p^*ν ∖ 0; ℝ)` that is nonzero on each fibre and is
carried to `-Θ` by `(b, v) ↦ (τ b, v)`
(`TopComb.OrientationCovers.exists_orientationCover`). The points of `Y'` are the orientations of
the spaces `ν_y`. Nothing is assumed about the orientability of `ν`: the cover is trivial over a
component of `Y` where `ν` is orientable.
-/

noncomputable section

open Set Topology TauCeti Module Bundle CategoryTheory
open TauCeti.VectorBundleOrientationCover
open TopComb.FramedManifolds TopComb.InvolutionSignature

namespace TopComb.OrientationCovers

/-- The total space of a covering of a Hausdorff space is Hausdorff. -/
theorem t2Space_of_isCoveringMap {Y' Y : Type*} [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space Y] {p : Y' → Y} (hp : IsCoveringMap p) : T2Space Y' where
  t2 x y hxy := by
    by_cases h : p x = p y
    · exact hp.isSeparatedMap x y h hxy
    · obtain ⟨A, B, hA, hB, hx, hy, hAB⟩ := t2_separation h
      exact ⟨p ⁻¹' A, p ⁻¹' B, hA.preimage hp.continuous, hB.preimage hp.continuous, hx, hy,
        hAB.preimage p⟩

section Deck

variable {Y' Y V F : Type} [TopologicalSpace Y'] [TopologicalSpace Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : C(Y, V →L[ℝ] V)} {p : C(Y', Y)} {τ : C(Y', Y')}

variable (Q) in
/-- **The involution of a pulled-back bundle**: `(b, v) ↦ (τ b, v)`, if `p ∘ τ = p`. -/
def bundleDeck (h : ∀ x, p (τ x) = p x) :
    C(imageBundle (Q.comp p), imageBundle (Q.comp p)) :=
  ⟨fun z => ⟨(τ z.1.1, z.1.2), (congrArg (fun y => Q y z.1.2) (h z.1.1)).trans z.2⟩, by fun_prop⟩

theorem mapsTo_bundleDeck (h : ∀ x, p (τ x) = p x) :
    MapsTo (bundleDeck Q h) (imageBundleCompl (Q.comp p)) (imageBundleCompl (Q.comp p)) :=
  fun _ hz => hz

end Deck

section Class

variable {Y V F : Type} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The orientation cover of a family of projections** over a compact Hausdorff space, with a
class that is nonzero on the fibres of the pulled-back bundle and is reversed by the involution. -/
theorem exists_orientationCover [CompactSpace Y] [T2Space Y] (Q : C(Y, V →L[ℝ] V))
    (hQ : ∀ y, IsIdempotentElem (Q y))
    (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : CompactSpace Y') (_ : T2Space Y') (p : C(Y', Y))
      (τ : C(Y', Y')) (h : IsFreeDoubleCover p τ)
      (Θ : PairH ℝ (imageBundle (Q.comp p)) (imageBundleCompl (Q.comp p)) (finrank ℝ F)),
      IsNonzeroOnFibres F Θ ∧
        pairPull (bundleDeck Q h.proj_invol) (mapsTo_bundleDeck _) (finrank ℝ F) Θ = -Θ := by
  have hF (y) : Nonempty (F ≃L[ℝ] (Q y).range) := ⟨ContinuousLinearEquiv.ofFinrankEq (hr y).symm⟩
  let _ : FiberBundle F fun y => (Q y).range := rangeFiberBundle Q.continuous hQ hF
  have : VectorBundle ℝ F fun y => (Q y).range := rangeVectorBundle Q.continuous hQ hF
  let E : Y → Type := fun y => (Q y).range
  let ι := Fin (finrank ℝ F)
  have hι : Fintype.card ι = finrank ℝ F := Fintype.card_fin _
  let Y' := VectorBundleOrientationCover F E ι
  let p : C(Y', Y) := projection
  let τ : C(Y', Y') := orientationReversal F E ι
  have hc : IsCoveringMap p := isCoveringMap_proj hι
  have h : IsFreeDoubleCover p τ :=
    { isCoveringMap := hc
      surjective := surjective_proj hι
      invol := fun x => ((congrArg _ (deck_apply x).symm).trans (deck_apply _).symm).trans
        (deck_deck x)
      proj_invol := fun x => rfl
      eq_or_eq := fun x y hxy => (eq_or_eq_deck hι hxy.symm).imp_right fun h =>
        h.trans (deck_apply x)
      ne_self := fun x h => deck_ne_self x ((deck_apply x).trans h) }
  have h₁ : CompactSpace Y' := VectorBundleOrientationCover.compactSpace hι
  have h₂ : T2Space Y' := t2Space_of_isCoveringMap hc
  -- the Thom class of the tautological orientation
  obtain ⟨g, hg⟩ := exists_span_singularCohomology_complSingleton_eq_top (k := ℝ)
    (OpenPartialHomeomorph.refl F) (mem_univ 0)
  let ω : Orientation ℝ F ι := (Module.finBasisOfFinrankEq ℝ F rfl).orientation
  let u := (tautologicalOrientation (F := F) (E := E) (ι := ι)).thomClassOfModel hι ω g
  have hu : IsThomClass F (CoverBundle F E ι) u :=
    VectorBundleOrientation.isThomClass_thomClassOfModel _ hι ω hg
  have hτu : pairPull (deckTotal F E ι) mapsTo_deckTotal (finrank ℝ F) u = -u :=
    singularCohomologyMap_deckPair hι ω g
  let m₀ : C(imageBundle (Q.comp p), TotalSpace F E) :=
    ⟨fun z => ⟨p z.1.1, ⟨z.1.2, z.1.2, z.2⟩⟩, (isEmbedding_totalSpace_range F Q).continuous_iff.2
      ((p.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))⟩
  let m : C(imageBundle (Q.comp p), TotalSpace F (CoverBundle F E ι)) :=
    ⟨fun z => ⟨z.1.1, ⟨z.1.2, z.1.2, z.2⟩⟩, (inducing_pullbackTotalSpaceEmbedding F E
      p).continuous_iff.2 ((continuous_fst.comp continuous_subtype_val).prodMk m₀.continuous)⟩
  have hm : MapsTo m (imageBundleCompl (Q.comp p)) (zeroSectionCompl F (CoverBundle F E ι)) :=
    fun z hz => (mem_zeroSectionCompl (v := m z)).2 fun h₀ => hz (congrArg Subtype.val h₀)
  refine ⟨Y', inferInstance, h₁, h₂, p, τ, h, pairPull m hm _ u, fun y κ hκ hi => ?_, ?_⟩
  · let φ : F ≃L[ℝ] (Q (p y)).range := (LinearEquiv.ofInjectiveOfFinrankEq
      ((κ : F →ₗ[ℝ] V).codRestrict (Q (p y)).range fun v => ⟨κ v, hκ v⟩)
        (fun v w hvw => hi (congrArg Subtype.val hvw)) (hr (p y)).symm).toContinuousLinearEquiv
    rw [pairPull_pairPull]
    exact InvolutionInfiniteOrder.pairPull_ne_zero_of_isThomClass hu (x := y) φ
      (m.comp (imageBundleFrame y κ hκ)) (fun v => rfl) _
  · rw [pairPull_pairPull, ← map_neg, ← hτu, pairPull_pairPull]
    rfl

end Class

end TopComb.OrientationCovers
