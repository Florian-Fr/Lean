module

public import TopComb.KTheory.BundlePresentation

/-!
# The range bundle of a projection presentation

The ranges of the continuous operators defined by a projection family carry TauCeti's
subspace topology and vector-bundle structure. A projection presentation of a fixed-rank
complex bundle identifies its fibres with those ranges. The resulting range core is
isomorphic to the presented bundle (Atiyah, *K-Theory*, §1.4; Hatcher, *Vector Bundles and
K-Theory*, Chapter 1). This comparison relates vector bundles to the projection model of complex
K-theory.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Matrix TauCeti
open TauCeti.FiniteRankBundleCore

namespace TopComb.KTheory.BundleBridge

variable {X : Type} [TopologicalSpace X] {N : ℕ}

/-- The continuous linear operator of a matrix projection on the trivial fibre. -/
def projectionOperator (P : Proj X N) (x : X) :
    (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
  (Matrix.toLin' (P x)).toContinuousLinearMap

theorem continuous_projectionOperator (P : Proj X N) : Continuous (projectionOperator P) := by
  let e : Mat N ≃ₗ[ℂ] ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) :=
    Matrix.toLin'.trans LinearMap.toContinuousLinearMap
  exact e.toLinearMap.continuous_of_finiteDimensional.comp P.continuous

theorem isIdempotentElem_projectionOperator (P : Proj X N) (x : X) :
    IsIdempotentElem (projectionOperator P x) := by
  change projectionOperator P x * projectionOperator P x = projectionOperator P x
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.toLin' (P x) (Matrix.toLin' (P x) v) = Matrix.toLin' (P x) v
  have h := congrArg (fun M : Mat N => Matrix.toLin' M v) (P.mul_self x)
  simpa only [Matrix.toLin'_mul, LinearMap.comp_apply] using h

namespace ProjectionPresentation

variable {A : FiniteRankBundleCore ℂ X} {P : Proj X N}

theorem retraction_inclusion_apply (s : ProjectionPresentation A P) (x : X)
    (v : Fin A.rank → ℂ) :
    s.retraction.fiberMap x (s.inclusion.fiberMap x v) = v := by
  have h := congrArg (fun f : A ⟶ A => f.fiberMap x v) s.inclusion_retraction
  simpa only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using h

theorem inclusion_retraction_apply (s : ProjectionPresentation A P) (x : X)
    (v : Fin N → ℂ) :
    s.inclusion.fiberMap x (s.retraction.fiberMap x v) = projectionOperator P x v := by
  have h := congrArg (fun f : trivial ℂ X N ⟶ trivial ℂ X N => f.fiberMap x v)
    s.retraction_inclusion
  simp only [fiberMap_comp, fiberMap_matrixHom] at h
  exact h

theorem inclusion_mem_range (s : ProjectionPresentation A P) (x : X)
    (v : Fin A.rank → ℂ) : s.inclusion.fiberMap x v ∈ (projectionOperator P x).range := by
  refine ⟨s.inclusion.fiberMap x v, ?_⟩
  exact (s.inclusion_retraction_apply x (s.inclusion.fiberMap x v)).symm.trans
    (congrArg (s.inclusion.fiberMap x) (s.retraction_inclusion_apply x v))

/-- The fibre of a projection presentation is continuously and linearly isomorphic to the
range of its projection (Atiyah, *K-Theory*, §1.4). -/
def rangeFiberEquiv (s : ProjectionPresentation A P) (x : X) :
    (Fin A.rank → ℂ) ≃L[ℂ] (projectionOperator P x).range :=
  ContinuousLinearEquiv.equivOfInverse
    ((s.inclusion.fiberMap x).codRestrict _ (s.inclusion_mem_range x))
    ((s.retraction.fiberMap x).comp (projectionOperator P x).range.subtypeL)
    (fun v => s.retraction_inclusion_apply x v)
    (fun v => Subtype.ext ((s.inclusion_retraction_apply x v).trans
      (ContinuousLinearMap.IsIdempotentElem.apply_coe_range
        (isIdempotentElem_projectionOperator P x) v)))

@[simp]
theorem rangeFiberEquiv_apply (s : ProjectionPresentation A P) (x : X)
    (v : Fin A.rank → ℂ) :
    (s.rangeFiberEquiv x v : Fin N → ℂ) = s.inclusion.fiberMap x v := rfl

@[simp]
theorem rangeFiberEquiv_symm_apply (s : ProjectionPresentation A P) (x : X)
    (v : (projectionOperator P x).range) :
    (s.rangeFiberEquiv x).symm v = s.retraction.fiberMap x (v : Fin N → ℂ) := rfl

/-- The point-indexed core of TauCeti's vector bundle of projection ranges, with the rank
of the presented bundle. -/
def rangeCore (s : ProjectionPresentation A P) : FiniteRankBundleCore ℂ X :=
  letI := rangeFiberBundle (continuous_projectionOperator P)
    (isIdempotentElem_projectionOperator P) (fun x => ⟨s.rangeFiberEquiv x⟩)
  haveI := rangeVectorBundle (continuous_projectionOperator P)
    (isIdempotentElem_projectionOperator P) (fun x => ⟨s.rangeFiberEquiv x⟩)
  ofBundle ℂ A.rank (fun x => (projectionOperator P x).range)

@[simp]
theorem rank_rangeCore (s : ProjectionPresentation A P) : s.rangeCore.rank = A.rank := rfl

/-- The coordinate fibre of the range core identifies with the corresponding operator range. -/
def rangeCoreFiberEquiv (s : ProjectionPresentation A P) (x : X) :
    (Fin s.rangeCore.rank → ℂ) ≃L[ℂ] (projectionOperator P x).range :=
  letI := rangeFiberBundle (continuous_projectionOperator P)
    (isIdempotentElem_projectionOperator P) (fun x => ⟨s.rangeFiberEquiv x⟩)
  haveI := rangeVectorBundle (continuous_projectionOperator P)
    (isIdempotentElem_projectionOperator P) (fun x => ⟨s.rangeFiberEquiv x⟩)
  pointIndexedCoreFiberEquiv ℂ (Fin A.rank → ℂ)
    (fun x => (projectionOperator P x).range) x

theorem continuous_rangeCoreFiberEquiv (s : ProjectionPresentation A P) :
    Continuous fun p : s.rangeCore.core.TotalSpace =>
      (s.rangeCoreFiberEquiv p.proj p.2 : Fin N → ℂ) :=
  letI := rangeFiberBundle (continuous_projectionOperator P)
    (isIdempotentElem_projectionOperator P) (fun x => ⟨s.rangeFiberEquiv x⟩)
  haveI := rangeVectorBundle (continuous_projectionOperator P)
    (isIdempotentElem_projectionOperator P) (fun x => ⟨s.rangeFiberEquiv x⟩)
  (continuous_snd.comp ((isEmbedding_totalSpace_range _ _).continuous.comp
    (pointIndexedCoreHomeomorph ℂ (Fin A.rank → ℂ)
      (fun x => (projectionOperator P x).range)).continuous)).congr fun p =>
    congrArg (fun q : TotalSpace (Fin A.rank → ℂ)
      (fun x => (projectionOperator P x).range) => (q.2 : Fin N → ℂ))
      (pointIndexedCoreHomeomorph_apply ℂ _ _ p)

/-- The inclusion of the range bundle into its finite trivial ambient bundle. -/
def rangeInclusion (s : ProjectionPresentation A P) : s.rangeCore ⟶ trivial ℂ X N :=
  toTrivial (fun x => (projectionOperator P x).range.subtypeL.comp
    (s.rangeCoreFiberEquiv x : _ →L[ℂ] (projectionOperator P x).range))
    ((continuous_rangeCoreFiberEquiv s).congr fun _ => rfl)

theorem fiberMap_rangeInclusion (s : ProjectionPresentation A P) (x : X)
    (v : Fin s.rangeCore.rank → ℂ) :
    s.rangeInclusion.fiberMap x v = (s.rangeCoreFiberEquiv x v : Fin N → ℂ) := by
  rw [rangeInclusion, fiberMap_toTrivial]
  rfl

/-- Retraction from the range core to the presented bundle. -/
def rangeToBundle (s : ProjectionPresentation A P) : s.rangeCore ⟶ A :=
  s.rangeInclusion ≫ s.retraction

theorem isIso_rangeToBundle (s : ProjectionPresentation A P) : IsIso s.rangeToBundle := by
  rw [TauCeti.FiniteRankBundleCore.isIso_iff_bijective]
  intro x
  let e := (s.rangeCoreFiberEquiv x).trans (s.rangeFiberEquiv x).symm
  have h : s.rangeToBundle.fiberMap x = e.toContinuousLinearMap := by
    rw [rangeToBundle, fiberMap_comp]
    apply ContinuousLinearMap.ext
    intro v
    change s.retraction.fiberMap x (s.rangeInclusion.fiberMap x v) = e v
    exact congrArg (s.retraction.fiberMap x) (s.fiberMap_rangeInclusion x v)
  rw [h]
  exact e.bijective

/-- A projection presentation is an isomorphism with TauCeti's vector bundle of projection
ranges (Atiyah, *K-Theory*, §1.4; Hatcher, *Vector Bundles and K-Theory*, Chapter 1). -/
def rangeIso (s : ProjectionPresentation A P) : A ≅ s.rangeCore :=
  letI := s.isIso_rangeToBundle
  (asIso s.rangeToBundle).symm

@[simp]
theorem rangeIso_inv (s : ProjectionPresentation A P) : s.rangeIso.inv = s.rangeToBundle := rfl

theorem rangeInclusion_projection (s : ProjectionPresentation A P) :
    s.rangeInclusion ≫ matrixHom P.toFun = s.rangeInclusion := by
  apply hom_ext
  intro x
  rw [fiberMap_comp, fiberMap_matrixHom]
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (projectionOperator P x) (s.fiberMap_rangeInclusion x v)).trans
    ((ContinuousLinearMap.IsIdempotentElem.apply_coe_range
      (isIdempotentElem_projectionOperator P x) (s.rangeCoreFiberEquiv x v)).trans
      (s.fiberMap_rangeInclusion x v).symm)

/-- The range-bundle isomorphism realizes the given inclusion into the trivial bundle. -/
theorem rangeIso_hom_comp_rangeInclusion (s : ProjectionPresentation A P) :
    s.rangeIso.hom ≫ s.rangeInclusion = s.inclusion := by
  have h : s.rangeToBundle ≫ s.inclusion = s.rangeInclusion := by
    rw [rangeToBundle, Category.assoc, s.retraction_inclusion, s.rangeInclusion_projection]
  calc
    s.rangeIso.hom ≫ s.rangeInclusion =
        s.rangeIso.hom ≫ (s.rangeToBundle ≫ s.inclusion) := congrArg _ h.symm
    _ = s.inclusion := by
      rw [← s.rangeIso_inv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end ProjectionPresentation

/-- Every fixed-rank complex bundle core over a compact Hausdorff space is isomorphic to the
range bundle of a finite continuous projection family (Atiyah, *K-Theory*, §1.4; Hatcher,
*Vector Bundles and K-Theory*, Chapter 1). -/
theorem exists_iso_rangeCore [CompactSpace X] [T2Space X] (A : FiniteRankBundleCore ℂ X) :
    ∃ (N : ℕ) (P : Proj X N) (s : ProjectionPresentation A P), Nonempty (A ≅ s.rangeCore) := by
  obtain ⟨N, P, ⟨s⟩⟩ := exists_projectionPresentation A
  exact ⟨N, P, s, ⟨s.rangeIso⟩⟩

end TopComb.KTheory.BundleBridge
