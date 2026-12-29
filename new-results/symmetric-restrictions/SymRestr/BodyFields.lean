module

public import SymRestr.Fields
public import SymRestr.Lib.InvariantNorm

/-!
# Continuous fields of convex bodies over Grassmannians

A continuous field of convex bodies over the Grassmannian `G_k⁺(E)` of oriented `k`-dimensional
subspaces of a Euclidean space `E` assigns to every `V` a convex body `K(V) ⊆ V` with `0` in its
interior relative to `V`, continuously in the Hausdorff metric. As for fields of forms
(`SymRestr.FormField`), the Grassmannian is the quotient of the space of linear isometries
`X : ℝᵏ → E`, where `X` gives the subspace `X(ℝᵏ)` with the orientation induced by `X`. Continuity
means that the convex body `X⁻¹(K(X(ℝᵏ)))` in `ℝᵏ` depends continuously on `X` in the Hausdorff
metric; Mathlib's `ConvexBody` carries this metric.

* `SymRestr.BodyField E k`: the continuous fields of convex bodies over `G_k⁺(E)`;
* `SymRestr.UnorientedBodyField E k`: those over the Grassmannian `G_k(E)` of unoriented subspaces;
* `SymRestr.BodyField.ofBody`, `SymRestr.UnorientedBodyField.ofBody`: the sections `K ∩ V` of a
  convex body `K ⊆ E`;
* `SymRestr.FormField.ofEquivariant`, `SymRestr.UnorientedFormField.ofEquivariant`: a continuous map
  from the space of isometries to forms that commutes with isometries of `ℝᵏ` gives a field of
  forms;
* `SymRestr.BodyField.toFormField`, `SymRestr.UnorientedBodyField.toFormField`: the field of forms
  obtained from a field of convex bodies by a construction that commutes with isometries.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric

namespace SymRestr

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k d : ℕ}

/-! ### Fields of forms from equivariant maps -/

/-- A linear isometry as an isometric isomorphism onto its image. -/
def imageEquiv (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k)) (X : U →ₗᵢ[ℝ] E) :
    U ≃ₗᵢ[ℝ] (OrientedSubspace.image hU o X).space := X.equivRange

@[simp] theorem coe_imageEquiv (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k))
    (X : U →ₗᵢ[ℝ] E) (y : U) : (imageEquiv hU o X y : E) = X y := rfl

theorem orientation_map_trans {M N P : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [AddCommGroup P] [Module ℝ P] (e : M ≃ₗ[ℝ] N) (f : N ≃ₗ[ℝ] P)
    (o : Orientation ℝ M (Fin k)) :
    Orientation.map (Fin k) (e.trans f) o =
      Orientation.map (Fin k) f (Orientation.map (Fin k) e o) := by
  induction o using Module.Ray.ind with | _ v hv
  simp only [Orientation.map_apply]
  congr 1

theorem exists_stdIsometry (hk : 0 < k) (V : OrientedSubspace E k) :
    ∃ g : 𝔼 k ≃ₗᵢ[ℝ] V.space,
      Orientation.map (Fin k) g.toLinearEquiv (stdOrientation k) = V.orientation :=
  FormField.exists_orientedIsometry V.finrank_eq hk V.orientation

/-- An isometry `ℝᵏ → V` that carries the standard orientation to the orientation of `V`. -/
def stdIsometry (hk : 0 < k) (V : OrientedSubspace E k) : 𝔼 k ≃ₗᵢ[ℝ] V.space :=
  (exists_stdIsometry hk V).choose

theorem map_stdIsometry (hk : 0 < k) (V : OrientedSubspace E k) :
    Orientation.map (Fin k) (stdIsometry hk V).toLinearEquiv (stdOrientation k) = V.orientation :=
  (exists_stdIsometry hk V).choose_spec

/-- The change of coordinates between `X` and the chosen isometry of its image preserves the
orientation. -/
theorem map_stdIsometry_symm (hk : 0 < k) (X : 𝔼 k →ₗᵢ[ℝ] E) :
    Orientation.map (Fin k) ((imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X).trans
      (stdIsometry hk (.image finrank_euclideanSpace_fin (stdOrientation k) X)).symm).toLinearEquiv
        (stdOrientation k) = stdOrientation k := by
  set V := OrientedSubspace.image finrank_euclideanSpace_fin (stdOrientation k) X
  have h1 : Orientation.map (Fin k) (stdIsometry hk V).symm.toLinearEquiv V.orientation =
      stdOrientation k := by
    rw [← map_stdIsometry hk V]
    exact (Orientation.map (Fin k) (stdIsometry hk V).toLinearEquiv).symm_apply_apply _
  exact (orientation_map_trans (imageEquiv finrank_euclideanSpace_fin (stdOrientation k)
    X).toLinearEquiv (stdIsometry hk V).symm.toLinearEquiv (stdOrientation k)).trans h1

section OfEquivariant

variable (hk : 0 < k) (Φ : (𝔼 k →ₗᵢ[ℝ] E) → Form (𝔼 k) d) (hΦ : Continuous Φ)

theorem ofEquivariant_aux (h : ∀ (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
      Orientation.map (Fin k) g.toLinearEquiv (stdOrientation k) = stdOrientation k →
        ∀ X y, Φ (X.comp g.toLinearIsometry) y = Φ X (g y)) (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    let V := OrientedSubspace.image finrank_euclideanSpace_fin (stdOrientation k) X
    Φ (V.space.subtypeₗᵢ.comp (stdIsometry hk V).toLinearIsometry) ((stdIsometry hk V).symm
      (imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X y)) = Φ X y := by
  intro V
  let g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k :=
    (imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X).trans (stdIsometry hk V).symm
  have h1 : X = (V.space.subtypeₗᵢ.comp (stdIsometry hk V).toLinearIsometry).comp
      g.toLinearIsometry := LinearIsometry.ext fun z =>
    (congrArg Subtype.val ((stdIsometry hk V).apply_symm_apply
      (imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X z))).symm
  have h2 := h g (map_stdIsometry_symm hk X) (V.space.subtypeₗᵢ.comp
    (stdIsometry hk V).toLinearIsometry) y
  rw [← h1] at h2
  exact h2.symm

/-- **Fields of forms from equivariant maps.** A continuous map `Φ` from the space of linear
isometries `ℝᵏ → E` to the forms on `ℝᵏ` with `Φ(X ∘ g) = Φ(X) ∘ g`, for all isometries `g` of `ℝᵏ`
that preserve the orientation, gives a continuous field of forms over the oriented subspaces. -/
def FormField.ofEquivariant (h : ∀ (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
    Orientation.map (Fin k) g.toLinearEquiv (stdOrientation k) = stdOrientation k →
      ∀ X y, Φ (X.comp g.toLinearIsometry) y = Φ X (g y)) : FormField E k d where
  form V := (Φ (V.space.subtypeₗᵢ.comp (stdIsometry hk V).toLinearIsometry)).comp
    ((stdIsometry hk V).symm : V.space →L[ℝ] 𝔼 k)
  continuous_form := hΦ.congr fun X => Form.ext fun y => (ofEquivariant_aux hk Φ h X y).symm

theorem FormField.restrict_ofEquivariant (h : ∀ (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
      Orientation.map (Fin k) g.toLinearEquiv (stdOrientation k) = stdOrientation k →
        ∀ X y, Φ (X.comp g.toLinearIsometry) y = Φ X (g y)) (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (FormField.ofEquivariant hk Φ hΦ h).restrict finrank_euclideanSpace_fin (stdOrientation k) X y =
      Φ X y := ofEquivariant_aux hk Φ h X y

end OfEquivariant

section OfEquivariantUnoriented

/-- A linear isometry as an isometric isomorphism onto its image. -/
def imageSubspaceEquiv (hU : finrank ℝ U = k) (X : U →ₗᵢ[ℝ] E) :
    U ≃ₗᵢ[ℝ] (imageSubspace hU X).1 := X.equivRange

@[simp] theorem coe_imageSubspaceEquiv (hU : finrank ℝ U = k) (X : U →ₗᵢ[ℝ] E) (y : U) :
    (imageSubspaceEquiv hU X y : E) = X y := rfl

/-- An isometry `ℝᵏ → V`. -/
def subspaceFrame (hk : 0 < k) (V : {V : Submodule ℝ E // finrank ℝ V = k}) : 𝔼 k ≃ₗᵢ[ℝ] V.1 :=
  have : FiniteDimensional ℝ V.1 := .of_finrank_pos (V.2.symm ▸ hk)
  ((stdOrthonormalBasis ℝ V.1).reindex (finCongr V.2)).repr.symm

variable (hk : 0 < k) (Φ : (𝔼 k →ₗᵢ[ℝ] E) → Form (𝔼 k) d) (hΦ : Continuous Φ)
  (h : ∀ (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) X y, Φ (X.comp g.toLinearIsometry) y = Φ X (g y))

include h in
theorem ofEquivariantUnoriented_aux (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    let V := imageSubspace finrank_euclideanSpace_fin X
    Φ (V.1.subtypeₗᵢ.comp (subspaceFrame hk V).toLinearIsometry) ((subspaceFrame hk V).symm
      (imageSubspaceEquiv finrank_euclideanSpace_fin X y)) = Φ X y := by
  intro V
  let g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k :=
    (imageSubspaceEquiv finrank_euclideanSpace_fin X).trans (subspaceFrame hk V).symm
  have h1 : X = (V.1.subtypeₗᵢ.comp (subspaceFrame hk V).toLinearIsometry).comp
      g.toLinearIsometry := LinearIsometry.ext fun z =>
    (congrArg Subtype.val ((subspaceFrame hk V).apply_symm_apply
      (imageSubspaceEquiv finrank_euclideanSpace_fin X z))).symm
  have h2 := h g (V.1.subtypeₗᵢ.comp (subspaceFrame hk V).toLinearIsometry) y
  rw [← h1] at h2
  exact h2.symm

/-- A continuous map `Φ` from the space of linear isometries `ℝᵏ → E` to the forms on `ℝᵏ` with
`Φ(X ∘ g) = Φ(X) ∘ g`, for all isometries `g` of `ℝᵏ`, gives a continuous field of forms over the
unoriented subspaces. -/
def UnorientedFormField.ofEquivariant : UnorientedFormField E k d where
  form V := (Φ (V.1.subtypeₗᵢ.comp (subspaceFrame hk V).toLinearIsometry)).comp
    ((subspaceFrame hk V).symm : V.1 →L[ℝ] 𝔼 k)
  continuous_form :=
    hΦ.congr fun X => Form.ext fun y => (ofEquivariantUnoriented_aux hk Φ h X y).symm

theorem UnorientedFormField.restrict_ofEquivariant (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (UnorientedFormField.ofEquivariant hk Φ hΦ h).restrict finrank_euclideanSpace_fin X y =
      Φ X y := ofEquivariantUnoriented_aux hk Φ h X y

end OfEquivariantUnoriented

/-! ### Fields of convex bodies -/

/-- A **continuous field of convex bodies** over the Grassmannian `G_k⁺(E)` of oriented subspaces:
every oriented `k`-dimensional subspace `V` of `E` has a convex body `K(V) ⊆ V` with `0` in its
interior relative to `V`, and the convex body `X⁻¹(K(X(ℝᵏ)))` in `ℝᵏ` depends continuously on the
linear isometry `X : ℝᵏ → E`, in the Hausdorff metric. -/
structure BodyField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) where
  /-- The convex body in an oriented subspace. -/
  body : ∀ V : OrientedSubspace E k, ConvexBody V.space
  zero_mem_interior : ∀ V, 0 ∈ interior (body V : Set V.space)
  continuous_body : Continuous fun X : 𝔼 k →ₗᵢ[ℝ] E =>
    (body (.image finrank_euclideanSpace_fin (stdOrientation k) X)).map
      ((imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X).symm : _ →L[ℝ] 𝔼 k)

/-- A **continuous field of convex bodies** over the Grassmannian `G_k(E)` of unoriented subspaces:
every `k`-dimensional subspace `V` of `E` has a convex body `K(V) ⊆ V` with `0` in its interior
relative to `V`, and the convex body `X⁻¹(K(X(ℝᵏ)))` in `ℝᵏ` depends continuously on the linear
isometry `X : ℝᵏ → E`, in the Hausdorff metric. -/
structure UnorientedBodyField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) where
  /-- The convex body in a subspace. -/
  body : ∀ V : {V : Submodule ℝ E // finrank ℝ V = k}, ConvexBody V.1
  zero_mem_interior : ∀ V, 0 ∈ interior (body V : Set V.1)
  continuous_body : Continuous fun X : 𝔼 k →ₗᵢ[ℝ] E =>
    (body (imageSubspace finrank_euclideanSpace_fin X)).map
      ((imageSubspaceEquiv finrank_euclideanSpace_fin X).symm : _ →L[ℝ] 𝔼 k)

namespace BodyField

/-- The norm `‖y‖_{K(V)} = min {t ≥ 0 : y ∈ t K(V)}` (see `SymRestr.isLeast_gauge`). -/
def gauge (K : BodyField E k) (V : OrientedSubspace E k) (y : V.space) : ℝ :=
  _root_.gauge (K.body V : Set V.space) y

theorem gauge_congr (K : BodyField E k) {V V' : OrientedSubspace E k} (h : V = V')
    (y : V.space) (y' : V'.space) (hy : (y : E) = y') : K.gauge V y = K.gauge V' y' := by
  subst h
  rw [Subtype.ext hy]

/-- The convex body `X⁻¹(K(X(ℝᵏ)))` in `ℝᵏ`. -/
def pull (K : BodyField E k) (X : 𝔼 k →ₗᵢ[ℝ] E) : CenteredBody k :=
  ⟨_, zero_mem_interior_map (K.zero_mem_interior _)
    (imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X).symm⟩

theorem continuous_pull (K : BodyField E k) : Continuous K.pull :=
  K.continuous_body.subtype_mk _

theorem gauge_pull (K : BodyField E k) (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (K.pull X).gauge y = K.gauge (.image finrank_euclideanSpace_fin (stdOrientation k) X)
      (imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X y) :=
  gauge_map_isometry _ _ y

theorem gauge_pull_comp (K : BodyField E k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k)
    (hg : Orientation.map (Fin k) g.toLinearEquiv (stdOrientation k) = stdOrientation k)
    (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (K.pull (X.comp g.toLinearIsometry)).gauge y = (K.pull X).gauge (g y) := by
  rw [gauge_pull, gauge_pull]
  exact K.gauge_congr (FormField.image_comp _ _ _ _ g hg X) _ _ rfl

/-- The field of forms obtained from a field of convex bodies by a construction `Φ` that is
continuous in the Hausdorff metric and commutes with linear isometries. -/
def toFormField (K : BodyField E k) (hk : 0 < k) (Φ : CenteredBody k → Form (𝔼 k) d)
    (hΦ : Continuous Φ) (h : ∀ (K K' : CenteredBody k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
      (∀ y, K'.gauge y = K.gauge (g y)) → ∀ y, Φ K' y = Φ K (g y)) : FormField E k d :=
  .ofEquivariant hk (fun X => Φ (K.pull X)) (hΦ.comp K.continuous_pull)
    fun g hg X y => h _ _ g (K.gauge_pull_comp g hg X) y

theorem restrict_toFormField (K : BodyField E k) (hk : 0 < k) (Φ : CenteredBody k → Form (𝔼 k) d)
    (hΦ : Continuous Φ) (h : ∀ (K K' : CenteredBody k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
      (∀ y, K'.gauge y = K.gauge (g y)) → ∀ y, Φ K' y = Φ K (g y)) (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (K.toFormField hk Φ hΦ h).restrict finrank_euclideanSpace_fin (stdOrientation k) X y =
      Φ (K.pull X) y :=
  FormField.restrict_ofEquivariant hk (fun X => Φ (K.pull X)) _ _ X y

end BodyField

namespace UnorientedBodyField

/-- The norm `‖y‖_{K(V)} = min {t ≥ 0 : y ∈ t K(V)}` (see `SymRestr.isLeast_gauge`). -/
def gauge (K : UnorientedBodyField E k) (V : {V : Submodule ℝ E // finrank ℝ V = k}) (y : V.1) :
    ℝ := _root_.gauge (K.body V : Set V.1) y

theorem gauge_congr (K : UnorientedBodyField E k) {V V' : {V : Submodule ℝ E // finrank ℝ V = k}}
    (h : V = V') (y : V.1) (y' : V'.1) (hy : (y : E) = y') : K.gauge V y = K.gauge V' y' := by
  subst h
  rw [Subtype.ext hy]

/-- The convex body `X⁻¹(K(X(ℝᵏ)))` in `ℝᵏ`. -/
def pull (K : UnorientedBodyField E k) (X : 𝔼 k →ₗᵢ[ℝ] E) : CenteredBody k :=
  ⟨_, zero_mem_interior_map (K.zero_mem_interior _)
    (imageSubspaceEquiv finrank_euclideanSpace_fin X).symm⟩

theorem continuous_pull (K : UnorientedBodyField E k) : Continuous K.pull :=
  K.continuous_body.subtype_mk _

theorem gauge_pull (K : UnorientedBodyField E k) (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (K.pull X).gauge y = K.gauge (imageSubspace finrank_euclideanSpace_fin X)
      (imageSubspaceEquiv finrank_euclideanSpace_fin X y) :=
  gauge_map_isometry _ _ y

theorem gauge_pull_comp (K : UnorientedBodyField E k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k) (X : 𝔼 k →ₗᵢ[ℝ] E)
    (y : 𝔼 k) : (K.pull (X.comp g.toLinearIsometry)).gauge y = (K.pull X).gauge (g y) := by
  rw [gauge_pull, gauge_pull]
  refine K.gauge_congr (Subtype.ext (Submodule.ext fun z => ⟨?_, ?_⟩)) _ _ rfl
  · rintro ⟨y, rfl⟩
    exact ⟨g y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨g.symm y, congrArg X (g.apply_symm_apply y)⟩

/-- The field of forms obtained from a field of convex bodies by a construction `Φ` that is
continuous in the Hausdorff metric and commutes with linear isometries. -/
def toFormField (K : UnorientedBodyField E k) (hk : 0 < k) (Φ : CenteredBody k → Form (𝔼 k) d)
    (hΦ : Continuous Φ) (h : ∀ (K K' : CenteredBody k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
      (∀ y, K'.gauge y = K.gauge (g y)) → ∀ y, Φ K' y = Φ K (g y)) : UnorientedFormField E k d :=
  .ofEquivariant hk (fun X => Φ (K.pull X)) (hΦ.comp K.continuous_pull)
    fun g X y => h _ _ g (K.gauge_pull_comp g X) y

theorem restrict_toFormField (K : UnorientedBodyField E k) (hk : 0 < k)
    (Φ : CenteredBody k → Form (𝔼 k) d) (hΦ : Continuous Φ)
    (h : ∀ (K K' : CenteredBody k) (g : 𝔼 k ≃ₗᵢ[ℝ] 𝔼 k),
      (∀ y, K'.gauge y = K.gauge (g y)) → ∀ y, Φ K' y = Φ K (g y)) (X : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) :
    (K.toFormField hk Φ hΦ h).restrict finrank_euclideanSpace_fin X y = Φ (K.pull X) y :=
  UnorientedFormField.restrict_ofEquivariant hk (fun X => Φ (K.pull X)) _ _ X y

end UnorientedBodyField

/-! ### Sections of a convex body -/

section Sections

variable [FiniteDimensional ℝ E] (K : ConvexBody E) (h₀ : 0 ∈ interior (K : Set E))

/-- The convex body `A⁻¹(K)` for an isometric embedding `A`. For the inclusion of a subspace `V` it
is the section `K ∩ V`. -/
def sectionBody (A : U →ₗᵢ[ℝ] E) : ConvexBody U where
  carrier := A ⁻¹' (K : Set E)
  convex' := K.convex.linear_preimage A.toLinearMap
  isCompact' := by
    have : FiniteDimensional ℝ U := .of_injective A.toLinearMap A.injective
    exact (A.toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 A.injective)).isCompact_preimage K.isCompact
  nonempty' := ⟨0, by
    change A 0 ∈ K
    rw [map_zero]
    exact interior_subset h₀⟩

theorem coe_sectionBody (A : U →ₗᵢ[ℝ] E) : (sectionBody K h₀ A : Set U) = A ⁻¹' (K : Set E) := rfl

theorem zero_mem_interior_sectionBody (A : U →ₗᵢ[ℝ] E) :
    0 ∈ interior (sectionBody K h₀ A : Set U) := by
  rw [coe_sectionBody]
  refine preimage_interior_subset_interior_preimage A.continuous ?_
  rwa [mem_preimage, map_zero]

theorem gauge_sectionBody (A : U →ₗᵢ[ℝ] E) (y : U) :
    _root_.gauge (sectionBody K h₀ A : Set U) y = _root_.gauge (K : Set E) (A y) := by
  rw [gauge_def', gauge_def', coe_sectionBody]
  simp only [mem_preimage, map_smul]

/-- The sections depend continuously on the embedding, in the Hausdorff metric. -/
theorem continuous_sectionBody : Continuous fun X : 𝔼 k →ₗᵢ[ℝ] E => sectionBody K h₀ X := by
  obtain ⟨M', hM'⟩ := (isSublinear_gauge h₀).bound
  obtain ⟨ρ', hρ'⟩ := K.isBounded.exists_norm_le
  set M := max M' 0
  set ρ := max ρ' 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hM (y) : _root_.gauge (K : Set E) y ≤ M * ‖y‖ :=
    (hM' y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
  -- a point of one section is close to a point of the other
  have key (X Y : 𝔼 k →ₗᵢ[ℝ] E) (y : 𝔼 k) (hy : y ∈ sectionBody K h₀ X) :
      infDist y (sectionBody K h₀ Y : Set (𝔼 k)) ≤
        M * ρ ^ 2 * ‖X.toContinuousLinearMap - Y.toContinuousLinearMap‖ := by
    set δ := ‖X.toContinuousLinearMap - Y.toContinuousLinearMap‖
    have hyρ : ‖y‖ ≤ ρ := (X.norm_map y).symm.trans_le ((hρ' _ hy).trans (le_max_left _ _))
    have hdiff : ‖Y y - X y‖ ≤ δ * ρ := by
      rw [norm_sub_rev]
      exact ((X.toContinuousLinearMap - Y.toContinuousLinearMap).le_opNorm y).trans
        (mul_le_mul_of_nonneg_left hyρ (norm_nonneg _))
    set t := M * (δ * ρ)
    have ht : 0 ≤ t := by positivity
    have h1 : _root_.gauge (K : Set E) (Y y) ≤ 1 + t := by
      have h2 := (isSublinear_gauge h₀).map_add_le (X y) (Y y - X y)
      rw [add_sub_cancel] at h2
      exact h2.trans (add_le_add (gauge_le_one_of_mem hy)
        ((hM _).trans (mul_le_mul_of_nonneg_left hdiff hM0)))
    have h2 : (1 + t)⁻¹ • y ∈ sectionBody K h₀ Y := by
      change Y ((1 + t)⁻¹ • y) ∈ (K : Set E)
      rw [← K.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure K.convex
        (mem_interior_iff_mem_nhds.1 h₀), map_smul, gauge_smul_of_nonneg (by positivity),
        smul_eq_mul, inv_mul_le_iff₀ (by positivity), mul_one]
      exact h1
    refine (infDist_le_dist_of_mem h2).trans ?_
    have h3 : y - (1 + t)⁻¹ • y = (t * (1 + t)⁻¹) • y := by
      have h4 : t * (1 + t)⁻¹ = 1 - (1 + t)⁻¹ := by field_simp; ring
      rw [h4, sub_smul, one_smul]
    rw [dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc t * (1 + t)⁻¹ * ‖y‖ ≤ t * 1 * ρ := by
          gcongr
          exact inv_le_one_of_one_le₀ (by linarith)
      _ = _ := by ring
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Filter.Tendsto (fun X : 𝔼 k →ₗᵢ[ℝ] E => M * ρ ^ 2 *
      ‖X.toContinuousLinearMap - X₀.toContinuousLinearMap‖) (𝓝 X₀) (𝓝 0) := by
    have h2 : Continuous fun X : 𝔼 k →ₗᵢ[ℝ] E => M * ρ ^ 2 *
        ‖X.toContinuousLinearMap - X₀.toContinuousLinearMap‖ :=
      continuous_const.mul (continuous_toContinuousLinearMap.sub continuous_const).norm
    simpa using h2.tendsto X₀
  refine squeeze_zero (fun _ => dist_nonneg) (fun X => ?_) h1
  rw [← ConvexBody.hausdorffDist_coe]
  refine hausdorffDist_le_of_infDist (by positivity) (fun y hy => key X X₀ y hy) fun y hy => ?_
  rw [norm_sub_rev]
  exact key X₀ X y hy

/-- The field `V ↦ K ∩ V` of the sections of a convex body `K` with `0` in its interior, over the
oriented subspaces. -/
def BodyField.ofBody (k : ℕ) : BodyField E k where
  body V := sectionBody K h₀ V.space.subtypeₗᵢ
  zero_mem_interior V := zero_mem_interior_sectionBody K h₀ _
  continuous_body := (continuous_sectionBody K h₀).congr fun X => by
    refine SetLike.ext fun y => ?_
    rw [ConvexBody.mem_map]
    refine ⟨fun hy => ⟨imageEquiv finrank_euclideanSpace_fin (stdOrientation k) X y, hy,
      LinearIsometryEquiv.symm_apply_apply _ y⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have h1 := congrArg Subtype.val ((imageEquiv finrank_euclideanSpace_fin (stdOrientation k)
      X).apply_symm_apply z)
    change X _ ∈ (K : Set E)
    exact Set.mem_of_eq_of_mem h1 hz

theorem BodyField.gauge_ofBody (V : OrientedSubspace E k) (y : V.space) :
    (BodyField.ofBody K h₀ k).gauge V y = _root_.gauge (K : Set E) y :=
  gauge_sectionBody K h₀ _ y

/-- The field `V ↦ K ∩ V` of the sections of a convex body `K` with `0` in its interior, over the
unoriented subspaces. -/
def UnorientedBodyField.ofBody (k : ℕ) : UnorientedBodyField E k where
  body V := sectionBody K h₀ V.1.subtypeₗᵢ
  zero_mem_interior V := zero_mem_interior_sectionBody K h₀ _
  continuous_body := (continuous_sectionBody K h₀).congr fun X => by
    refine SetLike.ext fun y => ?_
    rw [ConvexBody.mem_map]
    refine ⟨fun hy => ⟨imageSubspaceEquiv finrank_euclideanSpace_fin X y, hy,
      LinearIsometryEquiv.symm_apply_apply _ y⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have h1 := congrArg Subtype.val
      ((imageSubspaceEquiv finrank_euclideanSpace_fin X).apply_symm_apply z)
    change X _ ∈ (K : Set E)
    exact Set.mem_of_eq_of_mem h1 hz

theorem UnorientedBodyField.gauge_ofBody (V : {V : Submodule ℝ E // finrank ℝ V = k}) (y : V.1) :
    (UnorientedBodyField.ofBody K h₀ k).gauge V y = _root_.gauge (K : Set E) y :=
  gauge_sectionBody K h₀ _ y

end Sections

end SymRestr
