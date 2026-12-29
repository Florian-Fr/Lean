module

public import SymRestr.Forms
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Continuous fields of forms over Grassmannians

The Grassmannian `G_k⁺(E)` of oriented `k`-dimensional subspaces of a Euclidean space `E` is the
quotient of the space of linear isometries `X : ℝᵏ → E`, where `X` gives the subspace `X(ℝᵏ)` with
the orientation induced by `X`. A field of forms `V ↦ P_V ∈ 𝒫_d(V)` over `G_k⁺(E)` is therefore
continuous if and only if the form `P_{X(ℝᵏ)} ∘ X` on `ℝᵏ` depends continuously on `X`.

* `SymRestr.OrientedSubspace E k`: the oriented `k`-dimensional subspaces of `E`;
* `SymRestr.FormField E k d`: the continuous fields of forms of degree `d` over `G_k⁺(E)`;
* `SymRestr.FormField.restrict`: the form `P_{X(U)} ∘ X` on an oriented Euclidean space `U` of
  dimension `k`, with `SymRestr.FormField.restrict_comp` for isometries of `U` that preserve the
  orientation and `SymRestr.FormField.continuous_restrict`;
* `SymRestr.FormField.ofForm`: the field of the restrictions of a form on `E`;
* `SymRestr.FormField.pullback`: the restriction of a field to the subspaces of a subspace;
* `SymRestr.UnorientedFormField E k d`: the continuous fields over the Grassmannian `G_k(E)` of
  unoriented subspaces.
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace SymRestr

variable {U W E F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {k d : ℕ}

/-- An oriented `k`-dimensional subspace of `E`, a point of `G_k⁺(E)`. -/
structure OrientedSubspace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) where
  /-- The subspace. -/
  space : Submodule ℝ E
  finrank_eq : finrank ℝ space = k
  /-- The orientation of the subspace. -/
  orientation : Orientation ℝ space (Fin k)

/-- The image `X(U)` of an oriented Euclidean space of dimension `k`, with the orientation induced
by the linear isometry `X`. -/
def OrientedSubspace.image (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k))
    (X : U →ₗᵢ[ℝ] E) : OrientedSubspace E k where
  space := LinearMap.range X.toLinearMap
  finrank_eq := (LinearMap.finrank_range_of_inj X.injective).trans hU
  orientation := Orientation.map (Fin k) X.equivRange.toLinearEquiv o

/-- A linear isometry as an isometry onto its image. -/
def ontoImage (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k)) (X : U →ₗᵢ[ℝ] E) :
    U →L[ℝ] (OrientedSubspace.image hU o X).space :=
  X.equivRange.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem coe_ontoImage (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k))
    (X : U →ₗᵢ[ℝ] E) (y : U) : (ontoImage hU o X y : E) = X y := rfl

/-- The standard orientation of `ℝᵏ`. -/
def stdOrientation (k : ℕ) : Orientation ℝ (EuclideanSpace ℝ (Fin k)) (Fin k) :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation

/-- A **continuous field of forms** of degree `d` over the Grassmannian `G_k⁺(E)` of oriented
subspaces: every oriented `k`-dimensional subspace `V` of `E` has a form `P_V ∈ 𝒫_d(V)`, and the
form `P_{X(ℝᵏ)} ∘ X` on `ℝᵏ` depends continuously on the linear isometry `X : ℝᵏ → E`. -/
structure FormField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k d : ℕ) where
  /-- The form on an oriented subspace. -/
  form : ∀ V : OrientedSubspace E k, Form V.space d
  continuous_form : Continuous fun X : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E =>
    (form (.image finrank_euclideanSpace_fin (stdOrientation k) X)).comp
      (ontoImage finrank_euclideanSpace_fin (stdOrientation k) X)

namespace FormField

/-- The form `P_{X(U)} ∘ X` on an oriented Euclidean space `U` of dimension `k`. -/
def restrict (P : FormField E k d) (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k))
    (X : U →ₗᵢ[ℝ] E) : Form U d :=
  (P.form (.image hU o X)).comp (ontoImage hU o X)

theorem form_congr (P : FormField E k d) {V V' : OrientedSubspace E k} (h : V = V')
    (y : V.space) (y' : V'.space) (hy : (y : E) = y') : P.form V y = P.form V' y' := by
  subst h
  rw [Subtype.ext hy]

/-- Images under `X ∘ g` and `X` agree if `g` carries the orientation of `W` to that of `U`. -/
theorem image_comp (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k)) (hW : finrank ℝ W = k)
    (o' : Orientation ℝ W (Fin k)) (g : W ≃ₗᵢ[ℝ] U)
    (hg : Orientation.map (Fin k) g.toLinearEquiv o' = o) (X : U →ₗᵢ[ℝ] E) :
    OrientedSubspace.image hW o' (X.comp g.toLinearIsometry) = .image hU o X := by
  have hr : LinearMap.range (X.comp g.toLinearIsometry).toLinearMap =
      LinearMap.range X.toLinearMap := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨g y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨g.symm y, congrArg X (g.apply_symm_apply y)⟩
  subst hg
  have key : ∀ (S : Submodule ℝ E) (e : W ≃ₗ[ℝ] S) (h : finrank ℝ S = k)
      (T : Submodule ℝ E) (e' : W ≃ₗ[ℝ] T) (h' : finrank ℝ T = k), S = T →
      (∀ y, (e y : E) = e' y) →
      (⟨S, h, Orientation.map (Fin k) e o'⟩ : OrientedSubspace E k) =
        ⟨T, h', Orientation.map (Fin k) e' o'⟩ := by
    rintro S e h T e' h' rfl hee
    obtain rfl : e = e' := LinearEquiv.ext fun y => Subtype.ext (hee y)
    rfl
  have hmap : Orientation.map (Fin k) X.equivRange.toLinearEquiv
      (Orientation.map (Fin k) g.toLinearEquiv o') =
      Orientation.map (Fin k) (g.toLinearEquiv.trans X.equivRange.toLinearEquiv) o' := by
    induction o' using Module.Ray.ind with | _ v hv
    simp only [Orientation.map_apply]
    congr 1
  unfold OrientedSubspace.image
  rw! [hmap]
  exact key _ _ _ _ _ _ hr fun y => rfl

/-- **Equivariance of the restriction.** If the isometry `g : W → U` carries the orientation of `W`
to that of `U`, then `P_{X(U)} ∘ X ∘ g` is the restriction of the field along `X ∘ g`. -/
theorem restrict_comp (P : FormField E k d) (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k))
    (hW : finrank ℝ W = k) (o' : Orientation ℝ W (Fin k)) (g : W ≃ₗᵢ[ℝ] U)
    (hg : Orientation.map (Fin k) g.toLinearEquiv o' = o) (X : U →ₗᵢ[ℝ] E) (y : W) :
    P.restrict hW o' (X.comp g.toLinearIsometry) y = P.restrict hU o X (g y) :=
  P.form_congr (image_comp hU o hW o' g hg X) _ _ rfl

/-- There is a linear isometry `ℝᵏ → U` that carries the standard orientation to `o`, if `k > 0`. -/
theorem exists_orientedIsometry (hU : finrank ℝ U = k) (hk : 0 < k)
    (o : Orientation ℝ U (Fin k)) : ∃ g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] U,
      Orientation.map (Fin k) g.toLinearEquiv (stdOrientation k) = o := by
  let b := o.finOrthonormalBasis hk hU
  refine ⟨b.equiv (EuclideanSpace.basisFun (Fin k) ℝ) (.refl _) |>.symm, ?_⟩
  rw [stdOrientation, ← Basis.orientation_map]
  refine Eq.trans ?_ (o.finOrthonormalBasis_orientation hk hU)
  congr 1

/-- The form `P_{X(U)} ∘ X` depends continuously on `X`, for every oriented model space `U`. -/
theorem continuous_restrict [FiniteDimensional ℝ U] (P : FormField E k d) (hU : finrank ℝ U = k)
    (o : Orientation ℝ U (Fin k)) : Continuous fun X : U →ₗᵢ[ℝ] E => P.restrict hU o X := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton U := finrank_zero_iff.1 hU
    have : Subsingleton (U →ₗᵢ[ℝ] E) := ⟨fun X Y => LinearIsometry.ext fun y => by
      rw [Subsingleton.elim y 0, map_zero, map_zero]⟩
    exact continuous_of_const fun X Y => congrArg _ (Subsingleton.elim X Y)
  obtain ⟨g, hg⟩ := exists_orientedIsometry hU hk o
  refine Form.continuous_of_apply fun y => ?_
  have h (X : U →ₗᵢ[ℝ] E) : P.restrict hU o X y =
      P.restrict finrank_euclideanSpace_fin (stdOrientation k) (X.comp g.toLinearIsometry)
        (g.symm y) := by
    rw [P.restrict_comp hU o _ _ g hg, g.apply_symm_apply]
  simp only [h]
  exact ((Form.continuous_apply_right _).comp P.continuous_form).comp
    (continuous_comp_isometry g.toLinearIsometry)

/-- The field of the restrictions `P|_V` of a form `P` on `E`. -/
def ofForm (P : Form E d) (k : ℕ) : FormField E k d where
  form V := P.comp V.space.subtypeL
  continuous_form := Form.continuous_of_apply fun y =>
    P.continuous_coe.comp (continuous_isometry_apply_const y)

@[simp] theorem restrict_ofForm (P : Form E d) (hU : finrank ℝ U = k)
    (o : Orientation ℝ U (Fin k)) (X : U →ₗᵢ[ℝ] E) :
    (ofForm P k).restrict hU o X = P.comp X.toContinuousLinearMap := rfl

theorem restrict_pullback_aux (P : FormField E k d) (A : F →ₗᵢ[ℝ] E) (hU : finrank ℝ U = k)
    (o : Orientation ℝ U (Fin k)) (X : U →ₗᵢ[ℝ] F) (y : U) :
    P.restrict hU o (A.comp X) y =
      P.restrict (OrientedSubspace.image hU o X).finrank_eq
        (OrientedSubspace.image hU o X).orientation
        (A.comp (OrientedSubspace.image hU o X).space.subtypeₗᵢ) (ontoImage hU o X y) :=
  P.restrict_comp (OrientedSubspace.image hU o X).finrank_eq
    (OrientedSubspace.image hU o X).orientation hU o X.equivRange rfl
    (A.comp (OrientedSubspace.image hU o X).space.subtypeₗᵢ) y

/-- The field `V ↦ P_{A(V)} ∘ A` over the oriented subspaces of `F`, for a linear isometry
`A : F → E`. For the inclusion `ℝⁿ ⊆ ℝⁿ⁺¹` this is the restriction of a field to the subspaces of
`ℝⁿ`. -/
def pullback [FiniteDimensional ℝ F] (P : FormField E k d) (A : F →ₗᵢ[ℝ] E) : FormField F k d where
  form V := P.restrict V.finrank_eq V.orientation (A.comp V.space.subtypeₗᵢ)
  continuous_form := by
    refine Form.continuous_of_apply fun y => ?_
    have h : Continuous fun X : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] F => A.comp X :=
      continuous_isometry_of_apply fun y =>
        A.continuous.comp (continuous_isometry_apply_const y)
    refine (((Form.continuous_apply_right y).comp P.continuous_form).comp h).congr fun X => ?_
    exact restrict_pullback_aux P A finrank_euclideanSpace_fin (stdOrientation k) X y

/-- The restriction of `A^*P` along `X` is the restriction of `P` along `A ∘ X`. -/
theorem restrict_pullback [FiniteDimensional ℝ F] (P : FormField E k d) (A : F →ₗᵢ[ℝ] E)
    (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k)) (X : U →ₗᵢ[ℝ] F) :
    (P.pullback A).restrict hU o X = P.restrict hU o (A.comp X) :=
  Form.ext fun y => (restrict_pullback_aux P A hU o X y).symm

/-- The fields `P₁, …, Pₘ` over `G_k⁺(E)` have a common `G`-symmetric restriction, for a group `G`
of linear isometries of the oriented space `U` of dimension `k`. -/
def HasCommonRestriction {m : ℕ} {d : Fin m → ℕ} (G : Subgroup (U ≃ₗᵢ[ℝ] U))
    (hU : finrank ℝ U = k) (o : Orientation ℝ U (Fin k)) (P : ∀ i, FormField E k (d i)) : Prop :=
  ∃ X : U →ₗᵢ[ℝ] E, ∀ i, IsInvariant G ((P i).restrict hU o X)

/-- If all tuples of fields over `G_k⁺(F)` have a common `G`-symmetric restriction and `F` embeds
isometrically into `E`, then so do all tuples of fields over `G_k⁺(E)`. -/
theorem HasCommonRestriction.of_isometry [FiniteDimensional ℝ F] {m : ℕ} {d : Fin m → ℕ}
    {G : Subgroup (U ≃ₗᵢ[ℝ] U)} {hU : finrank ℝ U = k} {o : Orientation ℝ U (Fin k)}
    (h : ∀ P : ∀ i, FormField F k (d i), HasCommonRestriction G hU o P) (A : F →ₗᵢ[ℝ] E)
    (P : ∀ i, FormField E k (d i)) : HasCommonRestriction G hU o P := by
  obtain ⟨X, hX⟩ := h fun i => (P i).pullback A
  exact ⟨A.comp X, fun i => restrict_pullback (P i) A hU o X ▸ hX i⟩

end FormField

/-! ### Fields over the Grassmannian of unoriented subspaces -/

/-- The image `X(U)` as an unoriented subspace. -/
def imageSubspace (hU : finrank ℝ U = k) (X : U →ₗᵢ[ℝ] E) :
    {V : Submodule ℝ E // finrank ℝ V = k} :=
  ⟨LinearMap.range X.toLinearMap, (LinearMap.finrank_range_of_inj X.injective).trans hU⟩

/-- A linear isometry as an isometry onto its image. -/
def ontoImageSubspace (hU : finrank ℝ U = k) (X : U →ₗᵢ[ℝ] E) :
    U →L[ℝ] (imageSubspace hU X).1 :=
  X.equivRange.toContinuousLinearEquiv.toContinuousLinearMap

/-- A **continuous field of forms** of degree `d` over the Grassmannian `G_k(E)` of unoriented
subspaces: every `k`-dimensional subspace `V` of `E` has a form `P_V ∈ 𝒫_d(V)`, and the form
`P_{X(ℝᵏ)} ∘ X` on `ℝᵏ` depends continuously on the linear isometry `X : ℝᵏ → E`. -/
structure UnorientedFormField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k d : ℕ) where
  /-- The form on a subspace. -/
  form : ∀ V : {V : Submodule ℝ E // finrank ℝ V = k}, Form V.1 d
  continuous_form : Continuous fun X : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E =>
    (form (imageSubspace finrank_euclideanSpace_fin X)).comp
      (ontoImageSubspace finrank_euclideanSpace_fin X)

namespace UnorientedFormField

/-- The form `P_{X(U)} ∘ X` on a Euclidean space `U` of dimension `k`. -/
def restrict (P : UnorientedFormField E k d) (hU : finrank ℝ U = k) (X : U →ₗᵢ[ℝ] E) : Form U d :=
  (P.form (imageSubspace hU X)).comp (ontoImageSubspace hU X)

theorem restrict_comp (P : UnorientedFormField E k d) (hU : finrank ℝ U = k)
    (hW : finrank ℝ W = k) (g : W ≃ₗᵢ[ℝ] U) (X : U →ₗᵢ[ℝ] E) (y : W) :
    P.restrict hW (X.comp g.toLinearIsometry) y = P.restrict hU X (g y) := by
  have hr : imageSubspace hW (X.comp g.toLinearIsometry) = imageSubspace hU X := by
    refine Subtype.ext (Submodule.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨y, rfl⟩
      exact ⟨g y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨g.symm y, congrArg X (g.apply_symm_apply y)⟩
  have key {V V' : {V : Submodule ℝ E // finrank ℝ V = k}} (h : V = V') (y : V.1) (y' : V'.1)
      (hy : (y : E) = y') : P.form V y = P.form V' y' := by
    subst h
    rw [Subtype.ext hy]
  exact key hr _ _ rfl

theorem continuous_restrict (P : UnorientedFormField E k d) (hU : finrank ℝ U = k)
    [FiniteDimensional ℝ U] : Continuous fun X : U →ₗᵢ[ℝ] E => P.restrict hU X := by
  let g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] U :=
    ((stdOrthonormalBasis ℝ U).reindex (finCongr hU)).repr.symm
  refine Form.continuous_of_apply fun y => ?_
  have h (X : U →ₗᵢ[ℝ] E) : P.restrict hU X y =
      P.restrict finrank_euclideanSpace_fin (X.comp g.toLinearIsometry) (g.symm y) := by
    rw [P.restrict_comp hU _ g, g.apply_symm_apply]
  simp only [h]
  exact ((Form.continuous_apply_right _).comp P.continuous_form).comp
    (continuous_comp_isometry g.toLinearIsometry)

/-- The field of the restrictions `P|_V` of a form `P` on `E`. -/
def ofForm (P : Form E d) (k : ℕ) : UnorientedFormField E k d where
  form V := P.comp V.1.subtypeL
  continuous_form := Form.continuous_of_apply fun y =>
    P.continuous_coe.comp (continuous_isometry_apply_const y)

@[simp] theorem restrict_ofForm (P : Form E d) (hU : finrank ℝ U = k) (X : U →ₗᵢ[ℝ] E) :
    (ofForm P k).restrict hU X = P.comp X.toContinuousLinearMap := rfl

/-- The fields `P₁, …, Pₘ` over `G_k(E)` have a common `G`-symmetric restriction. -/
def HasCommonRestriction {m : ℕ} {d : Fin m → ℕ} (G : Subgroup (U ≃ₗᵢ[ℝ] U))
    (hU : finrank ℝ U = k) (P : ∀ i, UnorientedFormField E k (d i)) : Prop :=
  ∃ X : U →ₗᵢ[ℝ] E, ∀ i, IsInvariant G ((P i).restrict hU X)

end UnorientedFormField

end SymRestr
