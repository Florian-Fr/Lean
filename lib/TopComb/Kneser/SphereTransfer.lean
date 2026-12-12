module

public import TopComb.Kneser.CyclicSphere

/-!
# Sphere maps from deleted joins

Normalization of the nonzero extension in Theorem 5.4 of arXiv:1710.09434, followed by a
linear identification of the target with Euclidean space. Conjugating the action by the
radial sphere homeomorphism gives the required free action on the standard sphere.
-/

@[expose] public section

noncomputable section

open Metric NormedSpace

namespace TopComb

section Sphere

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]

/-- A linear isomorphism induces a homeomorphism of unit spheres by radial projection. -/
def linearUnitSphereHomeomorph (e : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨NormedSpace.normalize (e x), mem_sphere_zero_iff_norm.2
    (norm_normalize (e.toLinearEquiv.map_ne_zero_iff.mpr (ne_zero_of_mem_sphere one_ne_zero x)))⟩
  invFun y := ⟨NormedSpace.normalize (e.symm y), mem_sphere_zero_iff_norm.2
    (norm_normalize (e.symm.toLinearEquiv.map_ne_zero_iff.mpr
      (ne_zero_of_mem_sphere one_ne_zero y)))⟩
  left_inv x := by
    apply Subtype.ext
    change NormedSpace.normalize (e.symm (NormedSpace.normalize (e (x : E)))) = x
    have hx := ne_zero_of_mem_sphere one_ne_zero x
    change NormedSpace.normalize (e.symm (‖e (x : E)‖⁻¹ • e (x : E))) = x
    rw [map_smul, e.symm_apply_apply]
    have hpos : 0 < ‖e (x : E)‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (e.toLinearEquiv.map_ne_zero_iff.mpr hx))
    rw [normalize_smul_of_pos hpos]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.property)
  right_inv y := by
    apply Subtype.ext
    change NormedSpace.normalize (e (NormedSpace.normalize (e.symm (y : F)))) = y
    have hy := ne_zero_of_mem_sphere one_ne_zero y
    change NormedSpace.normalize (e (‖e.symm (y : F)‖⁻¹ • e.symm (y : F))) = y
    rw [map_smul, e.apply_symm_apply]
    have hpos : 0 < ‖e.symm (y : F)‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (e.symm.toLinearEquiv.map_ne_zero_iff.mpr hy))
    rw [normalize_smul_of_pos hpos]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 y.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((e.continuous.comp continuous_subtype_val).norm.inv₀
      (fun x : sphere (0 : E) 1 => norm_ne_zero_iff.2
        (e.toLinearEquiv.map_ne_zero_iff.mpr (ne_zero_of_mem_sphere one_ne_zero x)))).smul
      (e.continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((e.symm.continuous.comp continuous_subtype_val).norm.inv₀
      (fun y : sphere (0 : F) 1 => norm_ne_zero_iff.2
        (e.symm.toLinearEquiv.map_ne_zero_iff.mpr (ne_zero_of_mem_sphere one_ne_zero y)))).smul
      (e.symm.continuous.comp continuous_subtype_val)

/-- A linear isometric transformation restricts to a homeomorphism of the unit sphere. -/
def linearIsometryUnitSphere (e : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun x := ⟨e x, mem_sphere_zero_iff_norm.2
    ((e.norm_map x).trans (mem_sphere_zero_iff_norm.1 x.property))⟩
  invFun x := ⟨e.symm x, mem_sphere_zero_iff_norm.2
    ((e.symm.norm_map x).trans (mem_sphere_zero_iff_norm.1 x.property))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The action on the unit sphere induced by a linear isometric representation. -/
def unitSphereRepresentation (ρ : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* (sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) where
  toFun g := linearIsometryUnitSphere (ρ g)
  map_one' := by
    ext x
    change ρ 1 (x : E) = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g * h) (x : E) = ρ g (ρ h (x : E))
    rw [map_mul]
    rfl

/-- Conjugate an action on a unit sphere by a homeomorphism. -/
def transferredSphereRepresentation (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* (sphere (0 : F) 1 ≃ₜ sphere (0 : F) 1) where
  toFun g := (e.symm.trans (unitSphereRepresentation ρ g)).trans e
  map_one' := by
    apply Homeomorph.ext
    intro x
    change e (unitSphereRepresentation ρ 1 (e.symm x)) = x
    rw [map_one]
    exact e.apply_symm_apply x
  map_mul' g h := by
    apply Homeomorph.ext
    intro x
    change e (unitSphereRepresentation ρ (g * h) (e.symm x)) =
      e (unitSphereRepresentation ρ g (e.symm (e (unitSphereRepresentation ρ h (e.symm x)))))
    rw [e.symm_apply_apply, map_mul]
    rfl

omit [NormedSpace ℝ F] in
/-- Conjugating the sphere action of a free representation preserves freeness. -/
theorem transferredSphereRepresentation_free
    (e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (hρ : FreeLinearSphereAction ρ) :
    ∀ g x, transferredSphereRepresentation e ρ g x = x → g = 1 := by
  intro g x hx
  apply hρ g (e.symm x) (ne_zero_of_mem_sphere one_ne_zero (e.symm x))
  have h : unitSphereRepresentation ρ g (e.symm x) = e.symm x := by
    apply e.injective
    change transferredSphereRepresentation e ρ g x = e (e.symm x)
    rw [e.apply_symm_apply]
    exact hx
  exact congrArg Subtype.val h

end Sphere

variable {r c n N : ℕ}

/-- The cyclic action on deleted-join coordinates, restricted to the deleted join. -/
def cyclicDeletedJoinAction (hr : 0 < r) (K : Cx n) (g : Multiplicative (ZMod r))
    (z : deletedJoin r K) : deletedJoin r K :=
  ⟨tupAct (cyclicLabelPerm hr g) z, tupAct_mem_deletedJoin _ z.property⟩

/-- The Euclidean identification of the sum representation in Theorem 5.4 of
arXiv:1710.09434. Its unit sphere has dimension `N + (r - 1) * c`. -/
def deletedJoinTargetEquiv (hr : 1 ≤ r) :
    (EuclideanSpace ℝ (Fin (N + 1)) × Wsub r c) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1)) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_Wsub hr]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega)

/-- Theorem 5.4 of arXiv:1710.09434: a sphere map on the smaller deleted join and a
`c`-coloring give a map to a free sphere of dimension `N + (r - 1) * c`. -/
theorem exists_deletedJoin_sphereMap (hr : r.Prime)
    (ρ : Multiplicative (ZMod r) →*
      (EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1))))
    (hρ : FreeLinearSphereAction ρ) {K L : Cx n}
    (hKL : K.faces ⊆ L.faces) (hc : KGColorable r c K L)
    (f : (Fin r → Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (N + 1)))
    (hf : ContinuousOn f (deletedJoin r K))
    (hfs : ∀ z ∈ deletedJoin r K, ‖f z‖ = 1)
    (he : ∀ g z, z ∈ deletedJoin r K →
      f (tupAct (cyclicLabelPerm hr.pos g) z) = ρ g (f z)) :
    ∃ (τ : Multiplicative (ZMod r) →*
        (sphere (0 : EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1))) 1 ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1))) 1))
      (F : deletedJoin r L →
        sphere (0 : EuclideanSpace ℝ (Fin (N + (r - 1) * c + 1))) 1),
      (∀ g x, τ g x = x → g = 1) ∧ Continuous F ∧
        ∀ g z, F (cyclicDeletedJoinAction hr.pos L g z) = τ g (F z) := by
  let : NeZero r := ⟨hr.ne_zero⟩
  let : TietzeExtension.{0} (EuclideanSpace ℝ (Fin (N + 1))) :=
    TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toHomeomorph
  obtain ⟨F, hFc, hFne, hFe, -⟩ := exists_deletedJoinMap (cyclicLabelPerm hr.pos) ρ
    hKL hc f hf he (fun z hz => by have h := hfs z hz; intro heq; simp [heq] at h)
  let ρ' := sumSphereRepresentation (c := c) (cyclicLabelPerm hr.pos) ρ
  let e := linearUnitSphereHomeomorph (deletedJoinTargetEquiv (N := N) (c := c)
    (show 1 ≤ r from hr.one_lt.le))
  let F₀ : deletedJoin r L → sphere (0 : EuclideanSpace ℝ (Fin (N + 1)) × Wsub r c) 1 :=
    fun z => ⟨NormedSpace.normalize (F z),
      mem_sphere_zero_iff_norm.2 (norm_normalize (hFne z z.property))⟩
  have hF₀ : Continuous F₀ := by
    apply Continuous.subtype_mk
    exact ((hFc.comp continuous_subtype_val).norm.inv₀
      (fun z : deletedJoin r L => norm_ne_zero_iff.2 (hFne z z.property))).smul
      (hFc.comp continuous_subtype_val)
  have hF₀e : ∀ g z, F₀ (cyclicDeletedJoinAction hr.pos L g z) =
      unitSphereRepresentation ρ' g (F₀ z) := by
    intro g z
    apply Subtype.ext
    have hFge : F (tupAct (cyclicLabelPerm hr.pos g) z) = ρ' g (F z) := by
      apply Prod.ext
      · exact (hFe g z).1
      · exact Subtype.ext (hFe g z).2
    change NormedSpace.normalize (F (tupAct (cyclicLabelPerm hr.pos g) z)) =
      ρ' g (NormedSpace.normalize (F z))
    rw [hFge]
    simp only [NormedSpace.normalize, (ρ' g).norm_map, map_smul]
  refine ⟨transferredSphereRepresentation e ρ', e ∘ F₀,
    transferredSphereRepresentation_free e ρ' (free_sumSphereRepresentation hr ρ hρ),
    e.continuous.comp hF₀, ?_⟩
  intro g z
  change e (F₀ (cyclicDeletedJoinAction hr.pos L g z)) =
    e (unitSphereRepresentation ρ' g (e.symm (e (F₀ z))))
  rw [e.symm_apply_apply, hF₀e]

end TopComb
