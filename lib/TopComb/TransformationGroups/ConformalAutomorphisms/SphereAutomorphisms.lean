module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
public import TopComb.TransformationGroups.ConformalAutomorphisms.ConformalInjections
public import TopComb.TransformationGroups.ConformalAutomorphisms.LorentzSimilarities
public import TopComb.TransformationGroups.FoundationExercises.ConformalSphere

/-!
# The conformal automorphisms of the sphere

Let `n ≥ 2`. Each conformal automorphism of the round sphere `Sⁿ`, that is each diffeomorphism
which multiplies the Riemannian metric by a positive function, is the action of an element of the
Lorentz group `O(n + 1, 1)⁺` (`TopComb.lorentzConformalHom_surjective`). Hence `O(n + 1, 1)⁺` is
isomorphic to the group of the conformal automorphisms of `Sⁿ` (`TopComb.lorentzConformalEquiv`).
See T. tom Dieck, *Transformation Groups*, Exercise I.(2.19).16.

Let `e' = f(e)`. In stereographic coordinates from `e` and `e'` the automorphism `f` becomes an
injective conformal map between Euclidean spaces of dimension `n`
(`TopComb.conformalCoordinates`), hence a similarity by Liouville's theorem for `n ≥ 3` and by
complex analysis for `n = 2`. Similarities come from the Lorentz group.
-/

@[expose] public section

noncomputable section

open Bundle Metric Module
open scoped ContDiff Manifold

namespace TopComb

variable {n : ℕ}

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The unit sphere of `ℝⁿ⁺¹`. -/
local notation "𝕊 " n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The map `f` in the stereographic coordinates from `e` and from `f e`. -/
def conformalCoordinates (f : 𝕊 n → 𝕊 n) (e : 𝕊 n) (w : (ℝ ∙ e.1)ᗮ) : (ℝ ∙ (f e).1)ᗮ :=
  stereoToFun (f e).1 (f (stereoInvFun (norm_eq_of_mem_sphere e) w)).1

/-- The defining property of the coordinate form of an injective map `f`. -/
theorem stereoInvFun_conformalCoordinates {f : 𝕊 n → 𝕊 n} (hf : Function.Injective f) (e : 𝕊 n)
    (w : (ℝ ∙ e.1)ᗮ) :
    stereoInvFun (norm_eq_of_mem_sphere (f e)) (conformalCoordinates f e w) =
      f (stereoInvFun (norm_eq_of_mem_sphere e) w) :=
  stereo_left_inv _ fun h =>
    stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere e) w (hf (Subtype.ext h))

/-- The coordinate form of an injective map is injective. -/
theorem conformalCoordinates_injective {f : 𝕊 n → 𝕊 n} (hf : Function.Injective f) (e : 𝕊 n) :
    Function.Injective (conformalCoordinates f e) := fun w w' h => by
  have h1 := congrArg (stereoInvFun (norm_eq_of_mem_sphere (f e))) h
  rw [stereoInvFun_conformalCoordinates hf, stereoInvFun_conformalCoordinates hf] at h1
  rw [← stereo_right_inv (norm_eq_of_mem_sphere e) w, hf h1, stereo_right_inv]

/-- The inverse stereographic projection is a smooth map into the sphere. -/
theorem contMDiff_stereoInvFun (e : 𝕊 n) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, (ℝ ∙ e.1)ᗮ) (𝓡 n) k (stereoInvFun (norm_eq_of_mem_sphere e)) :=
  ContMDiff.codRestrict_sphere (f := fun w : (ℝ ∙ e.1)ᗮ => stereoInvFunAux e.1 w.1)
    (contDiff_stereoInvFunAux.comp (ℝ ∙ e.1)ᗮ.subtypeL.contDiff).contMDiff
    fun w => (stereoInvFun (norm_eq_of_mem_sphere e) w).2

/-- The composition of a smooth map of the sphere with the inverse stereographic projection is a
smooth map into `ℝⁿ⁺¹`. -/
theorem contDiff_coe_comp_stereoInvFun {k : ℕ∞ω} {f : 𝕊 n → 𝕊 n} (hf : ContMDiff (𝓡 n) (𝓡 n) k f)
    (e : 𝕊 n) :
    ContDiff ℝ k fun w => (f (stereoInvFun (norm_eq_of_mem_sphere e) w)).1 :=
  (contMDiff_coe_sphere.comp (hf.comp (contMDiff_stereoInvFun e k))).contDiff

/-- The coordinate form of a smooth injective map is smooth. -/
theorem contDiff_conformalCoordinates {k : ℕ∞ω} {f : 𝕊 n → 𝕊 n}
    (hf : ContMDiff (𝓡 n) (𝓡 n) k f) (hi : Function.Injective f) (e : 𝕊 n) :
    ContDiff ℝ k (conformalCoordinates f e) := by
  rw [← contDiffOn_univ]
  refine contDiffOn_stereoToFun.comp (contDiff_coe_comp_stereoInvFun hf e).contDiffOn
    fun w _ h => ?_
  refine stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere e) w (hi (Subtype.ext ?_))
  exact ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere (f e))
    (norm_eq_of_mem_sphere _)).1 h).symm

/-- The derivative of the inverse stereographic projection multiplies inner products by a positive
number. -/
theorem exists_inner_fderiv_stereoInvFun (e : 𝕊 n) (w : (ℝ ∙ e.1)ᗮ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v,
      inner ℝ (fderiv ℝ (fun w => (stereoInvFun (norm_eq_of_mem_sphere e) w).1) w u)
        (fderiv ℝ (fun w => (stereoInvFun (norm_eq_of_mem_sphere e) w).1) w v) =
          c * inner ℝ u v := by
  have hd : HasFDerivAt (fun w => (stereoInvFun (norm_eq_of_mem_sphere e) w).1)
      ((fderiv ℝ (stereoInvFunAux e.1) w.1).comp (ℝ ∙ e.1)ᗮ.subtypeL) w :=
    ((contDiff_stereoInvFunAux (m := 1)).differentiable one_ne_zero _).hasFDerivAt.comp w
      (ℝ ∙ e.1)ᗮ.subtypeL.hasFDerivAt
  refine ⟨(4 / (‖w.1‖ ^ 2 + 4)) ^ 2, by positivity, fun u v => ?_⟩
  rw [hd.fderiv]
  exact TauCeti.inner_fderiv_stereoInvFunAux (norm_eq_of_mem_sphere e) w.2 u.2 v.2

/-- **The coordinate form of a conformal map is conformal.** -/
theorem conformalAt_conformalCoordinates {f : 𝕊 n → 𝕊 n} (hf : ContMDiff (𝓡 n) (𝓡 n) 1 f)
    (hi : Function.Injective f) {c : 𝕊 n → ℝ} (hc : ∀ x, 0 < c x)
    (h : ∀ (x : 𝕊 n) (u v : TangentSpace (𝓡 n) x),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) = c x * inner ℝ u v)
    (e : 𝕊 n) (w : (ℝ ∙ e.1)ᗮ) : ConformalAt (conformalCoordinates f e) w := by
  let σ := stereoInvFun (norm_eq_of_mem_sphere e)
  let σ' := stereoInvFun (norm_eq_of_mem_sphere (f e))
  let g := conformalCoordinates f e
  have hσ := contMDiff_stereoInvFun e 1
  have hg : Differentiable ℝ g :=
    (contDiff_conformalCoordinates hf hi e).differentiable one_ne_zero
  -- the derivative of `f ∘ σ`
  have hι : ∀ y : 𝕊 n, MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : 𝕊 n → _) y :=
    fun y => (contMDiff_coe_sphere (n := n) (m := 1)).mdifferentiableAt one_ne_zero
  have h1 : ∀ u, fderiv ℝ (fun w => (σ w).1) w u =
      mvfderiv (𝓡 n) (Subtype.val : 𝕊 n → EuclideanSpace ℝ (Fin (n + 1))) (σ w)
        (mfderiv 𝓘(ℝ, (ℝ ∙ e.1)ᗮ) (𝓡 n) σ w u) := fun u => by
    have h2 := mvfderiv_comp_apply w (hι (σ w)) (hσ.mdifferentiableAt one_ne_zero) u
    rw [← h2, mvfderiv_eq_fderiv]
    rfl
  have h3 : ∀ u, fderiv ℝ (fun w => (f (σ w)).1) w u =
      mvfderiv (𝓡 n) (Subtype.val : 𝕊 n → EuclideanSpace ℝ (Fin (n + 1))) (f (σ w))
        (mfderiv (𝓡 n) (𝓡 n) f (σ w) (mfderiv 𝓘(ℝ, (ℝ ∙ e.1)ᗮ) (𝓡 n) σ w u)) := fun u => by
    have h2 := mvfderiv_comp_apply w (hι (f (σ w)))
      ((hf.comp hσ).mdifferentiableAt one_ne_zero) u
    have h4 := mfderiv_comp_apply w (hf.mdifferentiableAt one_ne_zero)
      (hσ.mdifferentiableAt one_ne_zero) u
    refine Eq.trans ?_ (h2.trans (congrArg _ h4))
    rw [mvfderiv_eq_fderiv]
    rfl
  -- the derivative of `σ' ∘ g`
  have h5 : (fun w => (f (σ w)).1) = (fun w => (σ' w).1) ∘ g :=
    funext fun w => congrArg Subtype.val (stereoInvFun_conformalCoordinates hi e w).symm
  have h6 : ∀ u, fderiv ℝ (fun w => (f (σ w)).1) w u =
      fderiv ℝ (fun w => (σ' w).1) (g w) (fderiv ℝ g w u) := fun u => by
    have hσ' : Differentiable ℝ fun w => (σ' w).1 :=
      (contDiff_coe_comp_stereoInvFun (contMDiff_id (I := 𝓡 n) (n := 1)) (f e)).differentiable
        one_ne_zero
    rw [h5, fderiv_comp w (hσ' _) (hg w)]
    rfl
  obtain ⟨a, ha, ha'⟩ := exists_inner_fderiv_stereoInvFun e w
  obtain ⟨b, hb, hb'⟩ := exists_inner_fderiv_stereoInvFun (f e) (g w)
  refine conformalAt_iff'.2 ⟨b⁻¹ * (c (σ w) * a), by have := hc (σ w); positivity, fun u v => ?_⟩
  have h7 := hb' (fderiv ℝ g w u) (fderiv ℝ g w v)
  rw [← h6, ← h6, h3, h3, ← TauCeti.inner_tangentSpace_sphere, h,
    TauCeti.inner_tangentSpace_sphere, ← h1, ← h1, ha'] at h7
  rw [mul_assoc, mul_assoc, h7, inv_mul_cancel_left₀ hb.ne']

/-- **Each conformal automorphism of `Sⁿ`, `n ≥ 2`, comes from the Lorentz group.** Here a conformal
automorphism is a bijective map of class `C³` whose derivative multiplies the Riemannian metric by a
positive function. -/
theorem exists_orthochronous_smul_eq (hn : 2 ≤ n) {f : 𝕊 n → 𝕊 n}
    (hf : ContMDiff (𝓡 n) (𝓡 n) 3 f) (hb : Function.Bijective f) {c : 𝕊 n → ℝ}
    (hc : ∀ x, 0 < c x)
    (h : ∀ (x : 𝕊 n) (u v : TangentSpace (𝓡 n) x),
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) = c x * inner ℝ u v) :
    ∃ A : orthochronousGroup (n + 1), ∀ x, A • x = f x := by
  have : Nonempty (𝕊 n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨e⟩ := this
  have hdim : ∀ x : 𝕊 n, finrank ℝ (ℝ ∙ x.1)ᗮ = n := fun x =>
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere x)
  obtain ⟨r, A, a, hr, hA⟩ := exists_eq_smul_add_of_injective_of_conformalAt
    (hn.trans_eq (hdim e).symm) ((hdim e).trans (hdim (f e)).symm)
    (contDiff_conformalCoordinates hf hb.1 e) (conformalCoordinates_injective hb.1 e)
    (conformalAt_conformalCoordinates (hf.of_le (by norm_num)) hb.1 hc h e)
  obtain ⟨B, hB⟩ := exists_orthochronous_smul_stereoInvFun A a (norm_eq_of_mem_sphere e)
    (norm_eq_of_mem_sphere (f e)) hr
  have key : ∀ x, x ≠ e → B • x = f x := fun x hx => by
    have hx' : stereoInvFun (norm_eq_of_mem_sphere e) (stereoToFun e.1 x.1) = x :=
      stereo_left_inv _ fun h => hx (Subtype.ext h)
    rw [← hx', hB, ← hA, stereoInvFun_conformalCoordinates hb.1]
  refine ⟨B, fun x => ?_⟩
  by_cases hx : x = e
  · obtain ⟨y, hy⟩ := hb.2 (B • x)
    by_cases hy' : y = e
    · rw [hx, ← hy', hy, hx, hy']
    · exact absurd (MulAction.injective B ((key y hy').trans hy)) (hx ▸ hy')
  · exact key x hx

/-- **The homomorphism from `O(n + 1, 1)⁺` to the group of the conformal automorphisms of `Sⁿ` is
surjective for `n ≥ 2`.** -/
theorem lorentzConformalHom_surjective (hn : 2 ≤ n) :
    Function.Surjective (lorentzConformalHom n) := by
  rintro ⟨f, c, hc, h⟩
  obtain ⟨A, hA⟩ := exists_orthochronous_smul_eq hn (f.contMDiff.of_le (ENat.LEInfty.out (m := 3)))
    f.bijective hc h
  exact ⟨A, Subtype.ext (Diffeomorph.ext hA)⟩

/-- **The group `O(n + 1, 1)⁺` is the group of the conformal automorphisms of `Sⁿ`, `n ≥ 2`.** -/
def lorentzConformalEquiv (hn : 2 ≤ n) :
    orthochronousGroup (n + 1) ≃* conformalGroup (𝓡 n) (𝕊 n) :=
  MulEquiv.ofBijective (lorentzConformalHom n)
    ⟨lorentzConformalHom_injective (by omega), lorentzConformalHom_surjective hn⟩

@[simp]
theorem lorentzConformalEquiv_apply (hn : 2 ≤ n) (A : orthochronousGroup (n + 1)) (x : 𝕊 n) :
    (lorentzConformalEquiv hn A).1 x = A • x := rfl

end TopComb
