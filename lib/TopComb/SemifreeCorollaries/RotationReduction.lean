module

public import TopComb.Homotopy.Sphere
public import TopComb.SemifreeCorollaries.StableRotations

@[expose] public section

/-!
# Families of isometries and their orbit maps

* `TopComb.SemifreeCorollaries.StablyConstant.trans`: products of stably constant families are
  stably constant;
* `TopComb.SemifreeCorollaries.stablyConstant_hyperReflection`: the products of two reflections
  `r_{φ(x)} r_e`, for a map `φ` to the unit sphere, form a stably constant family;
* `TopComb.SemifreeCorollaries.exists_fixed_family`: a family `f` of isometries over a compact
  space such that `x ↦ f(x) e` is homotopic to the constant map `e` can be replaced by a family of
  isometries that fix `e`;
* `TopComb.SemifreeCorollaries.stablyConstant_of_fixed`: for these families the space `e^⊥`
  suffices.
-/

noncomputable section

open Set Topology Function Module
open Metric (sphere)
open scoped unitInterval

namespace TopComb.SemifreeCorollaries

/-! ### Products -/

section Products

variable {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- The inverses of a stably constant family. -/
theorem StablyConstant.symm {f : X → V ≃ₗ[ℝ] V} (h : StablyConstant f) :
    StablyConstant fun x => (f x).symm := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := h
  exact ⟨m, fun p => (H p).symm, L.symm, hH.symm, fun x => congrArg _ (h0 x),
    fun x => congrArg LinearEquiv.symm (h1 x)⟩

/-- **Products of stably constant families** are stably constant. -/
theorem StablyConstant.trans {f g : X → V ≃ₗ[ℝ] V} (hf : StablyConstant f)
    (hg : StablyConstant g) (hg' : IsContinuousFamily g) :
    StablyConstant fun x => (f x).trans (g x) := by
  obtain ⟨m, H, L, hH, h0, h1⟩ := hf
  -- `g ⊕ 1` after the constant `L`
  have h2 : StablyConstant fun x => L.trans ((g x).prodCongr (.refl ℝ (Fin m → ℝ))) := by
    have h3 : StablyConstant fun x => (g x).prodCongr (.refl ℝ (Fin m → ℝ)) :=
      (hg.prod_left (Fin m → ℝ)).conj (ContinuousLinearEquiv.prodComm ℝ _ _) fun _ _ => rfl
    obtain ⟨m', H', L', hH', h0', h1'⟩ := h3
    exact ⟨m', fun p => (L.prodCongr (.refl ℝ _)).trans (H' p), (L.prodCongr (.refl ℝ _)).trans L',
      (isContinuousFamily_const _).trans hH', fun x => congrArg _ (h0' x), fun x =>
        (congrArg (LinearEquiv.trans _) (h1' x)).trans rfl⟩
  have h4 : IsContinuousFamily fun p : X × I => (H p).trans
      ((g p.1).prodCongr (.refl ℝ (Fin m → ℝ))) :=
    hH.trans ((hg'.comp continuous_fst).prodCongr (isContinuousFamily_const _))
  have h5 : StablyConstant fun x => ((f x).trans (g x)).prodCongr (.refl ℝ (Fin m → ℝ)) := by
    have h6 := StablyConstant.of_homotopy h4 (by simpa only [h0] using h2)
    simp only [h1] at h6
    exact h6
  exact h5.of_prod

end Products

/-! ### Reflections -/

section Reflections

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reflection in the hyperplane orthogonal to `v`. -/
@[irreducible] def hyperReflection (v : V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ v)ᗮ.reflection

theorem hyperReflection_apply (v w : V) :
    hyperReflection v w = w - (2 * (inner ℝ v w / ‖v‖ ^ 2)) • v := by
  rw [hyperReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rfl

theorem hyperReflection_self (v : V) : hyperReflection v v = -v := by
  unfold hyperReflection
  exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (by simp)

theorem hyperReflection_hyperReflection (v w : V) :
    hyperReflection v (hyperReflection v w) = w := by
  unfold hyperReflection
  exact Submodule.reflection_reflection _ w

/-- Reflections depend continuously on the vector. -/
theorem continuous_hyperReflection {Y : Type*} [TopologicalSpace Y] {v w : Y → V}
    (hv : Continuous v) (hw : Continuous w) (h0 : ∀ y, v y ≠ 0) :
    Continuous fun y => hyperReflection (v y) (w y) := by
  simp only [hyperReflection_apply]
  refine hw.sub ((continuous_const.mul ((hv.inner hw).div (hv.norm.pow 2) fun y => ?_)).smul hv)
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 y))

/-- For unit vectors `a` and `b` with `a + b ≠ 0`, the rotation `r_{a+b} r_a` takes `a` to `b`. -/
theorem hyperReflection_add {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a + b ≠ 0) :
    hyperReflection (a + b) (hyperReflection a a) = b := by
  have h1 : 2 * (inner ℝ (a + b) a / ‖a + b‖ ^ 2) = 1 := by
    have h2 : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
    have h3 : 2 * inner ℝ (a + b) a = ‖a + b‖ ^ 2 := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm a b, ha, hb]
      ring
    rw [← mul_div_assoc, h3, div_self h2]
  rw [hyperReflection_self, map_neg, hyperReflection_apply, h1, one_smul]
  abel

/-- The rotation `r_{2a} r_a` is the identity. -/
theorem hyperReflection_add_self (a w : V) : hyperReflection (a + a) (hyperReflection a w) = w := by
  have h : hyperReflection (a + a) = hyperReflection a := by
    unfold hyperReflection
    congr 2
    rw [← two_smul ℝ a]
    exact Submodule.span_singleton_smul_eq (by simp) a
  rw [h, hyperReflection_hyperReflection]

theorem det_hyperReflection [FiniteDimensional ℝ V] {v : V} (hv : v ≠ 0) :
    LinearMap.det (hyperReflection v).toLinearEquiv.toLinearMap = -1 := by
  unfold hyperReflection
  have h1 := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1

/-- A family of isometries that is continuous at each vector is a continuous family. -/
theorem isContinuousFamily_of_apply [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X]
    {f : X → V ≃ₗᵢ[ℝ] V} (hf : ∀ w, Continuous fun x => f x w) :
    IsContinuousFamily fun x => (f x).toLinearEquiv := by
  have h : Continuous fun x => (f x).toLinearIsometry.toContinuousLinearMap :=
    continuous_clm_apply.2 hf
  exact (h.comp continuous_fst).clm_apply continuous_snd

/-- **The products of two reflections `r_e r_{φ(x)}`**, for a map `φ` to the unit sphere, form a
stably constant family: `r_{(φ(x), 0)}` is homotopic to the reflection `r_{(0, 1)}` of `V × ℝ`. -/
theorem stablyConstant_hyperReflection [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X]
    {φ : X → V} (hφ : Continuous φ) (h0 : ∀ x, φ x ≠ 0) (e : V) : StablyConstant fun x =>
      ((hyperReflection e).trans (hyperReflection (φ x))).toLinearEquiv := by
  let v : X × I → WithLp 2 (V × ℝ) := fun p => WithLp.toLp 2 ((p.2 : ℝ) • φ p.1, 1 - (p.2 : ℝ))
  have hv : Continuous v := by
    refine (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.continuous.comp ?_
    fun_prop
  have hv0 (p) : v p ≠ 0 := fun h => by
    have h1 : 1 - (p.2 : ℝ) = 0 := congrArg WithLp.snd h
    have h2 : (p.2 : ℝ) • φ p.1 = 0 := congrArg WithLp.fst h
    rw [← sub_eq_zero.1 h1, one_smul] at h2
    exact h0 _ h2
  let R : V ≃ₗᵢ[ℝ] V := hyperReflection e
  let R' : WithLp 2 (V × ℝ) ≃ₗ[ℝ] WithLp 2 (V × ℝ) := ((WithLp.linearEquiv 2 ℝ (V × ℝ)).trans
    (R.toLinearEquiv.prodCongr (.refl ℝ ℝ))).trans (WithLp.linearEquiv 2 ℝ (V × ℝ)).symm
  have hR : Continuous R' := LinearMap.continuous_of_finiteDimensional R'.toLinearMap
  refine stablyConstant_of_equiv (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm
    (H := fun p => R'.trans (hyperReflection (v p)).toLinearEquiv)
    (L := R'.trans (hyperReflection (WithLp.toLp 2 ((0 : V), (1 : ℝ)))).toLinearEquiv)
    (continuous_hyperReflection (hv.comp continuous_fst) (hR.comp continuous_snd)
      fun p => hv0 p.1) (fun x => ?_) fun x w r => ?_
  · simp [v]
  · change hyperReflection (v (x, 1)) (WithLp.toLp 2 (R w, r)) = WithLp.toLp 2
      (hyperReflection (φ x) (R w), r)
    have h1 : ‖v (x, 1)‖ ^ 2 = ‖φ x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [v]
    have h2 : inner ℝ (v (x, 1)) (WithLp.toLp 2 (R w, r)) = inner ℝ (φ x) (R w) := by
      rw [WithLp.prod_inner_apply]
      simp [v]
    generalize R w = u at h2 ⊢
    rw [hyperReflection_apply, h1, h2, hyperReflection_apply]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [v]

/-! ### Homotopies of the orbit map -/

/-- One step of the replacement of a family along a homotopy of its orbit map. -/
theorem exists_family_step [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X]
    {f : X → V ≃ₗᵢ[ℝ] V} (hf : IsContinuousFamily fun x => (f x).toLinearEquiv) {e : V}
    {a : X × I → V} (ha : Continuous a) (ha1 : ∀ p, ‖a p‖ = 1) (h0 : ∀ x, a (x, 0) = f x e)
    (h : ∀ x t, ‖a (x, 0) - a (x, t)‖ < 2) :
    ∃ f' : X → V ≃ₗᵢ[ℝ] V, IsContinuousFamily (fun x => (f' x).toLinearEquiv) ∧
      (∀ x, f' x e = a (x, 1)) ∧ (∀ x, LinearMap.det (f' x).toLinearEquiv.toLinearMap =
        LinearMap.det (f x).toLinearEquiv.toLinearMap) ∧
      (StablyConstant (fun x => (f' x).toLinearEquiv) →
        StablyConstant fun x => (f x).toLinearEquiv) := by
  have hne (x t) : a (x, 0) + a (x, t) ≠ 0 := fun h1 => by
    have h2 := h x t
    rw [← neg_eq_of_add_eq_zero_right h1, sub_neg_eq_add, ← two_smul ℝ, norm_smul, ha1] at h2
    norm_num at h2
  have hn0 (p) : a p ≠ 0 := fun h1 => by
    have := ha1 p
    rw [h1, norm_zero] at this
    exact zero_ne_one this
  let G : X × I → V ≃ₗᵢ[ℝ] V := fun p => ((f p.1).trans (hyperReflection (a (p.1, 0)))).trans
    (hyperReflection (a (p.1, 0) + a p))
  have hG : IsContinuousFamily fun p => (G p).toLinearEquiv := by
    have h1 : Continuous fun q : (X × I) × V => f q.1.1 q.2 :=
      hf.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun q : (X × I) × V => a (q.1.1, 0) := by fun_prop
    exact continuous_hyperReflection (h2.add (by fun_prop))
      (continuous_hyperReflection h2 h1 fun q => hn0 _) fun q => hne q.1.1 q.1.2
  have hG0 (x) : G (x, 0) = f x := LinearIsometryEquiv.ext fun w => hyperReflection_add_self _ _
  refine ⟨fun x => G (x, 1), hG.comp (f := fun x => (x, (1 : I))) (by fun_prop), fun x => ?_,
    fun x => ?_, fun h1 => ?_⟩
  · change hyperReflection _ (hyperReflection (a (x, 0)) (f x e)) = _
    rw [← h0]
    exact hyperReflection_add (ha1 _) (ha1 _) (hne x 1)
  · change LinearMap.det ((hyperReflection (a (x, 0) + a (x, 1))).toLinearEquiv.toLinearMap ∘ₗ
      (hyperReflection (a (x, 0))).toLinearEquiv.toLinearMap ∘ₗ
        (f x).toLinearEquiv.toLinearMap) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, det_hyperReflection (hne x 1),
      det_hyperReflection (hn0 _)]
    ring
  · have h2 := StablyConstant.of_homotopy
      (F := fun p : X × I => (G (p.1, unitInterval.symm p.2)).toLinearEquiv)
      (hG.comp (f := fun p : X × I => (p.1, unitInterval.symm p.2)) (by fun_prop))
      (by simpa using h1)
    simpa [hG0] using h2

/-- **Families of isometries and homotopies of the orbit map**: let `f(x)` be a continuous family of
isometries over a compact space and let `a` be a homotopy from `x ↦ f(x) e` to `x ↦ c(x)` in the
unit sphere. There is a continuous family of isometries `f'` with `f'(x) e = c(x)` and
`det f'(x) = det f(x)`, and `f` is stably constant if `f'` is stably constant. -/
theorem exists_family_of_homotopy [FiniteDimensional ℝ V] {X : Type} [PseudoMetricSpace X]
    [CompactSpace X] {f : X → V ≃ₗᵢ[ℝ] V} (hf : IsContinuousFamily fun x => (f x).toLinearEquiv)
    {e : V} {a : X × I → V} (ha : Continuous a) (ha1 : ∀ p, ‖a p‖ = 1)
    (h0 : ∀ x, a (x, 0) = f x e) :
    ∃ f' : X → V ≃ₗᵢ[ℝ] V, IsContinuousFamily (fun x => (f' x).toLinearEquiv) ∧
      (∀ x, f' x e = a (x, 1)) ∧ (∀ x, LinearMap.det (f' x).toLinearEquiv.toLinearMap =
        LinearMap.det (f x).toLinearEquiv.toLinearMap) ∧
      (StablyConstant (fun x => (f' x).toLinearEquiv) →
        StablyConstant fun x => (f x).toLinearEquiv) := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous ha) 2 two_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have key (k : ℕ) : ∃ f' : X → V ≃ₗᵢ[ℝ] V, IsContinuousFamily (fun x => (f' x).toLinearEquiv) ∧
      (∀ x, f' x e = a (x, P (k * (1 / ((n : ℝ) + 1))))) ∧
      (∀ x, LinearMap.det (f' x).toLinearEquiv.toLinearMap =
        LinearMap.det (f x).toLinearEquiv.toLinearMap) ∧
      (StablyConstant (fun x => (f' x).toLinearEquiv) →
        StablyConstant fun x => (f x).toLinearEquiv) := by
    induction k with
    | zero => exact ⟨f, hf, fun x => by simp [P, ← h0], fun _ => rfl, id⟩
    | succ k ih =>
      obtain ⟨f₁, hf₁, h1, h2, h3⟩ := ih
      obtain ⟨f₂, hf₂, h4, h5, h6⟩ := exists_family_step hf₁ (e := e)
        (a := fun p => a (p.1, P ((k + p.2) * (1 / ((n : ℝ) + 1)))))
        (ha.comp (continuous_fst.prodMk (hP.comp (by fun_prop)))) (fun _ => ha1 _)
        (fun x => by simp [h1]) fun x t => by
          rw [← dist_eq_norm]
          refine h ?_
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
          refine (abs_projIcc_sub_projIcc zero_le_one).trans_lt (lt_of_le_of_lt ?_ hn)
          have h7 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          rw [← sub_mul, abs_mul, abs_of_nonneg h7]
          refine mul_le_of_le_one_left h7 ?_
          simpa [abs_of_nonneg t.2.1] using t.2.2
      exact ⟨f₂, hf₂, fun x => by simpa using h4 x, fun x => (h5 x).trans (h2 x), h3 ∘ h6⟩
  obtain ⟨f', hf', h1, h2, h3⟩ := key (n + 1)
  refine ⟨f', hf', fun x => (h1 x).trans ?_, h2, h3⟩
  have h4 : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
    push_cast
    field_simp
  rw [h4]
  simp [P]

/-! ### Families with a fixed vector -/

/-- **Families of isometries that fix a vector `e`** are stably constant if their restrictions to
the space `e^⊥` are stably constant. -/
theorem stablyConstant_of_fixed [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X]
    {f : X → V ≃ₗᵢ[ℝ] V} (hf : IsContinuousFamily fun x => (f x).toLinearEquiv) {e : V}
    (he : ∀ x, f x e = e)
    (h : ∀ g : X → (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ, IsContinuousFamily (fun x => (g x).toLinearEquiv) →
      (∀ x, LinearMap.det (g x).toLinearEquiv.toLinearMap =
        LinearMap.det (f x).toLinearEquiv.toLinearMap) →
      StablyConstant fun x => (g x).toLinearEquiv) :
    StablyConstant fun x => (f x).toLinearEquiv := by
  let W : Submodule ℝ V := (ℝ ∙ e)ᗮ
  have hW (x) (w : V) (hw : w ∈ W) : f x w ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
    rw [← hw, ← (f x).inner_map_map e w, he]
  let l : ∀ x, W →ₗᵢ[ℝ] W := fun x =>
    ⟨(f x).toLinearEquiv.toLinearMap.restrict (hW x), fun w => (f x).norm_map w⟩
  let g : X → W ≃ₗᵢ[ℝ] W := fun x => (l x).toLinearIsometryEquiv rfl
  have hg (x) (w : W) : (g x w : V) = f x w := by
    rw [LinearIsometry.coe_toLinearIsometryEquiv]
    rfl
  let E : ((ℝ ∙ e) × W) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl _ _
    (Submodule.isCompl_orthogonal _)
  have hE (x) (v : (ℝ ∙ e) × W) : f x (E v) = E (v.1, g x v.2) := by
    change f x (v.1 + v.2) = v.1 + (g x v.2 : V)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.1.2
    rw [map_add, hg, ← hc, map_smul, he]
  have hgc : IsContinuousFamily fun x => (g x).toLinearEquiv := by
    refine Continuous.subtype_mk (p := (· ∈ W)) (f := fun q : X × W => f q.1 q.2) ?_
      (fun q => hW q.1 _ q.2.2) |>.congr fun q => Subtype.ext (hg _ _).symm
    exact hf.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine ((h g hgc fun x => ?_).prod_left (ℝ ∙ e)).conj E.toContinuousLinearEquiv hE
  have h1 : (f x).toLinearEquiv.toLinearMap = E.toLinearMap ∘ₗ
      (LinearMap.id.prodMap (g x).toLinearEquiv.toLinearMap) ∘ₗ E.symm.toLinearMap :=
    LinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := E.surjective v
      exact (hE x w).trans (congrArg (fun u : (ℝ ∙ e) × W => E (u.1, g x u.2))
        (E.symm_apply_apply w).symm)
  rw [h1, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

end Reflections

end TopComb.SemifreeCorollaries
