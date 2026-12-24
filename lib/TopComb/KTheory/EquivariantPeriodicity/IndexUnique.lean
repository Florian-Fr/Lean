module

public import TopComb.KTheory.EquivariantPairs.NearIdempotents
public import TopComb.KTheory.EquivariantPeriodicity.IndexBundles

/-!
# Uniqueness of index sequences

Let `Fₙ` and `Fₙ'` be two index sequences of the same `G`-bundle `E` over `X × S²`, `X` compact.
Then `Fₙ` and `Fₙ'` are isomorphic for large `n`
(`TopComb.BurnsideRing.IsIndex.eventually_nonempty_iso`).

The isomorphism is the integral of the composites `Fₙ → E_(x, s) → Fₙ'`. Its composite with the
corresponding map `Fₙ' → Fₙ` is injective on the fibres since the kernels of the two index
presentations are close to each other (`TopComb.SphereKernel.eq_zero_of_integral_pairs`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb

/-! ### Two pairs of operators with close kernels -/

namespace SphereKernel

section Pairs

variable {V V' U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V']
  [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]

omit [CompleteSpace U] in
theorem norm_integral_clm_apply_le {a : Param → U →L[ℂ] U} (ha : Continuous a) (φ : C(Param, U))
    {B : ℝ} (hB : ∫ t, ‖a t‖ ≤ B) : ‖∫ t, a t (φ t)‖ ≤ B * ‖φ‖ := by
  calc ‖∫ t, a t (φ t)‖ ≤ ∫ t, ‖a t‖ * ‖φ‖ :=
        (norm_integral_le_integral_norm _).trans (integral_mono
          (integrable_of_continuous (ha.clm_apply φ.continuous).norm)
          (integrable_of_continuous (ha.norm.mul continuous_const))
          fun t ↦ ((a t).le_opNorm _).trans (by gcongr; exact φ.norm_coe_le_norm t))
    _ = (∫ t, ‖a t‖) * ‖φ‖ := integral_mul_const _ _
    _ ≤ B * ‖φ‖ := by gcongr

/-- Let `(I, R)` and `(I', R')` be two pairs of families of operators `V → U → V`, `V' → U → V'`
with close kernels `I(s) R(t)` and `I'(s) R'(t)`. If `w = ∫ R(t) I(t) w dt` and the composite of the
operators `∫ R'(t) I(t) dt` and `∫ R(t) I'(t) dt` maps `w` to zero, then `w = 0`. -/
theorem eq_zero_of_integral_pairs {I : Param → V →L[ℂ] U} {R : Param → U →L[ℂ] V}
    {I' : Param → V' →L[ℂ] U} {R' : Param → U →L[ℂ] V'} (hI : Continuous I) (hR : Continuous R)
    (hI' : Continuous I') (hR' : Continuous R') {w : V} (hw : ∫ t, R t (I t w) = w)
    (h0 : ∫ t, R t (I' t (∫ u, R' u (I u w))) = 0) {B δ : ℝ} (hδ0 : 0 ≤ δ)
    (hB : ∀ s, ∫ t, ‖I s ∘L R t‖ ≤ B) (hδ : ∀ s, ∫ t, ‖I s ∘L R t - I' s ∘L R' t‖ ≤ δ)
    (hBδ : B * δ < 1) : w = 0 := by
  set v := ∫ u, R' u (I u w) with hv
  let y : C(Param, U) := ⟨fun s ↦ I s w, hI.clm_apply continuous_const⟩
  let z : C(Param, U) := ⟨fun s ↦ I' s v, hI'.clm_apply continuous_const⟩
  have hB0 : 0 ≤ B := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hB (0, 0))
  have e1 (s : Param) : ∫ t, (I s ∘L R t) (y t) = y s := by
    change ∫ t, I s (R t (I t w)) = I s w
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_of_continuous
      (hR.clm_apply (hI.clm_apply continuous_const))), hw]
  have e2 (s : Param) : ∫ t, (I' s ∘L R' t) (y t) = z s := by
    change ∫ t, I' s (R' t (I t w)) = I' s v
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_of_continuous
      (hR'.clm_apply (hI.clm_apply continuous_const)))]
  have e3 (s : Param) : ∫ t, (I s ∘L R t) (z t) = 0 := by
    change ∫ t, I s (R t (I' t v)) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_of_continuous
      (hR.clm_apply (hI'.clm_apply continuous_const))), h0, map_zero]
  have c1 (s : Param) : Continuous fun t ↦ I s ∘L R t := continuous_const.clm_comp hR
  have c2 (s : Param) : Continuous fun t ↦ I' s ∘L R' t := continuous_const.clm_comp hR'
  have h1 : ‖y - z‖ ≤ δ * ‖y‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
    have h2 : (y - z) s = ∫ t, (I s ∘L R t - I' s ∘L R' t) (y t) := by
      rw [ContinuousMap.sub_apply, ← e1, ← e2, ← integral_sub]
      · rfl
      · exact integrable_of_continuous ((c1 s).clm_apply y.continuous)
      · exact integrable_of_continuous ((c2 s).clm_apply y.continuous)
    rw [h2]
    exact norm_integral_clm_apply_le ((c1 s).sub (c2 s)) y (hδ s)
  have h3 : ‖y‖ ≤ B * ‖y - z‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_
    have h4 : y s = ∫ t, (I s ∘L R t) ((y - z) t) := by
      simp only [ContinuousMap.sub_apply, map_sub]
      rw [integral_sub, e1, e3, sub_zero]
      · exact integrable_of_continuous ((c1 s).clm_apply y.continuous)
      · exact integrable_of_continuous ((c1 s).clm_apply z.continuous)
    rw [h4]
    exact norm_integral_clm_apply_le (c1 s) _ (hB s)
  have h5 : ‖y‖ ≤ (B * δ) * ‖y‖ := h3.trans (by
    rw [mul_assoc]
    gcongr)
  have h6 : y = 0 := norm_le_zero_iff.1 (by nlinarith [norm_nonneg y])
  have h7 (t : Param) : I t w = 0 := DFunLike.congr_fun h6 t
  rw [← hw]
  simp only [h7, map_zero, integral_zero]

end Pairs

/-! ### Kernels in a normed space -/

section Norm

variable {X : Type*} [TopologicalSpace X] {H : Type*} [AddCommGroup H] [Module ℂ H]
  [Module.Finite ℂ H] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]

theorem apply_eq_sum_coord (T : H →ₗ[ℂ] N) (h : H) :
    T h = ∑ j, (Module.finBasis ℂ H).coord j h • T (Module.finBasis ℂ H j) := by
  conv_lhs => rw [← (Module.finBasis ℂ H).sum_repr h, map_sum]
  simp only [map_smul, Module.Basis.coord_apply]

/-- The composite of a continuous function with values in a finite-dimensional space and a linear
map into a normed space is continuous. -/
theorem continuous_linear_comp {f : X → H} (hf : BurnsideRing.MatrixContinuous f) (T : H →ₗ[ℂ] N) :
    Continuous fun x ↦ T (f x) := by
  rw [show (fun x ↦ T (f x)) = _ from funext fun x ↦ apply_eq_sum_coord T (f x)]
  exact continuous_finsetSum _ fun j _ ↦ (hf _).smul continuous_const

theorem linear_fibreIntegral [CompleteSpace N] {f : Param → H}
    (hf : BurnsideRing.MatrixContinuous f) (T : H →ₗ[ℂ] N) :
    T (fibreIntegral f) = ∫ s, T (f s) := by
  rw [apply_eq_sum_coord T, show (fun s ↦ T (f s)) = _ from funext fun s ↦
    apply_eq_sum_coord T (f s)]
  simp only [apply_fibreIntegral hf]
  rw [integral_finsetSum (f := fun j s ↦ (Module.finBasis ℂ H).coord j (f s) •
    T (Module.finBasis ℂ H j)) _ fun j _ ↦ integrable_of_continuous ((hf _).smul continuous_const)]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_smul_const _ _).symm

omit [TopologicalSpace X] in
/-- The integrals of the norms of vanishing kernels converge to zero. -/
theorem KernelNull.norm {D : ℕ → X → Param → Param → H} (h : KernelNull D) (T : H →ₗ[ℂ] N)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in Filter.atTop, ∀ x s, ∫ t, ‖T (D n x s t)‖ ≤ ε := by
  let b := Module.finBasis ℂ H
  let C := ∑ j, ‖T (b j)‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h1 (j) := h.null (b.coord j) (ε / (C + 1)) (by positivity)
  filter_upwards [Filter.eventually_all.2 h1] with n hn x s
  have hi (j) : Integrable fun t ↦ ‖b.coord j (D n x s t)‖ * ‖T (b j)‖ :=
    integrable_of_continuous ((h.continuous n x s (b.coord j)).norm.mul continuous_const)
  calc ∫ t, ‖T (D n x s t)‖ ≤ ∫ t, ∑ j, ‖b.coord j (D n x s t)‖ * ‖T (b j)‖ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_finsetSum _ fun j _ ↦ hi j) (.of_forall fun t ↦ ?_)
        simp only [apply_eq_sum_coord T (D n x s t)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_smul_le _ _)
    _ = ∑ j, (∫ t, ‖b.coord j (D n x s t)‖) * ‖T (b j)‖ := by
        rw [integral_finsetSum _ fun j _ ↦ hi j]
        exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    _ ≤ ∑ j, ε / (C + 1) * ‖T (b j)‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hn j x s) (norm_nonneg _)
    _ = ε / (C + 1) * C := by rw [Finset.mul_sum]
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end Norm

end SphereKernel

namespace BurnsideRing

open _root_.TopComb.SphereKernel ContinuousBundle

universe u v

/-! ### Coordinates -/

section Coordinates

variable {U V W : FGModuleCat.{0} ℂ}

/-- The coordinate space of a finite-dimensional vector space. -/
abbrev CoordSpace (V : FGModuleCat.{0} ℂ) : Type := Fin (Module.finrank ℂ V) → ℂ

/-- The coordinates of a vector. -/
def coordEquiv (V : FGModuleCat.{0} ℂ) : V ≃ₗ[ℂ] CoordSpace V := (Module.finBasis ℂ V).equivFun

/-- The operator on the coordinate spaces given by a morphism of vector spaces. -/
def homOp (V W : FGModuleCat.{0} ℂ) : (V ⟶ W) →ₗ[ℂ] (CoordSpace V →L[ℂ] CoordSpace W) where
  toFun f := LinearMap.toContinuousLinearMap
    ((coordEquiv W).toLinearMap ∘ₗ f.hom.hom ∘ₗ (coordEquiv V).symm.toLinearMap)
  map_add' f g := by
    ext v
    exact congrFun (map_add (coordEquiv W) _ _) _
  map_smul' c f := by
    ext v
    exact congrFun (map_smul (coordEquiv W) _ _) _

theorem homOp_apply (f : V ⟶ W) (v : V) :
    homOp V W f (coordEquiv V v) = coordEquiv W (f.hom.hom v) :=
  congrArg (fun w ↦ coordEquiv W (f.hom.hom w)) ((coordEquiv V).symm_apply_apply v)

theorem homOp_comp (f : U ⟶ V) (g : V ⟶ W) : homOp U W (f ≫ g) = homOp V W g ∘L homOp U V f := by
  ext1 v
  obtain ⟨v, rfl⟩ := (coordEquiv U).surjective v
  rw [homOp_apply, ContinuousLinearMap.comp_apply, homOp_apply, homOp_apply]
  rfl

theorem homOp_id : homOp V V (𝟙 V) = .id ℂ _ := by
  ext1 v
  obtain ⟨v, rfl⟩ := (coordEquiv V).surjective v
  rw [homOp_apply]
  rfl

theorem homOp_injective : Function.Injective (homOp V W) := fun f g h ↦ by
  refine FGModuleCat.hom_ext (LinearMap.ext fun v ↦ (coordEquiv W).injective ?_)
  rw [← homOp_apply, ← homOp_apply, h]

end Coordinates

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

/-- An endomorphism of a bundle which is injective on the fibre over `x` has a nonzero determinant
at `x`. -/
theorem endDet_ne_zero_of_injective {F : ContinuousBundle G X} (u : F ⟶ F) (x : X)
    (h : ∀ w, homOp _ _ (idemFun F x) w = w → homOp _ _ (ambientFun u x) w = 0 → w = 0) :
    endDet u x ≠ 0 := by
  intro h0
  let m : F.ambient.V ⟶ F.ambient.V := ambientFun u x + (𝟙 _ - idemFun F x)
  have hm : fibreMap (extendEnd u) x = m := by
    let y := ActionCategory.objEquiv G X x
    have h1 : idemFun F x = F.proj.app y ≫ F.incl.app y := by
      change F.proj.app y ≫ 𝟙 _ ≫ F.incl.app y = _
      rw [Category.id_comp]
    simp only [m, h1]
    rfl
  have h2 : LinearMap.det m.hom.hom = 0 := by
    rw [← LinearMap.det_toMatrix (Module.finBasis ℂ F.ambient.V), ← hm]
    exact h0
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h2).ne'
  have h3 : homOp _ _ m (coordEquiv _ v) = 0 := by
    rw [homOp_apply, LinearMap.mem_ker.1 hv, map_zero]
  have h4 : homOp _ _ (m ≫ idemFun F x) (coordEquiv _ v) = 0 := by
    rw [homOp_comp, ContinuousLinearMap.comp_apply, h3, map_zero]
  have h5 : m ≫ idemFun F x = ambientFun u x := by
    simp only [m]
    rw [Preadditive.add_comp, ambientFun_comp_idemFun, Preadditive.sub_comp, idemFun_idem,
      Category.id_comp, sub_self, add_zero]
  rw [h5] at h4
  have h6 : homOp _ _ (idemFun F x) (coordEquiv _ v) = coordEquiv _ v := by
    simp only [m] at h3
    rw [map_add, map_sub, homOp_id, _root_.add_apply, h4, zero_add,
      _root_.sub_apply] at h3
    exact (sub_eq_zero.1 h3).symm
  exact hv0 ((coordEquiv _).injective ((h _ h6 h4).trans (map_zero _).symm))

/-! ### Uniqueness -/

section Unique

variable {E : ContinuousBundle G (SphereProd G X)} {F F' : ContinuousBundle G X}

/-- The integral of the composites `F_x → E_(x, s) → F'_x` for two index presentations. -/
def compareFun (D : IndexMaps E F) (D' : IndexMaps E F') (x : X) :
    F.ambient.V ⟶ F'.ambient.V :=
  fibreIntegral fun s ↦ D.incl x s ≫ D'.retr x s

theorem continuous_compare (D : IndexMaps E F) (D' : IndexMaps E F') :
    MatrixContinuous fun p : X × Param ↦ D.incl p.1 p.2 ≫ D'.retr p.1 p.2 :=
  D.continuous_incl.comp D'.continuous_retr

theorem continuous_compare_fibre (D : IndexMaps E F) (D' : IndexMaps E F') (x : X) :
    MatrixContinuous fun s ↦ D.incl x s ≫ D'.retr x s :=
  (continuous_compare D D').pull (h := fun s ↦ (x, s)) (by fun_prop)

theorem compareFun_naturality (D : IndexMaps E F) (D' : IndexMaps E F') (g : G) (x : X) :
    actionHom F.ambient g ≫ compareFun D D' (g • x) =
      compareFun D D' x ≫ actionHom F'.ambient g := by
  have h1 := map_fibreIntegral (continuous_compare_fibre D D' (g • x))
    (Linear.leftComp ℂ F'.ambient.V (actionHom F.ambient g))
  have h2 := map_fibreIntegral (continuous_compare_fibre D D' x)
    (Linear.rightComp ℂ F.ambient.V (actionHom F'.ambient g))
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1
  funext s
  change actionHom F.ambient g ≫ D.incl (g • x) s ≫ D'.retr (g • x) s =
    (D.incl x s ≫ D'.retr x s) ≫ actionHom F'.ambient g
  rw [← Category.assoc, D.smul_incl, Category.assoc, D'.smul_retr, Category.assoc]

/-- The integral of the composites `F_x → E_(x, s) → F'_x` as a morphism of bundles. -/
def compareHom (D : IndexMaps E F) (D' : IndexMaps E F') : F ⟶ F' :=
  homOfAmbientFun (compareFun D D') (compareFun_naturality D D')
    (matrixContinuous_fibreIntegral (continuous_compare D D'))

theorem ambientFun_compareHom (D : IndexMaps E F) (D' : IndexMaps E F') (x : X) :
    ambientFun (compareHom D D') x = compareFun D D' x := by
  refine ambientFun_homOfAmbientFun _ _ _ (fun x ↦ ?_) (fun x ↦ ?_) x
  · refine (map_fibreIntegral (continuous_compare_fibre D D' x)
      (Linear.leftComp ℂ F'.ambient.V (idemFun F x))).trans (congrArg fibreIntegral ?_)
    funext s
    change idemFun F x ≫ D.incl x s ≫ D'.retr x s = _
    rw [← Category.assoc, D.idem_incl]
  · refine (map_fibreIntegral (continuous_compare_fibre D D' x)
      (Linear.rightComp ℂ F.ambient.V (idemFun F' x))).trans (congrArg fibreIntegral ?_)
    funext s
    change (D.incl x s ≫ D'.retr x s) ≫ idemFun F' x = _
    rw [Category.assoc, D'.retr_idem]

theorem homOp_compareFun_apply (D : IndexMaps E F) (D' : IndexMaps E F') (x : X)
    (w : CoordSpace F.ambient.V) : homOp _ _ (compareFun D D' x) w =
      ∫ s, homOp _ _ (D'.retr x s) (homOp _ _ (D.incl x s) w) := by
  have h1 := linear_fibreIntegral (continuous_compare_fibre D D' x) (homOp _ _)
  have h2 := continuous_linear_comp (continuous_compare_fibre D D' x) (homOp _ _)
  rw [compareFun, h1, ContinuousLinearMap.integral_apply (integrable_of_continuous h2)]
  simp only [homOp_comp]
  rfl

/-- The composite of the comparison morphisms is injective on the fibres if the kernels are close
to each other. -/
theorem endDet_compareHom_ne_zero (D : IndexDatum E F) (D' : IndexDatum E F') (x : X) {B δ : ℝ}
    (hδ0 : 0 ≤ δ) (hB : ∀ s, ∫ t, ‖homOp _ _ (D.kernelFun x s t)‖ ≤ B)
    (hδ : ∀ s, ∫ t, ‖homOp _ _ (D.kernelFun x s t - D'.kernelFun x s t)‖ ≤ δ) (hBδ : B * δ < 1) :
    endDet (compareHom D.toIndexMaps D'.toIndexMaps ≫ compareHom D'.toIndexMaps D.toIndexMaps) x
      ≠ 0 := by
  refine endDet_ne_zero_of_injective _ x fun w hw h0 ↦ ?_
  have c {V W : FGModuleCat.{0} ℂ} {f : X → Param → (V ⟶ W)}
      (hf : MatrixContinuous fun p : X × Param ↦ f p.1 p.2) :
      Continuous fun s ↦ homOp _ _ (f x s) :=
    continuous_linear_comp (hf.pull (h := fun s ↦ (x, s)) (by fun_prop)) (homOp _ _)
  refine eq_zero_of_integral_pairs (c D.continuous_incl) (c D.continuous_retr)
    (c D'.continuous_incl) (c D'.continuous_retr) ?_ ?_ hδ0
    (fun s ↦ ?_) (fun s ↦ ?_) hBδ
  · rw [← homOp_compareFun_apply, compareFun, D.integral_eq, hw]
  · rw [← homOp_compareFun_apply, ← homOp_compareFun_apply, ← ContinuousLinearMap.comp_apply,
      ← homOp_comp, ← ambientFun_compareHom, ← ambientFun_compareHom, ← ambientFun_comp_apply]
    exact h0
  · simp only [← homOp_comp]
    exact hB s
  · simp only [← homOp_comp, ← map_sub]
    exact hδ s

theorem exists_bound_kernelFun [CompactSpace X] {F : ℕ → ContinuousBundle G X}
    {D : ∀ n, IndexDatum E (F n)} (hD : KernelNull (indexDefect D)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in Filter.atTop, ∀ x s,
      ∫ t, ‖homOp _ _ ((D n).kernelFun x s t)‖ ≤ B := by
  have hm := continuous_linear_comp (IndexMaps.continuous_modelFun E) (homOp _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  refine ⟨1 + 2 * |C|, by positivity, ?_⟩
  filter_upwards [hD.norm (homOp _ _) one_pos] with n hn x s
  have i1 : Integrable fun t ↦ ‖homOp _ _ (indexDefect D n x s t)‖ :=
    integrable_of_continuous (continuous_linear_comp (hD.continuous n x s) (homOp _ _)).norm
  have i2 : Integrable fun t ↦ ‖kernel n s t‖ * |C| :=
    integrable_of_continuous ((continuous_kernel_right n s).norm.mul continuous_const)
  calc ∫ t, ‖homOp _ _ ((D n).kernelFun x s t)‖
      ≤ ∫ t, (‖homOp _ _ (indexDefect D n x s t)‖ + ‖kernel n s t‖ * |C|) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (i1.add i2)
          (.of_forall fun t ↦ ?_)
        have h1 : (D n).kernelFun x s t =
            indexDefect D n x s t + kernel n s t • IndexMaps.modelFun E x s t := by
          rw [indexDefect, sub_add_cancel]
        change ‖homOp _ _ ((D n).kernelFun x s t)‖ ≤ _
        rw [h1, map_add, map_smul]
        refine (norm_add_le _ _).trans (add_le_add le_rfl
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans ?_))
        gcongr
        exact (hC (x, s, t) (Set.mem_univ _)).trans (le_abs_self C)
    _ = (∫ t, ‖homOp _ _ (indexDefect D n x s t)‖) + (∫ t, ‖kernel n s t‖) * |C| := by
        rw [integral_add i1 i2, integral_mul_const]
    _ ≤ 1 + 2 * |C| := by
        gcongr
        · exact hn x s
        · exact integral_norm_kernel_le n s

/-- **Uniqueness of index sequences.** The bundles of two index sequences of the same bundle are
isomorphic for large `n`. -/
theorem IsIndex.eventually_nonempty_iso [CompactSpace X] {F F' : ℕ → ContinuousBundle G X}
    (h : IsIndex E F) (h' : IsIndex E F') : ∀ᶠ n in Filter.atTop, Nonempty (F n ≅ F' n) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨B, hB0, hB⟩ := exists_bound_kernelFun hD
  obtain ⟨B', hB0', hB'⟩ := exists_bound_kernelFun hD'
  have h1 : KernelNull fun n x s t ↦ (D n).kernelFun x s t - (D' n).kernelFun x s t :=
    (hD.add hD'.neg).congr fun n x s t ↦ by
      rw [indexDefect, indexDefect]
      abel
  have hδ : (0 : ℝ) < 1 / (B + B' + 1) := by positivity
  filter_upwards [hB, hB', h1.norm (homOp _ _) hδ] with n h2 h3 h4
  have h5 : B * (1 / (B + B' + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have h6 : B' * (1 / (B + B' + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have := isIso_of_endDet_comp (compareHom (D n).toIndexMaps (D' n).toIndexMaps)
    (compareHom (D' n).toIndexMaps (D n).toIndexMaps)
    (fun x ↦ endDet_compareHom_ne_zero (D n) (D' n) x hδ.le (h2 x) (h4 x) h5)
    (fun x ↦ endDet_compareHom_ne_zero (D' n) (D n) x hδ.le (h3 x) (fun s ↦ by
      refine le_trans (le_of_eq ?_) (h4 x s)
      congr 1
      funext t
      rw [← norm_neg, ← map_neg, neg_sub]) h6)
  exact ⟨asIso (compareHom (D n).toIndexMaps (D' n).toIndexMaps)⟩

end Unique

end BurnsideRing

end TopComb
