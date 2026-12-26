module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TopComb.OddFunctionTubes.CompactInverse
public import TopComb.OddFunctionTubes.TubeModel

/-!
# The graph of an involution and its normal tube

Let `J` be a smooth involution of the Euclidean space `X`. The embedding `θ(x) = (x, J x)` of `X` in
the Euclidean space `X × X` is equivariant for the swap `σ` of the two factors. The normal addition
of the graph is the map `N(x, w) = (x - A_xᵗ w, J x + w)`, where `A_x = dJ_x`. Its inverse near a
compact set gives an equivariant retraction `R` of a neighbourhood in `X × X` to the graph whose
derivatives at the points of the graph are orthogonal projections.

* `TopComb.OddFunctionTubes.IsOddTransverse`: odd functions with nondegenerate critical points in
  the direction of the normal bundle of the fixed set;
* `TopComb.OddFunctionTubes.exists_tubeModel`: an odd function of this kind is the restriction to
  the graph of the function of a `TopComb.OddFunctionTubes.TubeModel`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff InnerProductSpace

namespace TopComb.OddFunctionTubes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- The critical points of `f` on the fixed set of `J`. -/
def fixedCritical (J : X → X) (f : X → ℝ) : Set X := {x | J x = x ∧ fderiv ℝ f x = 0}

/-- **Odd functions, transverse on the fixed set.** The function `f` is smooth with `f ∘ J = -f`,
and at the critical points `x` of `f` on the fixed set of `J` the Hessian of `f` is not degenerate
on the `(-1)`-eigenspace of `dJ_x`: a vector in the kernel of the Hessian is fixed by `dJ_x`. -/
structure IsOddTransverse (J : X → X) (f : X → ℝ) : Prop where
  contDiff_invol : ContDiff ℝ ∞ J
  invol : ∀ x, J (J x) = x
  contDiff : ContDiff ℝ ∞ f
  odd : ∀ x, f (J x) = -f x
  transverse : ∀ x, J x = x → fderiv ℝ f x = 0 → ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 →
    fderiv ℝ J x v = v

/-! ### The graph -/

variable (X) in
/-- The swap of the two factors of `X × X`. -/
def swapL : WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X) :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ X X).trans
    (ContinuousLinearEquiv.prodComm ℝ X X)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm : WithLp 2 (X × X) →L[ℝ] WithLp 2 (X × X))

omit [FiniteDimensional ℝ X] in
theorem swapL_toLp (a b : X) : swapL X (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (b, a) := rfl

/-- The embedding `x ↦ (x, J x)`. -/
def graphMap (J : X → X) (x : X) : WithLp 2 (X × X) := WithLp.toLp 2 (x, J x)

omit [FiniteDimensional ℝ X] in
theorem contDiff_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → X}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => WithLp.toLp 2 (a x, b x) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff.comp (ha.prodMk hb)

omit [FiniteDimensional ℝ X] in
theorem hasFDerivAt_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → X}
    {a' b' : E →L[ℝ] X} {x : E} (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun x => WithLp.toLp 2 (a x, b x))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm : X × X →L[ℝ] WithLp 2 (X × X)).comp
        (a'.prod b')) x :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.hasFDerivAt.comp x (ha.prodMk hb)

omit [FiniteDimensional ℝ X] in
theorem contDiff_graphMap {J : X → X} (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (graphMap J) :=
  contDiff_toLp contDiff_id hJ

omit [FiniteDimensional ℝ X] in
theorem fderiv_graphMap {J : X → X} (hJ : ContDiff ℝ ∞ J) (x a : X) :
    fderiv ℝ (graphMap J) x a = WithLp.toLp 2 (a, fderiv ℝ J x a) := by
  have h1 : HasFDerivAt (graphMap J) _ x :=
    hasFDerivAt_toLp (hasFDerivAt_id x) (hJ.differentiable (by simp) x).hasFDerivAt
  rw [h1.fderiv]
  rfl

/-! ### The normal addition -/

/-- The transpose of `A` applied to `w`. -/
def transposeApply (A : X →L[ℝ] X) (w : X) : X := sharp X ((innerSL ℝ w).comp A)

theorem inner_transposeApply (A : X →L[ℝ] X) (w a : X) :
    ⟪transposeApply A w, a⟫_ℝ = ⟪w, A a⟫_ℝ := inner_sharp _ _

theorem transposeApply_zero (A : X →L[ℝ] X) : transposeApply A 0 = 0 :=
  ext_inner_right ℝ fun a => by rw [inner_transposeApply, inner_zero_left, inner_zero_left]

theorem hasFDerivAt_transposeApply {A : X → X →L[ℝ] X} {x : X} (hA : DifferentiableAt ℝ A x) :
    ∃ L : X × X →L[ℝ] X, HasFDerivAt (fun p : X × X => transposeApply (A p.1) p.2) L (x, 0) ∧
      ∀ a, L a = transposeApply (A x) a.2 := by
  have h1 : HasFDerivAt (fun p : X × X => A p.1) ((fderiv ℝ A x).comp (.fst ℝ X X)) (x, 0) :=
    HasFDerivAt.comp (x, (0 : X)) (g := A) hA.hasFDerivAt hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : X × X => (innerSL ℝ p.2 : X →L[ℝ] ℝ))
      ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).comp (.snd ℝ X X)) (x, 0) :=
    (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).hasFDerivAt.comp (x, (0 : X)) hasFDerivAt_snd
  refine ⟨_, (sharp X).hasFDerivAt.comp _ (h2.clm_comp h1), fun a => ?_⟩
  refine congrArg (sharp X) (ContinuousLinearMap.ext fun b => ?_)
  simp

/-- The normal addition `(x, w) ↦ (x - A_xᵗ w, J x + w)` of the graph of `J`. -/
def normalAdd (J : X → X) (p : X × X) : WithLp 2 (X × X) :=
  WithLp.toLp 2 (p.1 - transposeApply (fderiv ℝ J p.1) p.2, J p.1 + p.2)

theorem normalAdd_zero (J : X → X) (x : X) : normalAdd J (x, 0) = graphMap J x := by
  rw [normalAdd, transposeApply_zero, sub_zero, add_zero]
  rfl

theorem contDiff_normalAdd {J : X → X} (hJ : ContDiff ℝ ∞ J) : ContDiff ℝ ∞ (normalAdd J) :=
  contDiff_toLp (contDiff_fst.sub ((sharp X).contDiff.comp
    (((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).contDiff.comp contDiff_snd).clm_comp
      ((hJ.fderiv_right (by simp)).comp contDiff_fst)))) ((hJ.comp contDiff_fst).add contDiff_snd)

theorem fderiv_normalAdd {J : X → X} (hJ : ContDiff ℝ ∞ J) (x : X) (a : X × X) :
    fderiv ℝ (normalAdd J) (x, 0) a =
      WithLp.toLp 2 (a.1 - transposeApply (fderiv ℝ J x) a.2, fderiv ℝ J x a.1 + a.2) := by
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_transposeApply (A := fderiv ℝ J) (x := x)
    ((hJ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
  have h1 : HasFDerivAt (fun p : X × X => J p.1) ((fderiv ℝ J x).comp (.fst ℝ X X)) (x, 0) :=
    HasFDerivAt.comp (x, (0 : X)) (g := J) (hJ.differentiable (by simp) x).hasFDerivAt
      hasFDerivAt_fst
  have h2 : HasFDerivAt (normalAdd J) _ (x, 0) :=
    hasFDerivAt_toLp (hasFDerivAt_fst.sub hL) (h1.add hasFDerivAt_snd)
  rw [h2.fderiv, ← hL']
  rfl

theorem eq_zero_of_fderiv_normalAdd {J : X → X} (hJ : ContDiff ℝ ∞ J) {x : X} {p : X × X}
    (hab : fderiv ℝ (normalAdd J) (x, 0) p = 0) : p = 0 := by
  obtain ⟨a, b⟩ := p
  rw [fderiv_normalAdd hJ] at hab
  have h4 : a - transposeApply (fderiv ℝ J x) b = 0 :=
    congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).1) hab
  have h5 : fderiv ℝ J x a + b = 0 :=
    congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).2) hab
  have h6 : ⟪a, a⟫_ℝ + ⟪b, b⟫_ℝ = 0 := by
    have h7 := inner_transposeApply (fderiv ℝ J x) b a
    rw [← sub_eq_zero.1 h4, eq_neg_of_add_eq_zero_left h5, inner_neg_right] at h7
    linarith
  have h8 := real_inner_self_nonneg (x := a)
  have h9 := real_inner_self_nonneg (x := b)
  exact Prod.ext (inner_self_eq_zero.1 (le_antisymm (by linarith) h8))
    (inner_self_eq_zero.1 (le_antisymm (by linarith) h9))

theorem exists_fderiv_normalAdd_eq {J : X → X} (hJ : ContDiff ℝ ∞ J) (x : X)
    (v : WithLp 2 (X × X)) : ∃ a, fderiv ℝ (normalAdd J) (x, 0) a = v :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (normalAdd J) (x, 0) : X × X →ₗ[ℝ] WithLp 2 (X × X)))
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toLinearEquiv.finrank_eq.symm).1
    ((injective_iff_map_eq_zero _).2 fun _ ha => eq_zero_of_fderiv_normalAdd hJ ha) v

/-- The normal addition splits the scalar product at the points of the graph. -/
theorem inner_fderiv_graphMap {J : X → X} (hJ : ContDiff ℝ ∞ J) (x a : X) (b : X × X) :
    ⟪fderiv ℝ (graphMap J) x a, fderiv ℝ (normalAdd J) (x, 0) b⟫_ℝ =
      ⟪a, b.1⟫_ℝ + ⟪fderiv ℝ J x a, fderiv ℝ J x b.1⟫_ℝ := by
  rw [fderiv_graphMap hJ, fderiv_normalAdd hJ, WithLp.prod_inner_apply]
  change ⟪a, b.1 - transposeApply (fderiv ℝ J x) b.2⟫_ℝ +
    ⟪fderiv ℝ J x a, fderiv ℝ J x b.1 + b.2⟫_ℝ = _
  have h1 : ⟪a, transposeApply (fderiv ℝ J x) b.2⟫_ℝ = ⟪fderiv ℝ J x a, b.2⟫_ℝ := by
    rw [← real_inner_comm, inner_transposeApply, real_inner_comm]
  rw [inner_sub_right, inner_add_right, h1]
  ring

omit [FiniteDimensional ℝ X] in
theorem fderiv_invol_apply {J : X → X} (hJ : ContDiff ℝ ∞ J) (hJJ : ∀ x, J (J x) = x) (x a : X) :
    fderiv ℝ J (J x) (fderiv ℝ J x a) = a := by
  have h1 := (hJ.differentiable (by simp) (J x)).hasFDerivAt.comp x
    (hJ.differentiable (by simp) x).hasFDerivAt
  exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq
    (.of_forall hJJ))) a

/-- The normal addition is equivariant. -/
theorem swapL_normalAdd {J : X → X} (hJ : ContDiff ℝ ∞ J) (hJJ : ∀ x, J (J x) = x) (p : X × X) :
    swapL X (normalAdd J p) = normalAdd J (J p.1, -transposeApply (fderiv ℝ J p.1) p.2) := by
  rw [normalAdd, normalAdd, swapL_toLp, hJJ]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (sub_eq_add_neg _ _))
  refine ext_inner_right ℝ fun a => ?_
  rw [inner_sub_left, inner_transposeApply, inner_neg_left, inner_transposeApply,
    inner_add_left]
  have := fderiv_invol_apply hJ hJJ (J p.1) a
  rw [hJJ] at this
  rw [this, sub_neg_eq_add]

/-! ### The model of an odd function -/

/-- **The model of an odd function on the graph of the involution.** -/
theorem exists_tubeModel {J : X → X} {f : X → ℝ} (h : IsOddTransverse J f)
    (hY : IsCompact (fixedCritical J f)) :
    ∃ (R : WithLp 2 (X × X) → WithLp 2 (X × X)) (g : WithLp 2 (X × X) → ℝ),
      TubeModel (swapL X) R g (graphMap J '' fixedCritical J f) ∧
      (∀ v, R v = v → v ∈ range (graphMap J)) ∧
      ∀ y ∈ fixedCritical J f, ∀ᶠ x in 𝓝 y, R (graphMap J x) = graphMap J x ∧
        g (graphMap J x) = f x := by
  have hJ := h.contDiff_invol
  have hJJ := h.invol
  have hθi : Function.Injective (graphMap J) := fun a b hab =>
    congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).1) hab
  have hθ := contDiff_graphMap hJ
  obtain ⟨Φ, h1, h2, h3⟩ := exists_openPartialHomeomorph_nhds_compact (contDiff_normalAdd hJ)
    (hY.image (f := fun x : X => (x, (0 : X))) (by fun_prop))
    (by
      rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ hx
      rw [normalAdd_zero, normalAdd_zero] at hx
      rw [hθi hx])
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).toLinearEquiv.finrank_eq.symm (by
      rintro _ ⟨x, -, rfl⟩ ⟨a, b⟩ hab
      exact eq_zero_of_fderiv_normalAdd hJ hab)
  let r : WithLp 2 (X × X) → X := fun v => (Φ.symm v).1
  let R : WithLp 2 (X × X) → WithLp 2 (X × X) := fun v => graphMap J (r v)
  have hs : ∀ y ∈ fixedCritical J f, (y, (0 : X)) ∈ Φ.source := fun y hy => h1 ⟨y, hy, rfl⟩
  have hΦ0 : ∀ x, Φ (x, 0) = graphMap J x := fun x => (h2 _).trans (normalAdd_zero J x)
  have ht : ∀ y ∈ fixedCritical J f, graphMap J y ∈ Φ.target := fun y hy =>
    hΦ0 y ▸ Φ.map_source (hs y hy)
  -- germs at the points of the graph
  have hθc : ∀ y, Tendsto (graphMap J) (𝓝 y) (𝓝 (graphMap J y)) := fun y => hθ.continuous.tendsto y
  have hc : ∀ y ∈ fixedCritical J f, Tendsto Φ.symm (𝓝 (graphMap J y)) (𝓝 (y, 0)) := fun y hy => by
    have h4 := (Φ.symm.continuousAt (ht y hy)).tendsto
    have h5 : Φ.symm (graphMap J y) = (y, 0) := by rw [← hΦ0, Φ.left_inv (hs y hy)]
    rwa [h5] at h4
  have hrc : ∀ y ∈ fixedCritical J f, Tendsto r (𝓝 (graphMap J y)) (𝓝 y) := fun y hy =>
    (continuous_fst.tendsto (y, (0 : X))).comp (hc y hy)
  have htn : ∀ y ∈ fixedCritical J f, ∀ᶠ v in 𝓝 (graphMap J y), v ∈ Φ.target := fun y hy =>
    Φ.open_target.mem_nhds (ht y hy)
  have hrs : ∀ v ∈ Φ.target, ContDiffAt ℝ ∞ r v := fun v hv => contDiffAt_fst.comp v (h3 v hv)
  have hrθ : ∀ y ∈ fixedCritical J f, ∀ᶠ x in 𝓝 y, r (graphMap J x) = x := fun y hy => by
    have h4 : Tendsto (fun x : X => (x, (0 : X))) (𝓝 y) (𝓝 (y, 0)) :=
      Continuous.tendsto (by fun_prop) y
    filter_upwards [h4.eventually (Φ.open_source.mem_nhds (hs y hy))] with x hx
    change (Φ.symm (graphMap J x)).1 = x
    rw [← hΦ0, Φ.left_inv hx]
  have hrσ : ∀ y ∈ fixedCritical J f, ∀ᶠ v in 𝓝 (graphMap J y), r (swapL X v) = J (r v) :=
      fun y hy => by
    have h4 : Tendsto (fun p : X × X => (J p.1, -transposeApply (fderiv ℝ J p.1) p.2))
        (𝓝 (y, 0)) (𝓝 (y, 0)) := by
      have h5 : ContDiff ℝ ∞ fun p : X × X => (J p.1, -transposeApply (fderiv ℝ J p.1) p.2) :=
        (hJ.comp contDiff_fst).prodMk ((sharp X).contDiff.comp
          (((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).contDiff.comp contDiff_snd).clm_comp
            ((hJ.fderiv_right (by simp)).comp contDiff_fst))).neg
      have h6 := h5.continuous.tendsto (y, 0)
      rwa [hy.1, transposeApply_zero, neg_zero] at h6
    filter_upwards [(h4.comp (hc y hy)).eventually (Φ.open_source.mem_nhds (hs y hy)),
      htn y hy] with v h5 h6
    have h7 : swapL X v = Φ (J (Φ.symm v).1, -transposeApply (fderiv ℝ J (Φ.symm v).1)
        (Φ.symm v).2) := by
      conv_lhs => rw [← Φ.right_inv h6, h2, swapL_normalAdd hJ hJJ, ← h2]
    change (Φ.symm (swapL X v)).1 = _
    rw [h7]
    exact congrArg Prod.fst (Φ.left_inv h5)
  -- the function
  obtain ⟨k, hk, hkr⟩ := exists_contDiff_eq_near_compact (h := f ∘ r)
    (hY.image hθ.continuous) Φ.open_target (by rintro _ ⟨y, hy, rfl⟩; exact ht y hy)
    fun v hv => h.contDiff.contDiffAt.comp v (hrs v hv)
  let g : WithLp 2 (X × X) → ℝ := fun v => (1 / 2 : ℝ) * (k v - k (swapL X v))
  have hσσ : ∀ v, swapL X (swapL X v) = v := fun v => rfl
  have hσθ : ∀ y ∈ fixedCritical J f, swapL X (graphMap J y) = graphMap J y := fun y hy => by
    rw [graphMap, swapL_toLp, hy.1]
  have hσc : ∀ y ∈ fixedCritical J f,
      Tendsto (swapL X) (𝓝 (graphMap J y)) (𝓝 (graphMap J y)) := fun y hy => by
    have := (swapL X).continuous.tendsto (graphMap J y)
    rwa [hσθ y hy] at this
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hk.sub (hk.comp (swapL X).contDiff))
  have hgr : ∀ y ∈ fixedCritical J f, ∀ᶠ v in 𝓝 (graphMap J y), g v = f (r v) := fun y hy => by
    filter_upwards [hkr _ ⟨y, hy, rfl⟩, (hσc y hy).eventually (hkr _ ⟨y, hy, rfl⟩), hrσ y hy] with
      v h4 h5 h6
    change (1 / 2 : ℝ) * (k v - k (swapL X v)) = _
    rw [h4, h5, Function.comp_apply, Function.comp_apply, h6, h.odd]
    ring
  have hgθ : ∀ y ∈ fixedCritical J f, ∀ᶠ x in 𝓝 y, g (graphMap J x) = f x := fun y hy => by
    filter_upwards [(hθc y).eventually (hgr y hy), hrθ y hy] with x h4 h5
    rw [h4, h5]
  -- the derivatives
  have hdg : ∀ y ∈ fixedCritical J f, ∀ᶠ v in 𝓝 (graphMap J y), fderiv ℝ f (r v) = 0 →
      fderiv ℝ g v = 0 := fun y hy => by
    filter_upwards [(hgr y hy).eventually_nhds, htn y hy] with v h4 h5 h6
    have h7 := (h.contDiff.differentiable (by simp) (r v)).hasFDerivAt.comp v
      ((hrs v h5).differentiableAt (by simp)).hasFDerivAt
    rw [(h7.congr_of_eventuallyEq h4).fderiv, h6, ContinuousLinearMap.zero_comp]
  have hdf : ∀ y ∈ fixedCritical J f, ∀ᶠ x in 𝓝 y, ∀ a, fderiv ℝ f x a =
      fderiv ℝ g (graphMap J x) (fderiv ℝ (graphMap J) x a) := fun y hy => by
    filter_upwards [(hgθ y hy).eventually_nhds] with x h4 a
    have h7 := (hg.differentiable (by simp) (graphMap J x)).hasFDerivAt.comp x
      (hθ.differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun ((h.contDiff.differentiable (by simp) x).hasFDerivAt.unique
      (h7.congr_of_eventuallyEq (h4.mono fun _ hz => hz.symm))) a
  have hdg0 : ∀ y ∈ fixedCritical J f, fderiv ℝ g (graphMap J y) = 0 := fun y hy =>
    (hdg y hy).self_of_nhds (by rw [(hrθ y hy).self_of_nhds, hy.2])
  have hdR : ∀ y ∈ fixedCritical J f, ∀ᶠ x in 𝓝 y, ∀ a : X × X,
      fderiv ℝ R (graphMap J x) (fderiv ℝ (normalAdd J) (x, 0) a) = fderiv ℝ (graphMap J) x a.1 :=
      fun y hy => by
    have h4 : Tendsto (fun x : X => (x, (0 : X))) (𝓝 y) (𝓝 (y, 0)) :=
      Continuous.tendsto (by fun_prop) y
    filter_upwards [h4.eventually (Φ.open_source.mem_nhds (hs y hy))] with x hx a
    have h5 : ContDiffAt ℝ ∞ R (normalAdd J (x, 0)) := by
      rw [← h2]
      exact hθ.contDiffAt.comp _ (hrs _ (Φ.map_source hx))
    have h6 := (h5.differentiableAt (by simp)).hasFDerivAt.comp (x, 0)
      ((contDiff_normalAdd hJ).differentiable (by simp) (x, 0)).hasFDerivAt
    have h7 : HasFDerivAt (fun p : X × X => graphMap J p.1)
        ((fderiv ℝ (graphMap J) x).comp (.fst ℝ X X)) (x, 0) :=
      HasFDerivAt.comp (x, (0 : X)) (g := graphMap J) (hθ.differentiable (by simp) x).hasFDerivAt
        hasFDerivAt_fst
    have h8 : R ∘ normalAdd J =ᶠ[𝓝 (x, 0)] fun p => graphMap J p.1 := by
      filter_upwards [Φ.open_source.mem_nhds hx] with p hp
      change graphMap J (Φ.symm (normalAdd J p)).1 = _
      rw [← h2, Φ.left_inv hp]
    rw [normalAdd_zero] at h6
    exact DFunLike.congr_fun (h6.unique (h7.congr_of_eventuallyEq h8)) a
  have hN := exists_fderiv_normalAdd_eq hJ
  refine ⟨R, g, ⟨hσσ, ?_, hY.image hθ.continuous, ?_, ?_, ?_, ?_, hg, ?_, ?_, ?_, ?_⟩,
    fun v hv => ⟨r v, hv⟩, fun y hy => ?_⟩
  · intro a b
    exact add_comm _ _
  · rintro _ ⟨y, hy, rfl⟩
    exact (htn y hy).mono fun v hv => hθ.contDiffAt.comp v (hrs v hv)
  · rintro _ ⟨y, hy, rfl⟩
    exact ((hrc y hy).eventually (hrθ y hy)).mono fun v hv => congrArg (graphMap J) hv
  · rintro _ ⟨y, hy, rfl⟩
    refine (hrσ y hy).mono fun v hv => ?_
    change graphMap J (r (swapL X v)) = swapL X (graphMap J (r v))
    rw [hv, graphMap, graphMap, swapL_toLp, hJJ]
  · rintro _ ⟨y, hy, rfl⟩
    filter_upwards [(hrc y hy).eventually (hdR y hy)] with v h4 h5 a b
    have h5' : graphMap J (r v) = v := h5
    rw [h5'] at h4
    obtain ⟨a, rfl⟩ := hN (r v) a
    obtain ⟨b, rfl⟩ := hN (r v) b
    have h6 := inner_fderiv_graphMap hJ (r v) a.1 b
    have h7 := inner_fderiv_graphMap hJ (r v) b.1 a
    rw [real_inner_comm a.1, real_inner_comm (fderiv ℝ J (r v) a.1)] at h7
    rw [h4, h4, h6, ← h7]
    exact real_inner_comm _ _
  · intro v
    change (1 / 2 : ℝ) * (k (swapL X v) - k (swapL X (swapL X v))) = -((1 / 2 : ℝ) * _)
    rw [hσσ]
    ring
  · rintro _ ⟨y, hy, rfl⟩
    filter_upwards [(hrc y hy).eventually (hgθ y hy), hgr y hy] with v h4 h5
    exact h4.trans h5.symm
  · rintro _ ⟨y, hy, rfl⟩
    filter_upwards [(hrc y hy).eventually (hrθ y hy), (hrc y hy).eventually (hdf y hy),
      hdg y hy] with v h4 h5 h6
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := (hrθ x hx).self_of_nhds
      exact ⟨congrArg (graphMap J) this, hσθ x hx, hdg0 x hx⟩
    · rintro ⟨h7, h8, h9⟩
      have h7' : graphMap J (r v) = v := h7
      refine ⟨r v, ⟨?_, ContinuousLinearMap.ext fun a => ?_⟩, h7⟩
      · rw [← h7'] at h8
        exact congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).1) h8
      · rw [h5, h7', h9]
        rfl
  · rintro _ ⟨y, hy, rfl⟩ a h4 h5 h6
    obtain ⟨b, rfl⟩ := hN y a
    rw [(hdR y hy).self_of_nhds, fderiv_graphMap hJ] at h4
    rw [← h4] at h5 h6 ⊢
    have h7 : fderiv ℝ J y b.1 = -b.1 :=
      congrArg (fun v : WithLp 2 (X × X) => (WithLp.ofLp v).1) h5
    have h8 : fderiv ℝ (fderiv ℝ f) y b.1 = 0 := by
      have h11 := ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)
        (graphMap J y)).hasFDerivAt.comp y (hθ.differentiable (by simp) y).hasFDerivAt
      have h12 := ((hθ.fderiv_right (m := 1) (by simp)).differentiable (by simp) y).hasFDerivAt
      have h13 := (h11.clm_comp h12).congr_of_eventuallyEq (f₁ := fderiv ℝ f)
        ((hdf y hy).mono fun x hx => ContinuousLinearMap.ext hx)
      rw [h13.fderiv]
      refine ContinuousLinearMap.ext fun c => ?_
      have h14 : fderiv ℝ (fderiv ℝ g) (graphMap J y) (fderiv ℝ (graphMap J) y b.1) = 0 := by
        rw [fderiv_graphMap hJ, h6]
      simp [hdg0 y hy, h14]
    have h9 := h.transverse y hy.1 hy.2 b.1 h8
    rw [h7] at h9
    have h10 : b.1 = 0 := eq_zero_of_eq_neg h9.symm
    rw [h10, map_zero]
    rfl
  · filter_upwards [hrθ y hy, hgθ y hy] with x h4 h5
    exact ⟨congrArg (graphMap J) h4, h5⟩

end TopComb.OddFunctionTubes
