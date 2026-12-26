module

public import TauCeti.Analysis.Matrix.Polar.SpecialLinear
public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.VectorBundle.Contractible
public import TopComb.CW.SphereWedge
public import TopComb.KTheory.UnitaryHomotopySuspension
public import TopComb.SemifreeCorollaries.SphereRotations
public import TopComb.TransformationGroups.VectorBundle.OfVectorBundle

@[expose] public section

/-!
# Vector bundles over wedges of spheres of dimension six

* `TopComb.SemifreeCorollaries.exists_homotopy_family`: a continuous family over `S⁵` of
  automorphisms of `ℝᴺ`, `N ≥ 7`, is homotopic to a constant family;
* `TopComb.SemifreeCorollaries.IsTrivialAlong`: triviality of the pullback of a vector bundle along
  a map;
* `TopComb.SemifreeCorollaries.isTrivialAlong_sphereWedge`: a real vector bundle of rank at least
  seven is trivial along every map from a wedge of spheres of dimension six;
* `TopComb.SemifreeCorollaries.isTrivialAlong_of_homotopyEquiv`: a real vector bundle of rank at
  least seven over a paracompact Hausdorff space which has the homotopy type of such a wedge is
  trivial.
-/

noncomputable section

open Set Topology Function Module Bundle TauCeti TopologicalSpace CategoryTheory
open Metric (sphere)
open scoped unitInterval Matrix

namespace TopComb.SemifreeCorollaries

/-- The unit sphere of `ℝⁿ⁺¹`. -/
local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-! ### Families of automorphisms -/

/-- The automorphism of a matrix with nonzero determinant. -/
def detEquiv {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (h : A.det ≠ 0) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 h))

theorem detEquiv_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (h : A.det ≠ 0) (v : Fin N → ℝ) :
    detEquiv A h v = A *ᵥ v := rfl

theorem isContinuousFamily_detEquiv {N : ℕ} {X : Type} [TopologicalSpace X]
    {A : X → Matrix (Fin N) (Fin N) ℝ} (hA : Continuous A) (h : ∀ x, (A x).det ≠ 0) :
    IsContinuousFamily fun x => detEquiv (A x) (h x) :=
  (hA.comp continuous_fst).matrix_mulVec continuous_snd

/-- **Families of automorphisms over `S⁵`**: a continuous family over `S⁵` of automorphisms of
`ℝᴺ`, `N ≥ 7`, is homotopic to a constant family. -/
theorem exists_homotopy_family {N : ℕ} (hN : 7 ≤ N) (f : 𝕊 5 → (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ))
    (hf : IsContinuousFamily f) :
    ∃ (H : 𝕊 5 × I → (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)) (L : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)),
      IsContinuousFamily H ∧ (∀ x, H (x, 0) = L) ∧ ∀ x, H (x, 1) = f x := by
  classical
  obtain ⟨x₀⟩ : Nonempty (𝕊 5) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- the matrices
  let A : 𝕊 5 → Matrix (Fin N) (Fin N) ℝ := fun x => LinearMap.toMatrix' (f x).toLinearMap
  have hA : Continuous A := continuous_matrix fun i j =>
    (continuous_apply i).comp (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hAf (x v) : A x *ᵥ v = f x v := LinearMap.toMatrix'_mulVec _ _
  have hd (x) : (A x).det ≠ 0 := by
    have h := LinearEquiv.isUnit_det' (f x)
    rw [← LinearMap.det_toMatrix'] at h
    exact h.ne_zero
  let B : 𝕊 5 → Matrix (Fin N) (Fin N) ℝ := fun x => (A x₀)⁻¹ * A x
  have hB : Continuous B := continuous_const.mul hA
  have hAB (x) : A x₀ * B x = A x := by
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hd x₀)), one_mul]
  have hdB (x) : (B x).det ≠ 0 := fun h => hd x (by rw [← hAB, Matrix.det_mul, h, mul_zero])
  have hpos (x) : 0 < (B x).det := by
    have : PreconnectedSpace (𝕊 5) := Subtype.preconnectedSpace
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) _ _)
    by_contra hn
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hB.matrix_det ⟨x, not_lt.1 hn⟩
      ⟨x₀, by
        change 0 ≤ ((A x₀)⁻¹ * A x₀).det
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hd x₀)), Matrix.det_one]
        exact zero_le_one⟩
    exact hdB y hy
  let i₀ : Fin N := ⟨0, by omega⟩
  -- the diagonal matrix with one entry different from one
  let D : ℝ → Matrix (Fin N) (Fin N) ℝ := fun c => Matrix.diagonal (update 1 i₀ c)
  have hD : Continuous D := (continuous_const.update i₀ continuous_id).matrix_diagonal
  have hDd (c) : (D c).det = c := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  have hDD (c c') : D c * D c' = D (c * c') := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi]
  have hD1 : D 1 = 1 := by
    change Matrix.diagonal (update 1 i₀ 1) = 1
    rw [show update (1 : Fin N → ℝ) i₀ 1 = 1 from update_eq_self _ _, Matrix.diagonal_one']
  have hS1 (x) : (D (B x).det⁻¹ * B x).det = 1 := by
    rw [Matrix.det_mul, hDd, inv_mul_cancel₀ (hdB x)]
  have hS2 : Continuous fun x => D (B x).det⁻¹ * B x :=
    (hD.comp (hB.matrix_det.inv₀ hdB)).mul hB
  let S : C(𝕊 5, Matrix.SpecialLinearGroup (Fin N) ℝ) :=
    ⟨fun x => ⟨D (B x).det⁻¹ * B x, hS1 x⟩, hS2.subtype_mk hS1⟩
  have hS : S.Nullhomotopic := by
    let e := Matrix.SpecialLinearGroup.polarHomotopyEquiv (Fin N) ℝ
    have h1 : (e.symm.toFun.comp S).Nullhomotopic := nullhomotopic_specialOrthogonal hN _
    have h2 := h1.comp_right e.toFun
    rw [← ContinuousMap.comp_assoc] at h2
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, (ContinuousMap.Homotopic.symm ?_).trans hc⟩
    have h3 := e.right_inv.comp (ContinuousMap.Homotopic.refl S)
    rwa [ContinuousMap.id_comp] at h3
  obtain ⟨c, ⟨G⟩⟩ := hS
  let M : 𝕊 5 × I → Matrix (Fin N) (Fin N) ℝ := fun p =>
    A x₀ * (D (1 - (p.2 : ℝ) + p.2 * (B p.1).det) * (G (σ p.2, p.1)).1)
  have hc (p : 𝕊 5 × I) : 0 < 1 - (p.2 : ℝ) + p.2 * (B p.1).det := by
    rcases p.2.2.1.eq_or_lt with h | h
    · rw [← h]
      simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.2.2.2) (mul_pos h (hpos _))
  have hM : Continuous M := by
    refine continuous_const.mul ((hD.comp ?_).mul (continuous_subtype_val.comp
      (G.continuous.comp ?_)))
    · have := hB.matrix_det
      fun_prop
    · fun_prop
  have hMd (p) : (M p).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, hDd, (G _).2, mul_one]
    exact mul_ne_zero (hd _) (hc p).ne'
  have hc0 : (A x₀ * c.1).det ≠ 0 := by
    rw [Matrix.det_mul, c.2, mul_one]
    exact hd _
  refine ⟨fun p => detEquiv (M p) (hMd p), detEquiv (A x₀ * c.1) hc0,
    isContinuousFamily_detEquiv hM hMd, fun x => LinearEquiv.ext fun v => ?_,
    fun x => LinearEquiv.ext fun v => ?_⟩
  · rw [detEquiv_apply, detEquiv_apply]
    have h : G (σ (0 : I), x) = c := by
      rw [unitInterval.symm_zero]
      exact G.apply_one x
    change (A x₀ * (D (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * (B x).det) * (G (σ (0 : I), x)).1)) *ᵥ v
      = _
    rw [h]
    simp [hD1]
  · rw [detEquiv_apply]
    have h : G (σ (1 : I), x) = S x := by
      rw [unitInterval.symm_one]
      exact G.apply_zero x
    change (A x₀ * (D (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * (B x).det) * (G (σ (1 : I), x)).1)) *ᵥ v
      = _
    rw [h, show (S x).1 = D (B x).det⁻¹ * B x from rfl, ← mul_assoc (D _), hDD]
    simp [hD1, hdB x, hAB, hAf]

/-! ### Triviality along maps -/

section Bundles

variable {Y : Type} [TopologicalSpace Y] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [TopologicalSpace (TotalSpace F E)]

variable (F E) in
/-- **Triviality along a map** `f : X → Y` of a vector bundle `E` over `Y` with the fibre `F`: there
are linear isomorphisms `F ≅ E_{f(x)}` which depend continuously on `x`. -/
def IsTrivialAlong {X : Type} [TopologicalSpace X] (f : C(X, Y)) : Prop :=
  ∃ φ : ∀ x, F ≃ₗ[ℝ] E (f x), Continuous fun q : X × F => TotalSpace.mk' F (f q.1) (φ q.1 q.2)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

omit [FiniteDimensional ℝ F] in
theorem IsTrivialAlong.comp {f : C(X, Y)} (h : IsTrivialAlong F E f) (g : C(X', X)) :
    IsTrivialAlong F E (f.comp g) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun x => φ (g x), hφ.comp (g.continuous.prodMap continuous_id)⟩

omit [FiniteDimensional ℝ F] in
theorem isTrivialAlong_comp_homeomorph {f : C(X, Y)} (e : X' ≃ₜ X)
    (h : IsTrivialAlong F E (f.comp (e : C(X', X)))) : IsTrivialAlong F E f := by
  have h1 := h.comp (e.symm : C(X, X'))
  rwa [show (f.comp (e : C(X', X))).comp (e.symm : C(X, X')) = f from
    ContinuousMap.ext fun x => congrArg f (e.apply_symm_apply x)] at h1

/-- The trivialization can be prescribed at one point. -/
theorem IsTrivialAlong.exists_eq {f : C(X, Y)} (h : IsTrivialAlong F E f) (x₀ : X)
    (L : F ≃ₗ[ℝ] E (f x₀)) : ∃ φ : ∀ x, F ≃ₗ[ℝ] E (f x),
      (Continuous fun q : X × F => TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧ φ x₀ = L := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun x => (L.trans (φ x₀).symm).trans (φ x), hφ.comp (continuous_id.prodMap
    (L.trans (φ x₀).symm).toLinearMap.continuous_of_finiteDimensional), ?_⟩
  exact LinearEquiv.ext fun v => (φ x₀).apply_symm_apply _

variable [∀ y, TopologicalSpace (E y)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Homotopy invariance** of triviality along maps. -/
theorem IsTrivialAlong.of_homotopic [T2Space X] [ParacompactSpace X]
    [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℝ (E y)] {f g : C(X, Y)}
    (h : IsTrivialAlong F E f) (hfg : f.Homotopic g) : IsTrivialAlong F E g := by
  obtain ⟨φ, hφ⟩ := h
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨Φ, hΦ, -⟩ := hfg.exists_continuousLinearEquiv_pullback (𝕜 := ℝ) (F := F) (E := E)
  refine ⟨fun x => (φ x).trans (Φ x).toLinearEquiv, ?_⟩
  have h1 : Continuous fun q : X × F =>
      (TotalSpace.mk' F (E := (f : X → Y) *ᵖ E) q.1 (φ q.1 q.2)) :=
    Bundle.Pullback.continuous_iff.2 ⟨continuous_fst, hφ⟩
  exact (Pullback.continuous_lift F E _).comp (hΦ.comp h1)

/-- **Vector bundles over `S⁶`**: a real vector bundle of rank at least seven is trivial along every
map from the sphere of dimension six. -/
theorem isTrivialAlong_sphere (hF : 7 ≤ finrank ℝ F) (f : C(TopCat.sphere.{0} 6, Y)) :
    IsTrivialAlong F E f := by
  let e₁ := Suspension.sphereHomeomorph (EuclideanSpace ℝ (Fin (5 + 1)))
  let l : WithLp 2 (EuclideanSpace ℝ (Fin (5 + 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (6 + 1)) :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr (by rw [finrank_withLp_prod_real]; simp))).repr
  let e : Suspension (𝕊 5) ≃ₜ TopCat.sphere.{0} 6 :=
    (e₁.trans (l.toHomeomorph.sets (by ext; simp))).trans Homeomorph.ulift.symm
  refine isTrivialAlong_comp_homeomorph e ?_
  let D₀ := TopVectorBundle.ofVectorBundle ℝ F E
  let D := D₀.pullback (f.comp (e : C(Suspension (𝕊 5), TopCat.sphere.{0} 6)))
  have : Nonempty (𝕊 5) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨n, g, hg, hD⟩ := exists_isClutching_of_bundle D
  let x₀ : 𝕊 5 := Classical.arbitrary _
  obtain ⟨h, -⟩ := id hD
  have hn : finrank ℝ F = n := by
    let y := f (e (.mk x₀ 0))
    have h1 : (Fin n → ℝ) ≃ₗ[ℝ] E y := h (x₀, 0)
    have h2 := (trivializationAt F E y).linearEquivAt ℝ y (mem_baseSet_trivializationAt F E y)
    rw [← (h1.trans h2).finrank_eq, finrank_fin_fun]
  obtain ⟨H, L, hH, hH0, hH1⟩ := exists_homotopy_family (hn ▸ hF) g hg
  obtain ⟨i⟩ := hD.nonempty_iso_product hH L hH0 hH1
  let m : F ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [hn, finrank_fin_fun])
  let τ : ∀ z, (Fin n → ℝ) ≃ₗ[ℝ] D.Fiber z := fun z => .ofLinearMap
    (TopVectorBundle.Hom.app i.inv z) (TopVectorBundle.Hom.app i.hom z)
    (congrArg (fun k : D ⟶ D => TopVectorBundle.Hom.app k z) i.hom_inv_id)
    (congrArg (fun k : TopVectorBundle.product ℝ _ (Fin n → ℝ) ⟶ _ =>
      TopVectorBundle.Hom.app k z) i.inv_hom_id)
  refine ⟨fun z => m.trans (τ z), ?_⟩
  exact (TopVectorBundle.ofVectorBundleHomeomorph ℝ F E).continuous.comp
    ((D₀.continuous_pullbackMap _).comp (i.inv.continuous_total.comp
      ((TopVectorBundle.productHomeomorph ℝ _ (Fin n → ℝ)).symm.continuous.comp
        (continuous_id.prodMap m.toLinearMap.continuous_of_finiteDimensional))))

/-- **Vector bundles over a wedge of spheres of dimension six**: a real vector bundle of rank at
least seven is trivial along every map from such a wedge. -/
theorem isTrivialAlong_sphereWedge [∀ y, IsTopologicalAddGroup (E y)]
    [∀ y, ContinuousSMul ℝ (E y)] (hF : 7 ≤ finrank ℝ F) {J : Type}
    (f : C(TopCat.sphereWedge.{0} fun _ : J => 6, Y)) : IsTrivialAlong F E f := by
  let s : ∀ _ : J, TopCat.sphere.{0} 6 := fun _ => TopCat.sphereBasepoint 6
  let f : C(WedgeSum s, Y) := f
  change IsTrivialAlong F E f
  let L : ∀ y, F ≃ₗ[ℝ] E y := fun y =>
    ((trivializationAt F E y).linearEquivAt ℝ y (mem_baseSet_trivializationAt F E y)).symm
  choose φ hφ hφ0 using fun j => (isTrivialAlong_sphere (E := E) hF
    (f.comp (WedgeSum.incl s j))).exists_eq (s j) (L _)
  let a : ∀ j, C(F × TopCat.sphere.{0} 6, TotalSpace F E) := fun j =>
    ⟨fun q => TotalSpace.mk' F (f (WedgeSum.incl s j q.2)) (φ j q.2 q.1),
      (hφ j).comp continuous_swap⟩
  let b : C(F, TotalSpace F E) := ⟨fun v => TotalSpace.mk' F (f (WedgeSum.base s)) (L _ v),
    (FiberBundle.continuous_totalSpaceMk F E _).comp
      (L _).toLinearMap.continuous_of_finiteDimensional⟩
  have hab (j v) : a j (v, s j) = b v := by
    change TotalSpace.mk' F (f (WedgeSum.incl s j (s j))) (φ j (s j) v) = _
    rw [hφ0]
    exact congrArg (fun w => TotalSpace.mk' F (f w) (L _ v)) (WedgeSum.incl_apply_self _)
  let G : C(F × WedgeSum s, TotalSpace F E) := WedgeSum.liftProd a b hab
  have hG : ∀ w, ∃ ψ : F ≃ₗ[ℝ] E (f w), ∀ v, TotalSpace.mk' F (f w) (ψ v) = G (v, w) := by
    intro w
    induction w using WedgeSum.ind with
    | base => exact ⟨L _, fun v => (WedgeSum.liftProd_base a b hab v).symm⟩
    | incl j y => exact ⟨φ j y, fun v => (WedgeSum.liftProd_incl a b hab v j y).symm⟩
  choose ψ hψ using hG
  exact ⟨ψ, (G.continuous.comp continuous_swap).congr fun q => (hψ q.1 q.2).symm⟩

/-- **Vector bundles over spaces of the homotopy type of a wedge of spheres of dimension six**: a
real vector bundle of rank at least seven over such a paracompact Hausdorff space is trivial. -/
theorem isTrivialAlong_of_homotopyEquiv [T2Space Y] [ParacompactSpace Y]
    [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℝ (E y)] (hF : 7 ≤ finrank ℝ F)
    {J : Type} (e : ContinuousMap.HomotopyEquiv Y (TopCat.sphereWedge.{0} fun _ : J => 6)) :
    IsTrivialAlong F E (.id Y) :=
  ((isTrivialAlong_sphereWedge hF e.symm.toFun).comp e.toFun).of_homotopic e.left_inv

/-- The coordinates of a trivialization are continuous. -/
theorem IsTrivialAlong.exists_coordinates (h : IsTrivialAlong F E (.id Y)) :
    ∃ θ : ∀ y, E y ≃ₗ[ℝ] F, Continuous fun e : TotalSpace F E => θ e.proj e.2 := by
  obtain ⟨φ, hφ⟩ := h
  let D := TopVectorBundle.ofVectorBundle ℝ F E
  let ψ := TopVectorBundle.productHomeomorph ℝ Y F
  let Φ : D.Total ≃ₜ TotalSpace F E := TopVectorBundle.ofVectorBundleHomeomorph ℝ F E
  let T : TopVectorBundle.Hom (TopVectorBundle.product ℝ Y F) D :=
    { app := fun y => (φ y).toLinearMap
      continuous_total := Φ.symm.continuous.comp (hφ.comp ψ.continuous) }
  refine ⟨fun y => (φ y).symm, ?_⟩
  have h1 := T.continuous_inverse (fun y => (φ y).symm.toLinearMap)
    (fun y v => (φ y).apply_symm_apply v) fun y v => (φ y).symm_apply_apply v
  exact continuous_snd.comp (ψ.continuous.comp (h1.comp Φ.symm.continuous))

end Bundles

end TopComb.SemifreeCorollaries
