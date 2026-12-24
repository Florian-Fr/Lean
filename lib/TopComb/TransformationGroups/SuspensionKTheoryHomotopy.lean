module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
public import TopComb.TransformationGroups.BundleGrothendieckGroup.Basic
public import TopComb.TransformationGroups.VectorBundleSum.Grassmannian

@[expose] public section

/-!
# Homotopy invariance of equivariant vector bundles

Let `G` be a topological group, `Y` a `G`-space and `E` a `G`-vector bundle over `Y` which is a
direct summand of a trivial bundle `Y × V`; if `G` is a compact Lie group and `Y` is compact
Hausdorff, every `G`-vector bundle has this property. Then `E` is the image of a continuous family
`p_y : V → V` of idempotent maps. If `f₀, f₁ : X → Y` are equivariant maps such that the norm of
`p_{f₀ x} - p_{f₁ x}` is less than `1` for all `x`, then `p_{f₁ x}` maps the fibre of `f₀*E`
isomorphically onto the fibre of `f₁*E`. As the unit interval is connected, the pull-backs of `E`
along the two ends of an equivariant homotopy `X × I → Y`, `X` compact, are isomorphic.

* `TopComb.EquivariantVectorBundle.IsInverse.exists_retraction`: a bundle with an inverse bundle is
  a retract of a trivial bundle;
* `TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_norm_sub_lt`: maps which are close to
  each other have isomorphic pull-backs;
* `TopComb.EquivariantVectorBundle.nonempty_pullback_iso_of_homotopy` and
  `TopComb.EquivariantVectorBundle.pullbackClasses_eq_of_homotopy`: homotopy invariance.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.10;
* M. F. Atiyah, *K-theory*, Lemma 1.4.3.
-/

noncomputable section

open CategoryTheory Function Topology
open Bundle (TotalSpace)
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle

universe u u' v w t

namespace EquivariantVectorBundle

section Retraction

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- A `G`-vector bundle with an inverse bundle is a retract of a trivial bundle `Y × V`. -/
theorem IsInverse.exists_retraction {E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G Y}
    (h : E.IsInverse F) : ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module 𝕜 V)
      (_ : TopologicalSpace V) (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul 𝕜 V)
      (_ : T2Space V) (_ : FiniteDimensional 𝕜 V) (_ : DistribMulAction G V)
      (_ : SMulCommClass G 𝕜 V) (_ : ContinuousSMul G V) (i : E ⟶ trivial 𝕜 G Y V)
      (r : trivial 𝕜 G Y V ⟶ E), i ≫ r = 𝟙 E := by
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ := h
  let q : E.whitneySum F ⟶ E := homMk (E.sumFst F) (E.continuous_sumFst F)
    (fun x => ⟨LinearMap.fst 𝕜 (E.Fiber x) (F.Fiber x), fun _ => rfl⟩) (E.sumFst_smul F)
  have hq : E.whitneySumInl F ≫ q = 𝟙 E := hom_ext fun e => by
    rw [total_comp, total_id]
    refine (total_homMk (E := E.whitneySum F) (F := E) _ _ _ _ _).trans ?_
    obtain ⟨x, v⟩ := e
    rw [total_whitneySumInl]
    rfl
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    E.whitneySumInl F ≫ φ.hom, φ.inv ≫ q, by
      rw [Category.assoc, φ.hom_inv_id_assoc, hq]⟩

variable {V : Type v} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [DistribMulAction G V] [SMulCommClass G 𝕜 V] [ContinuousSMul G V]
  {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G Y} (i : E ⟶ trivial 𝕜 G Y V)
  (r : trivial 𝕜 G Y V ⟶ E)

/-- The linear map `V → E_y` defined by a morphism from the trivial bundle. -/
def retractionAt (y : Y) : V →ₗ[𝕜] E.Fiber y := fiberMap r y

/-- The linear map `E_y → V` defined by a morphism to the trivial bundle. -/
def inclusionAt (y : Y) : E.Fiber y →ₗ[𝕜] V := fiberMap i y

theorem retractionAt_inclusionAt (h : i ≫ r = 𝟙 E) (y : Y) (v : E.Fiber y) :
    retractionAt r y (inclusionAt i y v) = v := by
  change fiberMap r y (fiberMap i y v) = v
  rw [← fiberMap_comp, h, fiberMap_id]

/-- A linear isomorphism of `V` with a coordinate space. -/
def coordinates (𝕜 : Type w) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (V : Type v)
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] :
    V ≃L[𝕜] (Fin (Module.finrank 𝕜 V) → 𝕜) :=
  .ofFinrankEq (by rw [Module.finrank_fin_fun])

/-- The family of the maps `V → E_y → V`, in coordinates of `V`. -/
def projectionFamily : C(Y, (Fin (Module.finrank 𝕜 V) → 𝕜) →L[𝕜]
    (Fin (Module.finrank 𝕜 V) → 𝕜)) where
  toFun y := LinearMap.toContinuousLinearMap ((coordinates 𝕜 V).toLinearEquiv.toLinearMap ∘ₗ
    inclusionAt i y ∘ₗ retractionAt r y ∘ₗ (coordinates 𝕜 V).symm.toLinearEquiv.toLinearMap)
  continuous_toFun := continuous_clm_apply.2 fun v => (coordinates 𝕜 V).continuous.comp
    (continuous_snd.comp ((trivialHomeomorph 𝕜 Y V).continuous.comp ((continuous_total i).comp
      ((continuous_total r).comp ((trivialHomeomorph 𝕜 Y V).symm.continuous.comp
        (continuous_id.prodMk continuous_const : Continuous fun y : Y =>
          (y, (coordinates 𝕜 V).symm v)))))))

theorem projectionFamily_apply (y : Y) (v : V) :
    projectionFamily i r y (coordinates 𝕜 V v) =
      coordinates 𝕜 V (inclusionAt i y (retractionAt r y v)) := by
  change coordinates 𝕜 V (inclusionAt i y (retractionAt r y ((coordinates 𝕜 V).symm _))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- If the maps `p_y` and `p_{y'}` of `V` have distance less than `1`, then `V → E_{y'}` is
injective on the fibre `E_y`. -/
theorem injective_retractionAt_inclusionAt (h : i ≫ r = 𝟙 E) {y y' : Y}
    (hy : ‖projectionFamily i r y - projectionFamily i r y'‖ < 1) :
    Injective (retractionAt r y' ∘ₗ inclusionAt i y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  set w := coordinates 𝕜 V (inclusionAt i y v) with hw
  have h1 : projectionFamily i r y w = w := by
    rw [hw, projectionFamily_apply, retractionAt_inclusionAt i r h]
  have h2 : projectionFamily i r y' w = 0 := by
    rw [hw, projectionFamily_apply]
    replace hv : retractionAt r y' (inclusionAt i y v) = 0 := hv
    rw [hv, map_zero, map_zero]
  have h3 : ‖w‖ ≤ ‖projectionFamily i r y - projectionFamily i r y'‖ * ‖w‖ := by
    refine le_trans (le_of_eq ?_) (ContinuousLinearMap.le_opNorm _ w)
    rw [_root_.sub_apply, h1, h2, sub_zero]
  have h4 : w = 0 := by
    by_contra h5
    have h6 := mul_lt_mul_of_pos_right hy (norm_pos_iff.2 h5)
    linarith
  have h5 : inclusionAt i y v = 0 := (coordinates 𝕜 V).injective (by rw [← hw, h4, map_zero])
  rw [← retractionAt_inclusionAt i r h y v, h5, map_zero]

variable {X : Type u'} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The morphism `f₀*E → f₁*E` which is `E_{f₀ x} → V → E_{f₁ x}` on the fibre over `x`. -/
def comparison (f₀ f₁ : C(X, Y)) (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x)
    (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x) :
    E.pullback (.id G) continuous_id f₀ h₀ ⟶ E.pullback (.id G) continuous_id f₁ h₁ :=
  homMk (fun e => ⟨e.proj, retractionAt r (f₁ e.proj) (inclusionAt i (f₀ e.proj) e.2)⟩)
    ((continuous_pullback_iff continuous_id h₁).2
      ⟨(E.pullback (.id G) continuous_id f₀ h₀).continuous_proj,
        (continuous_total r).comp ((trivialHomeomorph 𝕜 Y V).symm.continuous.comp
          ((f₁.continuous.comp (E.pullback (.id G) continuous_id f₀ h₀).continuous_proj).prodMk
            (continuous_snd.comp ((trivialHomeomorph 𝕜 Y V).continuous.comp
              ((continuous_total i).comp
                (E.continuous_pullbackTo (.id G) continuous_id f₀ h₀))))))⟩)
    (fun x => ⟨retractionAt r (f₁ x) ∘ₗ inclusionAt i (f₀ x), fun _ => rfl⟩)
    fun g e => by
      refine pullback_ext continuous_id h₁ rfl ?_
      rw [pullbackTo_smul]
      let T : X × V → E.Total := fun p => total r ((trivialHomeomorph 𝕜 Y V).symm (f₁ p.1, p.2))
      have hT : ∀ p, T (g • p) = g • T p := fun p => by
        change total r ((trivialHomeomorph 𝕜 Y V).symm (f₁ (g • p.1), g • p.2)) = _
        rw [h₁]
        exact total_smul r g ((trivialHomeomorph 𝕜 Y V).symm (f₁ p.1, p.2))
      let j : (E.pullback (.id G) continuous_id f₀ h₀).Total → V := fun e =>
        (trivialHomeomorph 𝕜 Y V (total i (E.pullbackTo (.id G) continuous_id f₀ h₀ e))).2
      have hj : j (g • e) = g • j e := by
        change (trivialHomeomorph 𝕜 Y V (total i _)).2 = _
        rw [pullbackTo_smul]
        exact congrArg (fun z => (trivialHomeomorph 𝕜 Y V z).2) (total_smul i g _)
      change T (g • e.proj, j (g • e)) = g • T (e.proj, j e)
      rw [hj]
      exact hT (e.proj, j e)

theorem fiberMap_comparison (f₀ f₁ : C(X, Y)) (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x)
    (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x) (x : X) :
    fiberMap (comparison i r f₀ f₁ h₀ h₁) x = retractionAt r (f₁ x) ∘ₗ inclusionAt i (f₀ x) :=
  LinearMap.ext fun v => TotalSpace.mk_injective (F := Unit)
    (E := (E.pullback (.id G) continuous_id f₁ h₁).Fiber) x
    (total_homMk (E := E.pullback (.id G) continuous_id f₀ h₀)
      (F := E.pullback (.id G) continuous_id f₁ h₁) _ _ _ _ ⟨x, v⟩)

/-- **Maps which are close to each other have isomorphic pull-backs**: if the norm of
`p_{f₀ x} - p_{f₁ x}` is less than `1` for all `x`, then `f₀*E ≅ f₁*E`. -/
theorem nonempty_pullback_iso_of_norm_sub_lt (h : i ≫ r = 𝟙 E) (f₀ f₁ : C(X, Y))
    (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (hlt : ∀ x, ‖projectionFamily i r (f₀ x) - projectionFamily i r (f₁ x)‖ < 1) :
    Nonempty (E.pullback (.id G) continuous_id f₀ h₀ ≅
      E.pullback (.id G) continuous_id f₁ h₁) := by
  refine ⟨isoOfBijective (comparison i r f₀ f₁ h₀ h₁) fun x => ?_⟩
  rw [fiberMap_comparison]
  have h2 := injective_retractionAt_inclusionAt i r h (hlt x)
  have h3 := injective_retractionAt_inclusionAt i r h (y := f₁ x) (y' := f₀ x)
    (by rw [norm_sub_rev]; exact hlt x)
  exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective h2)
      (LinearMap.finrank_le_finrank_of_injective h3))).1 h2⟩

/-- The pull-backs of a retract of a trivial bundle along the ends of an equivariant homotopy
`h : X × I → Y`, `X` compact, are isomorphic. -/
theorem nonempty_pullback_iso_of_homotopy_of_retraction [CompactSpace X] (h : i ≫ r = 𝟙 E)
    (H : C(X × I, Y)) (hH : ∀ (g : G) x s, H (g • x, s) = g • H (x, s)) (f₀ f₁ : C(X, Y))
    (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (e₀ : ∀ x, H (x, 0) = f₀ x) (e₁ : ∀ x, H (x, 1) = f₁ x) :
    Nonempty (E.pullback (.id G) continuous_id f₀ h₀ ≅
      E.pullback (.id G) continuous_id f₁ h₁) := by
  let f : I → C(X, Y) := fun s => ⟨fun x => H (x, s), by fun_prop⟩
  have hf : ∀ s (g : G) x, f s (g • x) = g • f s x := fun s g x => hH g x s
  let p : C(I, C(X, (Fin (Module.finrank 𝕜 V) → 𝕜) →L[𝕜] (Fin (Module.finrank 𝕜 V) → 𝕜))) :=
    ContinuousMap.curry ⟨fun q => projectionFamily i r (H (q.2, q.1)), by fun_prop⟩
  let R : I → I → Prop := fun s s' => Nonempty (E.pullback (.id G) continuous_id (f s) (hf s) ≅
      E.pullback (.id G) continuous_id (f s') (hf s'))
  have hR : ∀ s, ∀ᶠ s' in 𝓝 s, R s s' ∧ R s' s := fun s => by
    have h1 : ∀ᶠ s' in 𝓝 s, dist (p s') (p s) < 1 :=
      Metric.tendsto_nhds.1 (p.continuous.tendsto s) 1 one_pos
    filter_upwards [h1] with s' hs'
    have h2 : R s' s := nonempty_pullback_iso_of_norm_sub_lt i r h _ _ _ _ fun x => by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist (f := p s') (g := p s) x).trans_lt hs'
    exact ⟨h2.map Iso.symm, h2⟩
  have h01 : R 0 1 := by
    have h2 : IsClopen {s | R 0 s} := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro s hs
        filter_upwards [hR s] with s' hs' h3
        exact hs (h3.elim fun a => hs'.2.map fun b => a ≪≫ b)
      · rw [isOpen_iff_mem_nhds]
        intro s hs
        filter_upwards [hR s] with s' hs'
        exact hs.elim fun a => hs'.1.map fun b => a ≪≫ b
    have h3 := h2.eq_univ ⟨0, ⟨Iso.refl _⟩⟩
    exact h3.ge (Set.mem_univ (1 : I))
  obtain rfl : f 0 = f₀ := ContinuousMap.ext e₀
  obtain rfl : f 1 = f₁ := ContinuousMap.ext e₁
  exact h01

end Retraction

section LieGroup

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type t} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [CompactSpace G] [T2Space G]
  {X : Type u'} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [CompactSpace Y]
  [T2Space Y] {𝕜 : Type} [RCLike 𝕜]

include J in
/-- **Homotopy invariance of equivariant vector bundles**: let `G` be a compact Lie group, `E` a
`G`-vector bundle over the compact Hausdorff `G`-space `Y`, `X` a compact `G`-space and
`H : X × I → Y` an equivariant homotopy from `f₀` to `f₁`. Then `f₀*E ≅ f₁*E`. -/
theorem nonempty_pullback_iso_of_homotopy (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G Y)
    (H : C(X × I, Y)) (hH : ∀ (g : G) x s, H (g • x, s) = g • H (x, s)) (f₀ f₁ : C(X, Y))
    (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (e₀ : ∀ x, H (x, 0) = f₀ x) (e₁ : ∀ x, H (x, 1) = f₁ x) :
    Nonempty (E.pullback (.id G) continuous_id f₀ h₀ ≅
      E.pullback (.id G) continuous_id f₁ h₁) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  obtain ⟨F, hF⟩ := E.exists_isInverse_of_compactSpace J
  obtain ⟨V, _, _, _, _, _, _, _, _, _, _, i, r, h⟩ := hF.exists_retraction
  exact nonempty_pullback_iso_of_homotopy_of_retraction i r h H hH f₀ f₁ h₀ h₁ e₀ e₁

include J in
/-- Homotopic equivariant maps induce the same map on isomorphism classes of `G`-vector bundles. -/
theorem pullbackClasses_eq_of_homotopy (H : C(X × I, Y))
    (hH : ∀ (g : G) x s, H (g • x, s) = g • H (x, s)) (f₀ f₁ : C(X, Y))
    (h₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (h₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (e₀ : ∀ x, H (x, 0) = f₀ x) (e₁ : ∀ x, H (x, 1) = f₁ x) :
    (pullbackClasses f₀ h₀ : IsoClasses.{u, v, 0, t} 𝕜 G Y →+ _) = pullbackClasses f₁ h₁ := by
  ext c
  obtain ⟨E, rfl⟩ := cls_surjective c
  rw [pullbackClasses_cls, pullbackClasses_cls]
  exact cls_eq_cls_iff.2 (nonempty_pullback_iso_of_homotopy J E H hH f₀ f₁ h₀ h₁ e₀ e₁)

end LieGroup

end EquivariantVectorBundle

end TopComb
