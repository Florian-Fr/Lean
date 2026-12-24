module

public import TopComb.TransformationGroups.SuspensionKTheory
public import TopComb.TransformationGroups.SuspensionKTheoryHomotopy

@[expose] public section

/-!
# Families of linear isomorphisms and bundles over a suspension

* `TopComb.IsContinuousFamily L`: a family `L_x : V → W`, `x ∈ X`, of linear isomorphisms of
  finite-dimensional vector spaces is continuous. The inverses of a continuous family, and
  compositions of continuous families, are continuous families.
* `TopComb.EquivariantVectorBundle.trivialIsoOfFamily`: a continuous equivariant family defines an
  isomorphism of trivial `G`-vector bundles.
* `TopComb.EquivariantVectorBundle.exists_transport`: for a `G`-vector bundle `ζ` over the
  suspension `SX` of a compact Hausdorff `G`-space there are isomorphisms `ζ_{w₀} ≅ ζ_{[x, t]}`
  which are continuous in `(x, t)` and compatible with the action of `G`.

Used for G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.11.3 (p. 361).
-/

noncomputable section

open Bundle Set Topology Function CategoryTheory
open scoped unitInterval Manifold ContDiff

namespace TopComb

open LinearBundle

universe u v w t

/-! ### Families of linear isomorphisms -/

section Families

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X]
  {V W W' : Type v} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  [AddCommGroup W'] [Module 𝕜 W'] [TopologicalSpace W']

omit [CompleteSpace 𝕜] in
/-- A family `L_x : V → W` of linear isomorphisms is **continuous** if `(x, v) ↦ L_x v` is a
continuous map. -/
def IsContinuousFamily (L : X → V ≃ₗ[𝕜] W) : Prop := Continuous fun p : X × V => L p.1 p.2

omit [CompleteSpace 𝕜] in
theorem IsContinuousFamily.continuous {L : X → V ≃ₗ[𝕜] W} (h : IsContinuousFamily L) :
    Continuous fun p : X × V => L p.1 p.2 := h

omit [CompleteSpace 𝕜] in
theorem IsContinuousFamily.trans {L : X → V ≃ₗ[𝕜] W} {L' : X → W ≃ₗ[𝕜] W'}
    (h : IsContinuousFamily L) (h' : IsContinuousFamily L') :
    IsContinuousFamily fun x => (L x).trans (L' x) :=
  h'.comp (continuous_fst.prodMk h)

omit [CompleteSpace 𝕜] in
theorem IsContinuousFamily.comp {Y : Type*} [TopologicalSpace Y] {L : X → V ≃ₗ[𝕜] W}
    (h : IsContinuousFamily L) {f : Y → X} (hf : Continuous f) :
    IsContinuousFamily fun y => L (f y) :=
  Continuous.comp (g := fun p : X × V => L p.1 p.2) h ((hf.comp continuous_fst).prodMk
    continuous_snd)

variable [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]

/-- The inverses of a continuous family of linear isomorphisms form a continuous family. -/
theorem IsContinuousFamily.symm {L : X → V ≃ₗ[𝕜] W} (h : IsContinuousFamily L) :
    IsContinuousFamily fun x => (L x).symm := by
  let f : TopVectorBundle.product 𝕜 X V ⟶ TopVectorBundle.product 𝕜 X W :=
    { app := fun x => (L x).toLinearMap
      continuous_total := (TopVectorBundle.productHomeomorph 𝕜 X W).symm.continuous.comp
        ((TopVectorBundle.product 𝕜 X V).continuous_proj.prodMk
          (h.continuous.comp (TopVectorBundle.productHomeomorph 𝕜 X V).continuous)) }
  have h1 := TopVectorBundle.Hom.continuous_inverse f (fun x => (L x).symm.toLinearMap)
    (fun x v => (L x).apply_symm_apply v) (fun x v => (L x).symm_apply_apply v)
  exact continuous_snd.comp ((TopVectorBundle.productHomeomorph 𝕜 X V).continuous.comp
    (h1.comp (TopVectorBundle.productHomeomorph 𝕜 X W).symm.continuous))

end Families

namespace EquivariantVectorBundle

section TrivialIso

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {V₀ V₁ : Type v} [AddCommGroup V₀] [Module 𝕜 V₀] [TopologicalSpace V₀]
  [IsTopologicalAddGroup V₀] [ContinuousSMul 𝕜 V₀] [T2Space V₀] [FiniteDimensional 𝕜 V₀]
  [DistribMulAction G V₀] [SMulCommClass G 𝕜 V₀] [ContinuousSMul G V₀]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [IsTopologicalAddGroup V₁] [ContinuousSMul 𝕜 V₁] [T2Space V₁] [FiniteDimensional 𝕜 V₁]
  [DistribMulAction G V₁] [SMulCommClass G 𝕜 V₁] [ContinuousSMul G V₁]

/-- A continuous family `L_x : V₀ → V₁` with `L_{gx}(g v) = g L_x(v)` defines an isomorphism
`X × V₀ ≅ X × V₁` of `G`-vector bundles. -/
def trivialIsoOfFamily (L : X → V₀ ≃ₗ[𝕜] V₁) (hL : IsContinuousFamily L)
    (hG : ∀ (g : G) x v, L (g • x) (g • v) = g • L x v) :
    trivial 𝕜 G X V₀ ≅ trivial 𝕜 G X V₁ :=
  isoMk (fun e => (trivialHomeomorph 𝕜 X V₁).symm (e.proj, L e.proj
      (trivialHomeomorph 𝕜 X V₀ e).2))
    ((trivialHomeomorph 𝕜 X V₁).symm.continuous.comp
      ((trivial 𝕜 G X V₀).continuous_proj.prodMk
        (hL.continuous.comp (trivialHomeomorph 𝕜 X V₀).continuous)))
    (fun x => ⟨L x, fun _ => rfl⟩)
    fun g e => (trivialHomeomorph 𝕜 X V₁).injective (Prod.ext rfl (hG g e.proj _))

end TrivialIso

/-! ### Transport -/

section Transport

variable {𝕜 : Type} [RCLike 𝕜] {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  [J.Boundaryless] {G : Type t} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup J ∞ G] [CompactSpace G] [T2Space G]
  {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X]

/-- The fibre of a `G`-vector bundle over a fixed point, as a representation of `G`. -/
abbrev fixedFiber {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G Y) (y : Y) (hy : ∀ g : G, g • y = y) :
    EquivariantVectorBundle.{0, v, 0, t} 𝕜 G PUnit :=
  E.pullback (.id G) continuous_id (.const PUnit.{1} y) (const_smul_eq hy)

omit [T2Space G] [CompactSpace G] in
theorem fixedFiber_smul {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (E : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G Y) (y : Y) (hy : ∀ g : G, g • y = y) (g : G)
    (v : (E.fixedFiber y hy).PointFiber) :
    (⟨y, g • v⟩ : E.Total) = g • (⟨y, v⟩ : E.Total) :=
  (congrArg (E.pullbackTo (.id G) continuous_id (.const PUnit.{1} y) (const_smul_eq hy))
    ((E.fixedFiber y hy).pointMk_smul g v)).trans
      (pullbackTo_smul (.id G) continuous_id (.const PUnit.{1} y) (const_smul_eq hy) E g _)

include J in
/-- **Transport in a bundle over a suspension**: isomorphisms `h_{(x, t)} : ζ_{w₀} ≅ ζ_{[x, t]}`,
continuous in `(x, t)`, with `h_{(gx, t)}(g v) = g h_{(x, t)}(v)`. -/
theorem exists_transport (ζ : EquivariantVectorBundle.{u, v, 0, t} 𝕜 G (Suspension X)) :
    ∃ h : ∀ p : X × I, (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber ≃ₗ[𝕜]
        ζ.Fiber (.mk p.1 p.2),
      (Continuous fun q : (X × I) × (ζ.fixedFiber .bot Suspension.smul_bot).PointFiber =>
        (⟨.mk q.1.1 q.1.2, h q.1 q.2⟩ : ζ.Total)) ∧
      ∀ (g : G) x t v, (⟨.mk (g • x) t, h (g • x, t) (g • v)⟩ : ζ.Total) =
        g • (⟨.mk x t, h (x, t) v⟩ : ζ.Total) := by
  let _ : MulAction G I := { smul := fun _ s => s, one_smul := fun _ => rfl,
                             mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  let f₀ : C(X × I, Suspension X) := .const _ .bot
  let f₁ : C(X × I, Suspension X) := ⟨fun p => .mk p.1 p.2, Suspension.continuous_mk⟩
  have h₀ : ∀ (g : G) p, f₀ (g • p) = g • f₀ p := const_smul_eq Suspension.smul_bot
  have h₁ : ∀ (g : G) p, f₁ (g • p) = g • f₁ p := fun _ _ => rfl
  obtain ⟨i⟩ := nonempty_pullback_iso_of_homotopy J ζ (X := X × I)
    ⟨fun q => .mk q.1.1 (q.1.2 * q.2), Suspension.continuous_mk.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).mul
        continuous_snd))⟩ (fun _ _ _ => rfl) f₀ f₁ h₀ h₁ (fun p => (congrArg (Suspension.mk p.1)
      (mul_zero p.2)).trans (Suspension.mk_zero _)) fun p => congrArg (Suspension.mk p.1)
        (mul_one p.2)
  let E₀ := ζ.pullback (.id G) continuous_id f₀ h₀
  let E₁ := ζ.pullback (.id G) continuous_id f₁ h₁
  let F := ζ.fixedFiber .bot Suspension.smul_bot
  let P : (X × I) × F.PointFiber → E₀.Total := fun q => ⟨q.1, q.2⟩
  have hP : Continuous P := (continuous_pullback_iff continuous_id h₀).2 ⟨continuous_fst,
    ((continuous_pullbackTo (.id G) continuous_id (.const PUnit.{1} .bot)
      (const_smul_eq Suspension.smul_bot) ζ).comp F.isEmbedding_pointMk.continuous).comp
        continuous_snd⟩
  have hPs : ∀ (g : G) p v, P (g • p, g • v) = g • P (p, v) := fun g p v =>
    pullback_ext continuous_id h₀ rfl
      ((ζ.fixedFiber_smul .bot Suspension.smul_bot g v).trans
        (pullbackTo_smul (.id G) continuous_id f₀ h₀ ζ g (P (p, v))).symm)
  refine ⟨fun p => .ofBijective (fiberMap i.hom p) (bijective_fiberMap_iff.2
    (linearEquivAt_iso i p)), ?_, fun g x t v => ?_⟩
  · exact (continuous_pullbackTo (.id G) continuous_id f₁ h₁ ζ).comp ((continuous_total i.hom).comp
      hP)
  · refine (congrArg (fun e => ζ.pullbackTo (.id G) continuous_id f₁ h₁ (total i.hom e))
      (hPs g (x, t) v)).trans ?_
    rw [total_smul]
    exact pullbackTo_smul (.id G) continuous_id f₁ h₁ ζ g _

end Transport

end EquivariantVectorBundle

end TopComb
