module

public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TopComb.TransformationGroups.SmoothBundles.HomogeneousBundle

/-!
# Whitney sums of differentiable `G`-vector bundles

For differentiable `G`-vector bundles `E₁` and `E₂` over the same `G`-manifold `B`, the Whitney sum
`E₁ ⊕ E₂` with the action `g (v, w) = (g v, g w)` is a differentiable `G`-vector bundle.

* `whitneySumAction h₁ h₂`: the action on the total space of `E₁ ⊕ E₂`;
* `isSmoothEquivariantVectorBundle_whitneySum`: the Whitney sum is a differentiable `G`-vector
  bundle.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology Function Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [MulAction G B]
  [MulAction G (TotalSpace F₁ E₁)] [MulAction G (TotalSpace F₂ E₂)]
  (h₁ : IsSmoothEquivariantVectorBundle IG IB F₁ E₁ G)
  (h₂ : IsSmoothEquivariantVectorBundle IG IB F₂ E₂ G)

/-- A point of a Whitney sum is determined by its two components. -/
theorem totalSpace_prod_ext {B F₁ F₂ : Type*} {E₁ E₂ : B → Type*}
    {p q : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)}
    (h₁ : (⟨p.proj, p.2.1⟩ : TotalSpace F₁ E₁) = ⟨q.proj, q.2.1⟩)
    (h₂ : (⟨p.proj, p.2.2⟩ : TotalSpace F₂ E₂) = ⟨q.proj, q.2.2⟩) : p = q := by
  obtain ⟨x, v, w⟩ := p
  obtain ⟨y, v', w'⟩ := q
  obtain rfl : x = y := congrArg TotalSpace.proj h₁
  obtain rfl : v = v' := TotalSpace.mk_injective x h₁
  obtain rfl : w = w' := TotalSpace.mk_injective x h₂
  rfl

/-- **The action on a Whitney sum**, `g (v, w) = (g v, g w)`. -/
@[instance_reducible]
def whitneySumAction : MulAction G (TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) where
  smul g p := ⟨g • p.proj, h₁.fibreMap g p.proj p.2.1, h₂.fibreMap g p.proj p.2.2⟩
  one_smul p := totalSpace_prod_ext ((h₁.smul_mk 1 p.proj p.2.1).symm.trans (one_smul G _))
    ((h₂.smul_mk 1 p.proj p.2.2).symm.trans (one_smul G _))
  mul_smul g k p := totalSpace_prod_ext
    ((h₁.smul_mk (g * k) p.proj p.2.1).symm.trans ((mul_smul g k _).trans
      ((congrArg (g • ·) (h₁.smul_mk k p.proj p.2.1)).trans (h₁.smul_mk g _ _))))
    ((h₂.smul_mk (g * k) p.proj p.2.2).symm.trans ((mul_smul g k _).trans
      ((congrArg (g • ·) (h₂.smul_mk k p.proj p.2.2)).trans (h₂.smul_mk g _ _))))

/-- The first component of `g (v, w)` is `g v`. -/
theorem whitneySumAction_fst (g : G) (p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :
    letI := whitneySumAction h₁ h₂
    (⟨(g • p).proj, (g • p).2.1⟩ : TotalSpace F₁ E₁) = g • ⟨p.proj, p.2.1⟩ :=
  (h₁.smul_mk g p.proj p.2.1).symm

/-- The second component of `g (v, w)` is `g w`. -/
theorem whitneySumAction_snd (g : G) (p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :
    letI := whitneySumAction h₁ h₂
    (⟨(g • p).proj, (g • p).2.2⟩ : TotalSpace F₂ E₂) = g • ⟨p.proj, p.2.2⟩ :=
  (h₂.smul_mk g p.proj p.2.2).symm

/-- **The Whitney sum of differentiable `G`-vector bundles is a differentiable `G`-vector
bundle.** -/
theorem isSmoothEquivariantVectorBundle_whitneySum :
    letI := whitneySumAction h₁ h₂
    IsSmoothEquivariantVectorBundle IG IB (F₁ × F₂) (E₁ ×ᵇ E₂) G := by
  let _ := whitneySumAction h₁ h₂
  have := h₁.contMDiffSMul
  have := h₂.contMDiffSMul
  refine ⟨⟨fun p ↦ Bundle.contMDiffAt_totalSpace_prod_iff.2 ⟨?_, ?_⟩⟩, fun g x ↦
    ⟨(h₁.fibreMap g x).prodMap (h₂.fibreMap g x), fun v ↦ rfl⟩⟩
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun q : G × TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      q.1 • (⟨q.2.proj, q.2.2.1⟩ : TotalSpace F₁ E₁)) ?_
      (.of_forall fun q ↦ whitneySumAction_fst h₁ h₂ q.1 q.2)
    exact (contMDiff_fst.smul (Bundle.Prod.contMDiff_fst.comp contMDiff_snd)) p
  · refine ContMDiffAt.congr_of_eventuallyEq (f := fun q : G × TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      q.1 • (⟨q.2.proj, q.2.2.2⟩ : TotalSpace F₂ E₂)) ?_
      (.of_forall fun q ↦ whitneySumAction_snd h₁ h₂ q.1 q.2)
    exact (contMDiff_fst.smul (Bundle.Prod.contMDiff_snd.comp contMDiff_snd)) p

end TopComb
