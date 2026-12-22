module

public import TopComb.TransformationGroups.DoldPrincipal

/-!
# Chapter I, Section 8. Fibrewise homotopy equivalences of associated bundles

T. tom Dieck, *Transformation Groups*, I (8.16), pp. 60–61. We write the right
action on the principal space as the left action by inverses. Thus the associated
bundle is the orbit space of the diagonal left action. The numeration on the base
can have any index set. Only the forward map of the ordinary homotopy equivalence
is required to be equivariant.
-/

@[expose] public section

open TopComb TopComb.Dold TauCeti ContinuousMap

namespace TomDieck

variable {G E B X Y ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G E] [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
  {p : E → B}

/-- **Proposition I.(8.16).** For a numerable principal bundle and a `G`-map
which is an ordinary homotopy equivalence, `id ×_G f` is a fibre homotopy
equivalence over the base. The numerating functions need only sum pointwise to one. -/
theorem proposition_I_8_16 (h : HasEquivariantCharts G p)
    (c : ι → BundleChart G p) (hc : ∀ i, (c i).IsEquivariant)
    (π : ι → C(B, ℝ)) (h0 : ∀ i b, 0 ≤ π i b) (h1 : ∀ b, HasSum (fun i => π i b) 1)
    (hπ : ∀ i b, 0 < π i b → b ∈ (c i).base)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv
      (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (projection G Y ⟨p, h.continuous_proj⟩ h.proj_smul),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) :=
  fiberAssociated_of_hasSum h c hc π h0 h1 hπ f hf

/-- **Proposition I.(8.16)** with a locally finite partition of unity. -/
theorem proposition_I_8_16_partition (h : HasEquivariantCharts G p)
    (c : ι → BundleChart G p) (hc : ∀ i, (c i).IsEquivariant)
    (π : PartitionOfUnity ι B) (hπ : ∀ i b, 0 < π i b → b ∈ (c i).base)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv
      (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (projection G Y ⟨p, h.continuous_proj⟩ h.proj_smul),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) :=
  fiberAssociated_of_charts h c hc π hπ f hf

/-- **Proposition I.(8.16)** over a paracompact Hausdorff base. -/
theorem proposition_I_8_16_paracompact [T2Space B] [ParacompactSpace B]
    (h : HasEquivariantCharts G p) (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv
      (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (projection G Y ⟨p, h.continuous_proj⟩ h.proj_smul),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) :=
  fiberAssociated_of_paracompact h f hf

end TomDieck
