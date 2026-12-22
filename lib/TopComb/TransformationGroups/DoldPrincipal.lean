module

public import TopComb.TransformationGroups.DoldAssociated
public import TopComb.TransformationGroups.PrincipalBundleMaps
public import TopComb.TransformationGroups.NumerableFamilies
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Numerability on the base of a principal bundle

A partition subordinate to equivariant bundle charts pulls back to an invariant partition on
the total space. Its group coordinates give the data for the fibrewise homotopy theorem. The
index set of the atlas is arbitrary, and the base may be any topological space.
-/

@[expose] public section

noncomputable section

open Set ContinuousMap TauCeti

namespace TopComb.Dold

variable {G E B X Y ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G E] [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
  {p : E → B}

/-- Group coordinates over the positive sets on the base suffice for the fibrewise theorem. -/
theorem fiberAssociated_of_base (p : C(E, B)) (hp : ∀ (g : G) e, p (g • e) = p e)
    (π : PartitionOfUnity ι B)
    (hsec : ∀ i, ∃ s : C({e : E // 0 < π i (p e)}, G),
      ∀ (g : G) e (h : 0 < π i (p (g • e.val))), s ⟨g • e.val, h⟩ = g * s e)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv (projection G X p hp) (projection G Y p hp),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) := by
  let ρ : PartitionOfUnity ι E := {
    toFun i := (π i).comp p
    locallyFinite' := π.locallyFinite.preimage_continuous p.continuous
    nonneg' i e := π.nonneg i (p e)
    sum_eq_one' e _ := π.sum_eq_one (mem_univ (p e))
    sum_le_one' e := π.sum_le_one (p e) }
  exact fiberAssociated G p hp ρ (fun i g e => congrArg (π i) (hp g e)) hsec f hf

omit [IsTopologicalGroup G] in
/-- A principal chart gives an equivariant group coordinate on its whole domain. -/
theorem chartCoordinate (c : BundleChart G p) (hc : c.IsEquivariant)
    (g : G) (e : E) (he : p e ∈ c.base) : c.groupCoord (g • e) = g * c.groupCoord e := by
  obtain ⟨⟨k, u⟩, rfl⟩ := c.exists_apply_eq e he
  rw [← hc]
  simp [BundleChart.groupCoord, c.inv_apply, c.proj_apply]

/-- **Dold's theorem for numerable principal bundles.** A partition on the base subordinate to
an atlas of principal charts gives a fibre homotopy equivalence of the associated bundles. -/
theorem fiberAssociated_of_charts (h : HasEquivariantCharts G p)
    (c : ι → BundleChart G p) (hc : ∀ i, (c i).IsEquivariant)
    (π : PartitionOfUnity ι B) (hπ : ∀ i b, 0 < π i b → b ∈ (c i).base)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv
      (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (projection G Y ⟨p, h.continuous_proj⟩ h.proj_smul),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) := by
  refine fiberAssociated_of_base ⟨p, h.continuous_proj⟩ h.proj_smul π (fun i => ?_) f hf
  exact ⟨⟨fun z => (c i).groupCoord z.val,
    (c i).continuousOn_groupCoord.comp_continuous continuous_subtype_val
      (fun z => hπ _ _ z.property)⟩,
    fun g e _ => chartCoordinate _ (hc i) g e.val (hπ _ _ e.property)⟩

/-- A partition summing pointwise to one is sufficient. Dold's lemma I (6.9) supplies a
locally finite subordination to the same principal charts. -/
theorem fiberAssociated_of_hasSum (h : HasEquivariantCharts G p)
    (c : ι → BundleChart G p) (hc : ∀ i, (c i).IsEquivariant)
    (π : ι → C(B, ℝ)) (h0 : ∀ i b, 0 ≤ π i b) (h1 : ∀ b, HasSum (fun i => π i b) 1)
    (hπ : ∀ i b, 0 < π i b → b ∈ (c i).base)
    (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv
      (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (projection G Y ⟨p, h.continuous_proj⟩ h.proj_smul),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) :=
  fiberAssociated_of_charts h c hc (doldPartition h0 h1) (fun i b hb =>
    hπ i b ((h0 i b).lt_of_ne (doldPartition_ne_zero h0 h1 hb.ne').symm)) f hf

/-- Over a paracompact Hausdorff base the chart partition exists automatically. -/
theorem fiberAssociated_of_paracompact [T2Space B] [ParacompactSpace B]
    (h : HasEquivariantCharts G p) (f : X ≃ₕ Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ F : FiberHomotopyEquiv
      (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (projection G Y ⟨p, h.continuous_proj⟩ h.proj_smul),
      ∀ e x, F.toFun (BalancedProduct.mk G e x) = BalancedProduct.mk G e (f x) := by
  choose c hc hu using h.exists_chart
  obtain ⟨π, hπ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b => (c b).base) (fun b => (c b).isOpen_base)
    (fun b _ => mem_iUnion.mpr ⟨b, hu b⟩)
  exact fiberAssociated_of_charts h c hc π (fun i _ hb => hπ i (subset_closure hb.ne')) f hf

omit [IsTopologicalGroup G] in
/-- The bundle associated to the one-point fibre is canonically the base. -/
def pointHomeomorph (h : HasEquivariantCharts G p) : BalancedProduct G E Unit ≃ₜ B := by
  let a := projection G Unit ⟨p, h.continuous_proj⟩ h.proj_smul
  let b : E → BalancedProduct G E Unit := fun e => BalancedProduct.mk G e ()
  have hb : Continuous b := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  refine homeomorphOfIsQuotientMap h.isOpenQuotientMap.isQuotientMap a.continuous hb
    (fun e e' he => ?_) (fun _ => rfl) (fun z => Quotient.inductionOn z fun w => ?_)
  · obtain ⟨g, hg⟩ := h.exists_smul_eq he.symm
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨g, hg, Subsingleton.elim _ _⟩
  · exact ⟨w.1, rfl, rfl⟩

omit [IsTopologicalGroup G] in
@[simp]
theorem pointHomeomorph_mk (h : HasEquivariantCharts G p) (e : E) :
    pointHomeomorph h (BalancedProduct.mk G e ()) = p e := rfl

variable (X) in
/-- **Contractible fibre case.** The associated bundle projection is a fibre homotopy
equivalence to the identity of the base. In particular its inverse is a genuine section.
No fixed point in the fibre is required. -/
theorem projection_of_contractible [ContractibleSpace X] (h : HasEquivariantCharts G p)
    (c : ι → BundleChart G p) (hc : ∀ i, (c i).IsEquivariant)
    (π : PartitionOfUnity ι B) (hπ : ∀ i b, 0 < π i b → b ∈ (c i).base) :
    ∃ F : FiberHomotopyEquiv (projection G X ⟨p, h.continuous_proj⟩ h.proj_smul)
      (ContinuousMap.id B), ∀ e x, F.toFun (BalancedProduct.mk G e x) = p e := by
  let : ContinuousSMul G Unit := ⟨(continuous_const (y := ())).congr
    (fun _ => Subsingleton.elim _ _)⟩
  obtain ⟨f⟩ := ContractibleSpace.hequiv_unit X
  obtain ⟨F, _⟩ := fiberAssociated_of_charts h c hc π hπ f (fun _ _ => Subsingleton.elim _ _)
  let D : FiberHomotopyEquiv (projection G Unit ⟨p, h.continuous_proj⟩ h.proj_smul)
      (ContinuousMap.id B) := FiberHomotopyEquiv.ofHomeomorph (pointHomeomorph h) rfl
  exact ⟨F.trans D, fun e x => ContinuousMap.congr_fun (F.trans D).comp_toFun
    (BalancedProduct.mk G e x)⟩

end TopComb.Dold
