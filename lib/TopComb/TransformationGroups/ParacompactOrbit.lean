module

public import TopComb.TransformationGroups.OrbitSpace
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Paracompactness and orbit spaces

Point-set tools for Theorem II.7.1 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), whose base spaces are hereditarily paracompact (every open
subspace is paracompact) and whose `G`-spaces must be completely regular for the slice theorem.

* `paracompactSpace_of_isProperMap`: the domain of a proper map (closed, continuous, compact
  fibres) to a paracompact space is paracompact (perfect preimages, Engelking, *General
  Topology*, Theorem 5.1.35);
* `paracompactSpace_of_orbitRel_quotient`, `completelyRegularSpace_of_orbitRel_quotient`: a
  Hausdorff `G`-space, `G` compact, with paracompact orbit space is paracompact, hence normal and
  completely regular;
* `HereditarilyParacompact`: every open subspace is paracompact, with its passage to open
  subspaces and along homeomorphisms; metrizable spaces are hereditarily paracompact.
-/

@[expose] public section

open Set Topology MulAction

namespace TopComb

universe u v

/-- **Perfect preimages of paracompact spaces are paracompact.** The domain of a proper map to a
paracompact space is paracompact (Engelking, *General Topology*, Theorem 5.1.35). -/
theorem paracompactSpace_of_isProperMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [ParacompactSpace Y] {f : X → Y} (hf : IsProperMap f) :
    ParacompactSpace X := by
  refine ⟨fun α s ho hu => ?_⟩
  let O : Finset α → Set Y := fun F => (f '' (⋃ a ∈ F, s a)ᶜ)ᶜ
  have hO : ∀ F, IsOpen (O F) := fun F =>
    (hf.isClosedMap _ (isOpen_biUnion fun a _ => ho a).isClosed_compl).isOpen_compl
  have hsub : ∀ F x, f x ∈ O F → x ∈ ⋃ a ∈ F, s a := fun F x hx => by
    by_contra h
    exact hx ⟨x, h, rfl⟩
  have hcov : ⋃ F, O F = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hK : IsCompact (f ⁻¹' {y}) := hf.isCompact_preimage isCompact_singleton
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover s ho (by rw [hu]; exact subset_univ _)
    refine mem_iUnion.2 ⟨F, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact hx (hF rfl)
  obtain ⟨V, hVo, hVcov, hVlf, hVO⟩ := precise_refinement O hO hcov
  refine ⟨Σ F : Finset α, F, fun i => f ⁻¹' V i.1 ∩ s i.2,
    fun i => ((hVo _).preimage hf.continuous).inter (ho _), ?_, ?_,
    fun i => ⟨i.2, inter_subset_right⟩⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨F, hF⟩ := mem_iUnion.1 (hVcov.symm ▸ mem_univ (f x) : f x ∈ ⋃ F, V F)
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hsub F x (hVO F hF))
    exact mem_iUnion.2 ⟨⟨F, ⟨a, ha⟩⟩, hF, hxa⟩
  · intro x
    obtain ⟨N, hN, hNf⟩ := hVlf (f x)
    refine ⟨f ⁻¹' N, hf.continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
    refine (hNf.biUnion fun F _ => finite_range (Sigma.mk F)).subset ?_
    rintro ⟨F, a⟩ ⟨z, ⟨hzV, -⟩, hzN⟩
    exact mem_iUnion₂.2 ⟨F, ⟨f z, hzV, hzN⟩, mem_range_self _⟩

section Orbit

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A `G`-space, `G` compact, whose orbit space is paracompact is paracompact: the orbit map is
proper (Theorem I.3.1 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem paracompactSpace_of_orbitRel_quotient [ParacompactSpace (orbitRel.Quotient G X)] :
    ParacompactSpace X :=
  paracompactSpace_of_isProperMap (isProperMap_orbitRel_mk (G := G) (X := X))

/-- A Hausdorff `G`-space, `G` compact, whose orbit space is paracompact is completely regular:
it is paracompact, hence normal (Dieudonné's theorem). -/
theorem completelyRegularSpace_of_orbitRel_quotient [T2Space X]
    [ParacompactSpace (orbitRel.Quotient G X)] : CompletelyRegularSpace X :=
  have : ParacompactSpace X := paracompactSpace_of_orbitRel_quotient (G := G)
  inferInstance

end Orbit

/-! ### Hereditary paracompactness -/

/-- **Hereditarily paracompact spaces**: every open subspace is paracompact. Bredon,
*Introduction to Compact Transformation Groups*, uses this hypothesis in Section II.7 and calls it
"completely paracompact" on p. 102. -/
def HereditarilyParacompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ParacompactSpace U

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem HereditarilyParacompact.paracompactSpace (h : HereditarilyParacompact X) :
    ParacompactSpace X :=
  (Homeomorph.Set.univ X).paracompactSpace_iff.1 (h univ isOpen_univ)

/-- An open subspace of a hereditarily paracompact space is hereditarily paracompact. -/
theorem HereditarilyParacompact.subtype (h : HereditarilyParacompact X) {U : Set X}
    (hU : IsOpen U) : HereditarilyParacompact U := fun V hV => by
  have hemb : IsEmbedding fun v : V => ((v : U) : X) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range (fun v : V => ((v : U) : X)) = (Subtype.val '' V : Set X) := by
    ext x
    simp
  have := h _ (hU.isOpenMap_subtype_val V hV)
  exact (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).paracompactSpace_iff.2 this

/-- Hereditary paracompactness is invariant under homeomorphisms. -/
theorem HereditarilyParacompact.of_homeomorph (h : HereditarilyParacompact X) (e : X ≃ₜ Y) :
    HereditarilyParacompact Y := fun V hV => by
  have := h _ (hV.preimage e.continuous)
  exact ((e.image (e ⁻¹' V)).trans
    (Homeomorph.setCongr (e.image_preimage V))).paracompactSpace_iff.1 this

/-- **Metrizable spaces are hereditarily paracompact**: every open subspace of a metrizable space
is metrizable, hence paracompact (A. H. Stone). -/
theorem HereditarilyParacompact.of_metrizableSpace [TopologicalSpace.MetrizableSpace X] :
    HereditarilyParacompact X := fun U _ => by
  let _ := TopologicalSpace.metrizableSpaceMetric U
  infer_instance

end TopComb
