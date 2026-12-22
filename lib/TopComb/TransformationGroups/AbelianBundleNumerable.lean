module

public import TopComb.TransformationGroups.AbelianBundleClassifying

/-!
# Numerability on metrizable bases

This includes products of the equivariant classifying space with itself. First
embed the total space as a pullback of the ordinary Milnor bundle. Equivariant
local triviality then follows from I (8.10), and a partition on the orbit space
gives an invariant partition on the base.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace MulAction

namespace TopComb.AbelianBundle

open TwistedBundle

variable {G A X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace X] [TopologicalSpace E] [MulAction A E] {p : E → X}

private theorem total_metrizable [MetrizableSpace X] [CompactSpace A]
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) (h : HasEquivariantCharts A p) :
    MetrizableSpace E := by
  have : T2Space A := hA.1
  obtain ⟨-, n, cA, -⟩ := hA
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) A
  have : MetrizableSpace A := by infer_instance
  have := MilnorJoin.metrizableSpace A
  obtain ⟨f, hf⟩ := MilnorJoin.exists_map h
  let q := Quotient.mk (orbitRel A (MilnorJoin A))
  have hk := MilnorJoin.principal (ContinuousMap.id (MilnorJoin A)) (fun _ _ => rfl)
  let u := MilnorJoin.onOrbits f hf
  let v : C(X, MilnorJoin.Base A) := u.comp (h.orbitHomeomorph.symm : C(X, _))
  have hv (z : E) : q (f z) = v (p z) := by
    change u (Quotient.mk _ z) = u (h.orbitHomeomorph.symm (p z))
    rw [← h.orbitHomeomorph_mk z, h.orbitHomeomorph.symm_apply_apply]
  let := InducedBundle.mulAction (f := v) hk.proj_smul
  obtain ⟨_, _, he⟩ := hk.isHomeomorph_toInducedBundle h v.continuous ⟨f, hf⟩ hv
  exact (IsEmbedding.subtypeVal.comp he.isEmbedding).metrizableSpace

variable [MulAction G X] [MulAction G E] [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

local notation "α₀" => (1 : G →* MulAut A)

include hG hA in
/-- For compact Lie groups, every equivariant principal bundle on a metrizable
base is numerable in the equivariant sense. -/
theorem numerable_of_metrizable [MetrizableSpace X] (h : IsTwistedBundle α₀ p) :
    h.IsNumerable := by
  have := total_metrizable hA h.principal
  have := h.continuous_base
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  let := h.action
  choose U ho hu Λ t ht hl F f he _ using h.isLocallyTrivial hG hA
  let q := Quotient.mk (orbitRel G X)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  obtain ⟨π, hπ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x => q '' (U x : Set X)) (fun x => hq.isOpenMap _ (ho x))
    (by
      intro b _
      obtain ⟨x, rfl⟩ := hq.surjective b
      exact mem_iUnion.mpr ⟨x, x, hu x, rfl⟩)
  let ρ : PartitionOfUnity X X := {
    toFun x := (π x).comp ⟨q, hq.continuous⟩
    nonneg' x y := π.nonneg _ _
    locallyFinite' := π.locallyFinite.preimage_continuous hq.continuous
    sum_eq_one' y _ := π.sum_eq_one (mem_univ (q y))
    sum_le_one' y := π.sum_le_one (q y) }
  have hi (x : X) (g : G) (y : X) : ρ x (g • y) = ρ x y :=
    congrArg (π x) (show q (g • y) = q y from Quotient.sound (mem_orbit _ _))
  have hm (x : X) (z : {z : E // 0 < ρ x (p z)}) : p z.val ∈ U x := by
    have ha : q (p z.val) ∈ q '' (U x : Set X) := hπ x (subset_closure z.property.ne')
    obtain ⟨y, hy, heq⟩ := ha
    obtain ⟨g, hg⟩ := Quotient.exact heq.symm
    exact hg ▸ (U x).smul_mem g hy
  refine h.isNumerable_of_localObjects ρ hi (fun x => ⟨Λ x, t x, ht x, hl x⟩)
    (fun x => ⟨fun z => F x ⟨z.val, hm x z⟩,
      (F x).continuous.comp (continuous_subtype_val.subtype_mk (hm x))⟩) ?_
  exact fun x a z hz => he x a ⟨_, hm x z⟩ (hm x ⟨_, hz⟩)

attribute [local instance] joinBaseAction

include hG hA in
/-- In particular, every bundle class over a metrizable base is represented by
a map to the classifying space. -/
theorem all_classified [ContinuousSMul G X] [MetrizableSpace X] (c : Classes G X A) :
    ∃ f : EquivariantMap G X (ClassifyingSpace G A), c = pull A f (universal G A) := by
  obtain ⟨d, hd⟩ := exists_bundleClass c
  let := Data.Total.action d
  rw [← hd]
  exact exists_classifying_map _ (numerable_of_metrizable hG hA (Data.Total.bundle d))

end TopComb.AbelianBundle
