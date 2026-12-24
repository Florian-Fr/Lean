module

public import TopComb.TransformationGroups.FamilyJoin.Numeration
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.OneTypeExtension
public import Mathlib.Topology.UrysohnsLemma

/-!
# Paracompact `G`-spaces are numerable for the family of their isotropy groups

Let `G` be a compact Lie group and `X` a paracompact Hausdorff `G`-space whose isotropy groups
belong to `𝔉`. By the existence of tubes and the paracompactness of `X/G` the `G`-space `X` is
`𝔉`-numerable (`isFamilyNumerable_of_paracompactSpace`); compare T. tom Dieck, *Transformation
Groups* (de Gruyter, 1987), Section I.6 and Theorem I.(5.7). An invariant form of Urysohn's lemma,
`exists_invariant_urysohn`, is also given.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction

namespace TopComb

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]

omit [IsTopologicalGroup G] in
/-- For a compact group the orbit of `x` is `G`-homeomorphic to `G/G_x`; this is the resulting
`G`-map `G x → G/G_x`. -/
theorem exists_orbit_toQuotient (x : X) :
    Nonempty (EquivariantMap G (orbit G x) (G ⧸ stabilizer G x)) := by
  let e := orbitEquivQuotientStabilizer G x
  have hc : Continuous e.symm := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    exact (by fun_prop : Continuous fun g : G => g • x).subtype_mk _
  let h : (G ⧸ stabilizer G x) ≃ₜ orbit G x := hc.homeoOfEquivCompactToT2
  refine ⟨⟨⟨h.symm, h.symm.continuous⟩, fun g y => h.injective ?_⟩⟩
  obtain ⟨q, rfl⟩ := h.surjective y
  change h (h.symm (g • h q)) = h (g • h.symm (h q))
  rw [h.apply_symm_apply, h.symm_apply_apply]
  induction q using QuotientGroup.induction_on with
  | H a => exact Subtype.ext (mul_smul g a x).symm

/-- **Paracompact `G`-spaces are numerable.** Let `G` be a compact Lie group and `X` a paracompact
Hausdorff `G`-space whose isotropy groups belong to `𝔉`. Then `X` is `𝔉`-numerable. -/
theorem isFamilyNumerable_of_paracompactSpace [ParacompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {𝔉 : Set (Subgroup G)}
    (hX : ∀ x : X, stabilizer G x ∈ 𝔉) : IsFamilyNumerable 𝔉 X := by
  choose S hS using fun x : X => exists_isSlice_of_isFiniteDimRealLieGroup hG x
  let U (x : X) : SubMulAction G X := saturation G (S x)
  have hUo (x : X) : IsOpen (U x : Set X) := (hS x).isOpen_smul isOpen_univ
  choose r hr using fun x => (hS x).exists_retraction
  let q := fun x : X => (exists_orbit_toQuotient (G := G) x).some
  -- a partition of unity on the orbit space
  have := paracompactSpace_orbitRel_quotient (G := G) (X := X)
  have := t2Space_orbitRel_quotient (G := G) (X := X)
  let π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  have hπ : ∀ (g : G) x, π (g • x) = π x := fun g x => Quotient.sound ⟨g, rfl⟩
  have hπc : Continuous π := continuous_quotient_mk'
  have hπo : IsOpenMap π := isOpenMap_quotient_mk'_mul
  obtain ⟨t, ht⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun x => π '' (U x : Set X)) (fun x => hπo _ (hUo x)) fun y _ => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
      exact mem_iUnion.2 ⟨x, x, subset_saturation (S x) (hS x).mem, rfl⟩
  let ρ : PartitionOfUnity X X := {
    toFun i := (t i).comp ⟨π, hπc⟩
    locallyFinite' := t.locallyFinite.preimage_continuous hπc
    nonneg' i e := t.nonneg i (π e)
    sum_eq_one' e _ := t.sum_eq_one (mem_univ (π e))
    sum_le_one' e := t.sum_le_one (π e) }
  refine ⟨X, U, fun x => stabilizer G x, fun x y => q x (r x y), ρ, hUo, hX,
    fun x => (q x).continuous.comp (r x).continuous, fun x g y => ?_, fun x y hy => ?_,
    fun x g y => congrArg (t x) (hπ g y)⟩
  · exact (congrArg (q x) ((hr x).1 g y)).trans ((q x).map_smul g _)
  · obtain ⟨z, hz, hzy⟩ := ht x (subset_closure hy)
    obtain ⟨g, rfl⟩ : z ∈ orbit G y := Quotient.exact hzy
    simpa using (U x).smul_mem g⁻¹ hz

/-- **Urysohn's lemma for compact groups**: for a closed invariant subset `A` of a paracompact
Hausdorff `G`-space and an open set `V ⊇ A` there is an invariant function `u : X → [0, 1]` with
`u = 1` on `A` and `u = 0` outside `V`. -/
theorem exists_invariant_urysohn [ParacompactSpace X] {A V : Set X} (hA : IsClosed A)
    (hAG : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ u : C(X, ℝ), (∀ (g : G) x, u (g • x) = u x) ∧ (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, u x = 1) ∧ ∀ x ∉ V, u x = 0 := by
  let q : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  have := paracompactSpace_orbitRel_quotient (G := G) (X := X)
  have := t2Space_orbitRel_quotient (G := G) (X := X)
  have hd : Disjoint (q '' Vᶜ) (q '' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨a, ha', hax⟩
    obtain ⟨g, rfl⟩ : x ∈ orbit G a := Quotient.exact hax.symm
    exact hx (hAV (hAG g a ha'))
  obtain ⟨v, h0, h1, hv⟩ := exists_continuous_zero_one_of_isClosed
    (isClosedMap_orbitRel_mk _ hV.isClosed_compl) (isClosedMap_orbitRel_mk _ hA) hd
  have hq : Continuous q := continuous_quotient_mk'
  exact ⟨⟨fun x => v (q x), v.continuous.comp hq⟩,
    fun g x => congrArg v (show q (g • x) = q x from Quotient.sound ⟨g, rfl⟩), fun x => hv _,
    fun _ hx => h1 (mem_image_of_mem _ hx), fun _ hx => h0 (mem_image_of_mem _ hx)⟩

end TopComb
