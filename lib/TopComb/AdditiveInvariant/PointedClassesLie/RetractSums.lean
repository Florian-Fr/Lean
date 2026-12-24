module

public import TopComb.AdditiveInvariant.PointedClassesLie.DeltaGeneratedComplexes
public import TopComb.AdditiveInvariant.PointedClassesLie.DiskAttachment
public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitFiniteness

/-!
# Disjoint unions of copies of finitely many compact retracts

Let `G` be a compact Lie group. The `G`-space `T` is a *retract sum* if it is a disjoint union of
copies of finitely many compact `G`-ENRs; the number of copies is arbitrary. The orbits of the
`n`-cells of a `G`-complex with finitely many orbit types form such a space. The class is closed
under products, and its members are dominated by finite-dimensional `G`-complexes with finitely many
orbit types.

* `IsRetractSum G T`: the class;
* `IsRetractSum.prod`, `IsRetractSum.isBoundedlyDominated`: the two properties;
* `GCellAttachment.exists_retractSum`: the cells of an attachment, parametrized by a retract sum.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

/-- The `G`-space `T` is a disjoint union of copies of finitely many compact `G`-ENRs. -/
def IsRetractSum (G : Type) [Group G] [TopologicalSpace G] (T : Type) [TopologicalSpace T]
    [MulAction G T] : Prop :=
  ∃ (C : Type) (_ : Finite C) (N : C → Type) (_ : ∀ c, TopologicalSpace (N c))
    (_ : ∀ c, MulAction G (N c)) (_ : ∀ c, CompactSpace (N c) ∧ IsGENR G (N c))
    (J : Type) (κ : J → C) (e : T ≃ₜ Σ j, N (κ j)), ∀ (g : G) t, e (g • t) = g • e t

variable {G : Type} [Group G] [TopologicalSpace G] {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T']

/-- A compact `G`-ENR is a retract sum. -/
theorem IsGENR.isRetractSum [CompactSpace T] (h : IsGENR G T) : IsRetractSum G T :=
  ⟨Unit, inferInstance, fun _ ↦ T, inferInstance, inferInstance, fun _ ↦ ⟨inferInstance, h⟩, Unit,
    id, { toFun := fun t ↦ ⟨(), t⟩
          invFun := fun p ↦ p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := @continuous_sigmaMk Unit (fun _ ↦ T) _ ()
          continuous_invFun := continuous_sigma fun _ ↦ continuous_id }, fun _ _ ↦ rfl⟩

/-- A disjoint union of copies of finitely many compact `G`-ENRs is a retract sum. -/
theorem isRetractSum_sigma {C : Type} [Finite C] {N : C → Type} [∀ c, TopologicalSpace (N c)]
    [∀ c, MulAction G (N c)] [∀ c, CompactSpace (N c)] (h : ∀ c, IsGENR G (N c)) {J : Type}
    (κ : J → C) : IsRetractSum G (Σ j, N (κ j)) :=
  ⟨C, inferInstance, N, inferInstance, inferInstance, fun c ↦ ⟨inferInstance, h c⟩, J, κ,
    Homeomorph.refl _, fun _ _ ↦ rfl⟩

namespace IsRetractSum

/-- The action on a retract of such a sum is continuous. -/
theorem continuousSMul (h : IsRetractSum G T) : ContinuousSMul G T := by
  obtain ⟨C, _, N, _, _, hN, J, κ, e, he⟩ := h
  have h0 : ∀ c, ContinuousSMul G (N c) := fun c ↦ (hN c).2.continuousSMul
  have h1 : Continuous fun p : G × T ↦ e.symm (p.1 • e p.2) :=
    e.symm.continuous.comp (continuous_fst.smul (e.continuous.comp continuous_snd))
  exact ⟨h1.congr fun p ↦ by rw [← he, e.symm_apply_apply]⟩

/-- A retract of such a sum is delta-generated. -/
theorem deltaGeneratedSpace (h : IsRetractSum G T) : DeltaGeneratedSpace T := by
  obtain ⟨C, _, N, _, _, hN, J, κ, e, -⟩ := h
  have h0 : ∀ c, DeltaGeneratedSpace (N c) := fun c ↦ (hN c).2.isENR.deltaGeneratedSpace
  exact e.symm.isQuotientMap.isGeneratedBy

/-- A retract of such a sum is locally compact. -/
theorem locallyCompactSpace (h : IsRetractSum G T) : LocallyCompactSpace T := by
  obtain ⟨C, _, N, _, _, hN, J, κ, e, -⟩ := h
  have h0 : ∀ c, LocallyCompactSpace (N c) := fun c ↦ (hN c).2.isENR.locallyCompactSpace
  have h1 : LocallyCompactSpace (Σ j, N (κ j)) := by
    refine ⟨fun ⟨j, a⟩ U hU ↦ ?_⟩
    have hj := IsOpenEmbedding.sigmaMk (σ := fun j ↦ N (κ j)) (i := j)
    obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds (hj.continuous.continuousAt.preimage_mem_nhds hU)
    exact ⟨_, hj.isOpenMap.image_mem_nhds hV, image_subset_iff.2 hVU, hVc.image hj.continuous⟩
  exact e.isClosedEmbedding.locallyCompactSpace

/-- **Products of retract sums** are retract sums. -/
theorem prod [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsRetractSum G T) (h' : IsRetractSum G T') : IsRetractSum G (T × T') := by
  obtain ⟨C, _, N, _, _, hN, J, κ, e, he⟩ := h
  obtain ⟨C', _, N', _, _, hN', J', κ', e', he'⟩ := h'
  refine ⟨C × C', inferInstance, fun c ↦ N c.1 × N' c.2, inferInstance, inferInstance, fun c ↦
    have := (hN c.1).1
    have := (hN' c.2).1
    ⟨inferInstance, (hN c.1).2.prod hG (hN' c.2).2⟩, J × J', Prod.map κ κ',
    (e.prodCongr e').trans
      { toFun := fun p ↦ ⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩
        invFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun g t ↦ ?_⟩
  · refine continuous_prod_sigma_iff.2 fun j' ↦ ?_
    refine (continuous_prod_sigma_iff (W := N' (κ' j')) (F := fun p : N' (κ' j') × Σ j, N (κ j) ↦
      (⟨(p.2.1, j'), (p.2.2, p.1)⟩ : Σ j : J × J', N (κ j.1) × N' (κ' j.2))) |>.2
        fun j ↦ ?_).comp continuous_swap
    exact (@continuous_sigmaMk (J × J') (fun j ↦ N (κ j.1) × N' (κ' j.2)) _ (j, j')).comp
      continuous_swap
  · refine continuous_sigma fun j ↦ ?_
    exact ((@continuous_sigmaMk J (fun j ↦ N (κ j)) _ j.1).comp continuous_fst).prodMk
      ((@continuous_sigmaMk J' (fun j ↦ N' (κ' j)) _ j.2).comp continuous_snd)
  · have h1 : e.prodCongr e' (g • t) = (g • e t.1, g • e' t.2) := Prod.ext (he g _) (he' g _)
    exact (congrArg (fun p : (Σ j, N (κ j)) × Σ j, N' (κ' j) ↦
      (⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩ : Σ j : J × J', N (κ j.1) × N' (κ' j.2))) h1).trans rfl

/-- Retract sums are dominated by finite-dimensional `G`-complexes with finitely many orbit
types. -/
theorem isBoundedlyDominated [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsRetractSum G T) : IsBoundedlyDominated G T := by
  obtain ⟨C, _, N, _, _, hN, J, κ, e, he⟩ := h
  have := hG.isTopologicalGroup
  refine .of_dominated (GHomotopyEquivalent.of_homeomorph e he).gDominated
    (IsBoundedlyDominated.sigma (fun c ↦ ?_) κ)
  have := (hN c).1
  obtain ⟨E, _, _, _, K, i, r, hK, hri⟩ := (hN c).2.exists_finite_domination hG
  exact ⟨E, _, _, ⟨inferInstance, ⟨K, K.exists_skeletonLT_eq⟩,
    (K.isGENR_of_finite hG).finite_range_orbitTypeOf hG⟩, i, r, hri⟩

end IsRetractSum

/-! ### The cells of an attachment -/

/-- **The cells of an attachment.** Let `B` be obtained from `A` by attaching the cells
`G/H_j × Dⁿ` where the subgroups `H_j` represent only finitely many conjugacy classes. Then the
characteristic maps combine to a `G`-map `T × Dⁿ → X` for a retract sum `T`. -/
theorem GCellAttachment.exists_retractSum [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {A B : Set X} {n : ℕ}
    (c : GCellAttachment.{0, 0, 0} G A B n)
    (hfin : (range fun j ↦ OrbitType.mk (c.isotropy j)).Finite) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T) (_ : IsRetractSum G T)
      (k : GMap G (T × FixedDisk G n) X) (s : ∀ _ : c.ι, C(G, T)),
      (∀ j g (x : CubeDisk n), k.1 (s j g, x) = g • c.charMap j x) ∧ (∀ t, ∃ j g, s j g = t) ∧
        ∀ j g g', g⁻¹ * g' ∈ c.isotropy j → s j g = s j g' := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  let C := range fun j ↦ OrbitType.mk (c.isotropy j)
  have : Finite C := hfin
  choose r hr using fun a : C ↦ a.2
  let H (a : C) : Subgroup G := c.isotropy (r a)
  have hH (a : C) : IsClosed (H a : Set G) := c.isClosed_isotropy (r a)
  let κ : c.ι → C := fun j ↦ ⟨_, j, rfl⟩
  have hκ (j : c.ι) : ∃ a : G, (c.isotropy j).map (MulAut.conj a).toMonoidHom = H (κ j) :=
    orbitType_mk_eq_mk_iff.1 (hr (κ j)).symm
  choose u hu using hκ
  have hmem (j : c.ι) (g : G) : u j * g * (u j)⁻¹ ∈ H (κ j) ↔ g ∈ c.isotropy j := by
    rw [← hu j, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    group
  have hN (a : C) : IsGENR G (G ⧸ H a) := by
    have := hH a
    exact isGENR_of_isPretransitive hG
  let T := Σ j, G ⧸ H (κ j)
  have hrel (j : c.ι) (x : CubeDisk n) (g g' : G) (h : g⁻¹ * g' ∈ H (κ j)) :
      (g * u j) • c.charMap j x = (g' * u j) • c.charMap j x := by
    have h1 : (g * u j)⁻¹ * (g' * u j) ∈ c.isotropy j := by
      rw [← hmem]
      convert h using 1
      group
    have h2 := c.smul_charMap j _ h1 x
    rw [mul_smul, inv_smul_eq_iff] at h2
    exact h2.symm
  let K : T × FixedDisk G n → X := fun p ↦ Quotient.liftOn' p.1.2
    (fun g ↦ (g * u p.1.1) • c.charMap p.1.1 p.2) fun g g' h ↦
      hrel _ _ g g' (QuotientGroup.leftRel_apply.1 h)
  have hK (j : c.ι) (g : G) (x : CubeDisk n) :
      K (⟨j, (g : G ⧸ H (κ j))⟩, x) = (g * u j) • c.charMap j x := rfl
  have hKc : Continuous K := by
    have h : Continuous fun p : FixedDisk G n × T ↦ K (p.2, p.1) := by
      refine continuous_prod_sigma_iff.2 fun j ↦ ?_
      have hq : IsOpenQuotientMap (Prod.map id ((↑) : G → G ⧸ H (κ j)) :
          FixedDisk G n × G → FixedDisk G n × G ⧸ H (κ j)) :=
        IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
      refine hq.isQuotientMap.continuous_iff.2 ?_
      have h1 : Continuous fun p : FixedDisk G n × G ↦ c.charMap j p.1 :=
        (c.charMap j).continuous.comp continuous_fst
      have h2 : Continuous fun p : FixedDisk G n × G ↦ p.2 * u j :=
        continuous_snd.mul continuous_const
      exact h2.smul h1
    exact h.comp continuous_swap
  refine ⟨T, inferInstance, inferInstance, isRetractSum_sigma hN κ, ⟨⟨K, hKc⟩, ?_⟩,
    fun j ↦ ⟨fun g ↦ ⟨j, ((g * (u j)⁻¹ : G) : G ⧸ H (κ j))⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro g ⟨⟨j, a⟩, x⟩
    induction a using QuotientGroup.induction_on with | H a =>
    change ((g * a) * u j) • c.charMap j x = g • (a * u j) • c.charMap j x
    rw [mul_assoc, mul_smul]
  · exact (@continuous_sigmaMk _ (fun j ↦ G ⧸ H (κ j)) _ j).comp
      (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
  · intro j g x
    change ((g * (u j)⁻¹) * u j) • c.charMap j x = _
    rw [inv_mul_cancel_right]
  · rintro ⟨j, a⟩
    induction a using QuotientGroup.induction_on with | H a =>
    exact ⟨j, a * u j, congrArg (Sigma.mk j) (congrArg _ (mul_inv_cancel_right a (u j)))⟩
  · intro j g g' h
    refine congrArg (Sigma.mk j) (QuotientGroup.eq.2 ?_)
    rw [← hmem] at h
    convert h using 1
    group

end TopComb
