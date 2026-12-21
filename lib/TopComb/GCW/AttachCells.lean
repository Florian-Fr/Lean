module

public import TopComb.GCW.Adjunction
public import TopComb.GCW.CellAttachment

/-!
# Attaching equivariant cells to a `G`-space

T. tom Dieck, *Transformation Groups*, II(1.3): for a locally compact group `G`, a `G`-space `A`,
closed subgroups `H_j` and `G`-maps `G/H_j × S^{n-1} → A`, the pushout of `G`-spaces attaching the
cells `G/H_j × Dⁿ` exists, the map from `A` is a closed embedding, and the result is a
`TopComb.GCellAttachment` with the given attaching maps
(`TopComb.exists_gCellAttachment_adjunction`).

The attaching maps are given in adjoint form, as maps `ψ_j : S^{n-1} → A^{H_j}` (p. 97). The
pushout is the adjunction space `A ∪_ψ ∐_j G/H_j × Dⁿ` (`TopComb.AdjunctionSpace`) of the disjoint
union of the cells (`TopComb.CellSum`) along its boundary, the image of `∐_j G/H_j × S^{n-1}`
(`TopComb.CellBoundary`); `G` acts on the cells through the factors `G/H_j`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

namespace TopComb

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {ι : Type u} (H : ι → Subgroup G) (n : ℕ)

/-- The disjoint union `∐_j G/H_j × Dⁿ` of equivariant cells. -/
abbrev CellSum : Type u := Σ j, (G ⧸ H j) × CubeDisk n

/-- The disjoint union `∐_j G/H_j × S^{n-1}` of their boundaries. -/
abbrev CellBoundary : Type u := Σ j, (G ⧸ H j) × sphere (0 : Fin n → ℝ) 1

/-- `G` acts on the cells through the factors `G/H_j`. -/
instance : MulAction G (CellSum H n) where
  smul g q := ⟨q.1, (g • q.2.1, q.2.2)⟩
  one_smul := by
    rintro ⟨j, a, x⟩
    exact congrArg (fun a ↦ (⟨j, (a, x)⟩ : CellSum H n)) (one_smul G a)
  mul_smul g g' := by
    rintro ⟨j, a, x⟩
    exact congrArg (fun a ↦ (⟨j, (a, x)⟩ : CellSum H n)) (mul_smul g g' a)

omit [TopologicalSpace G] in
theorem CellSum.smul_mk (g : G) (j : ι) (a : G ⧸ H j) (x : CubeDisk n) :
    g • (⟨j, (a, x)⟩ : CellSum H n) = ⟨j, (g • a, x)⟩ := rfl

instance [IsTopologicalGroup G] : ContinuousSMul G (CellSum H n) := by
  refine ⟨continuous_prod_sigma_iff.2 fun j ↦ ?_⟩
  change Continuous fun p : G × ((G ⧸ H j) × CubeDisk n) ↦
    (⟨j, (p.1 • p.2.1, p.2.2)⟩ : Σ j, (G ⧸ H j) × CubeDisk n)
  exact continuous_sigmaMk.comp ((continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

/-- The inclusion of the boundaries into the cells. -/
def CellBoundary.incl (q : CellBoundary H n) : CellSum H n :=
  ⟨q.1, (q.2.1, ⟨q.2.2, sphere_subset_closedBall q.2.2.2⟩)⟩

theorem CellBoundary.isEmbedding_incl : IsEmbedding (CellBoundary.incl H n) := by
  have : CellBoundary.incl H n = (Sigma.map (id : ι → ι) fun j ↦
      Prod.map (id : G ⧸ H j → G ⧸ H j) (Set.inclusion (sphere_subset_closedBall
        (x := (0 : Fin n → ℝ)) (ε := 1))) : CellBoundary H n → CellSum H n) := by
    funext q
    rfl
  rw [this]
  refine (isEmbedding_sigmaMap (f₁ := id)
    (σ := fun j ↦ (G ⧸ H j) × sphere (0 : Fin n → ℝ) 1) (τ := fun j ↦ (G ⧸ H j) × CubeDisk n)
    Function.injective_id).2 fun j ↦ ?_
  exact IsEmbedding.id.prodMap (IsEmbedding.inclusion sphere_subset_closedBall)

omit [TopologicalSpace G] in
theorem CellBoundary.range_incl :
    range (CellBoundary.incl H n) =
      {q : CellSum H n | ‖((q.2.2 : CubeDisk n) : Fin n → ℝ)‖ = 1} := by
  ext ⟨j, a, x⟩
  constructor
  · rintro ⟨⟨j', a', s⟩, h⟩
    rw [← h]
    exact mem_sphere_zero_iff_norm.1 s.2
  · intro h
    exact ⟨⟨j, a, ⟨x, mem_sphere_zero_iff_norm.2 h⟩⟩, rfl⟩

variable [IsTopologicalGroup G] {A : Type u} [TopologicalSpace A] [MulAction G A]
  [ContinuousSMul G A]

/-- The attaching map `∐_j G/H_j × S^{n-1} → A, (gH_j, s) ↦ g • ψ_j s`. -/
def attachingMap (ψ : ι → C(sphere (0 : Fin n → ℝ) 1, A))
    (hψ : ∀ j, ∀ h ∈ H j, ∀ s, h • ψ j s = ψ j s) (q : CellBoundary H n) : A :=
  Quotient.liftOn' q.2.1 (fun g ↦ g • ψ q.1 q.2.2) fun g g' hgg' ↦ by
    have : g⁻¹ * g' ∈ H q.1 := QuotientGroup.leftRel_apply.1 hgg'
    change g • ψ q.1 q.2.2 = g' • ψ q.1 q.2.2
    conv_lhs => rw [← hψ _ _ this q.2.2, smul_smul, mul_inv_cancel_left]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G A] in
theorem attachingMap_mk (ψ : ι → C(sphere (0 : Fin n → ℝ) 1, A))
    (hψ : ∀ j, ∀ h ∈ H j, ∀ s, h • ψ j s = ψ j s) (j : ι) (g : G) (s : sphere (0 : Fin n → ℝ) 1) :
    attachingMap H n ψ hψ ⟨j, ((g : G ⧸ H j), s)⟩ = g • ψ j s := rfl

theorem continuous_attachingMap (ψ : ι → C(sphere (0 : Fin n → ℝ) 1, A))
    (hψ : ∀ j, ∀ h ∈ H j, ∀ s, h • ψ j s = ψ j s) : Continuous (attachingMap H n ψ hψ) := by
  refine continuous_sigma fun j ↦ ?_
  refine (QuotientGroup.isOpenQuotientMap_mk.prodMap
    (IsOpenQuotientMap.id (X := sphere (0 : Fin n → ℝ) 1))).continuous_comp_iff.1 ?_
  exact continuous_fst.smul ((ψ j).continuous.comp continuous_snd)

variable [LocallyCompactSpace G]

/-- **tom Dieck II(1.3).** Attaching the cells `G/H_j × Dⁿ` (closed `H_j`) to a `G`-space `A`
along attaching maps `S^{n-1} → A^{H_j}`: there is a `G`-space `Z` with a closed equivariant
embedding `i : A → Z` such that `Z` is obtained from `i(A)` by attaching the cells, with the
given attaching maps. -/
theorem exists_gCellAttachment_adjunction (hH : ∀ j, IsClosed (H j : Set G))
    (ψ : ι → C(sphere (0 : Fin n → ℝ) 1, A)) (hψ : ∀ j, ∀ h ∈ H j, ∀ s, h • ψ j s = ψ j s) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction G Z) (_ : ContinuousSMul G Z)
      (i : C(A, Z)), (∀ (g : G) a, i (g • a) = g • i a) ∧ IsClosedEmbedding i ∧
      ∃ (c : GCellAttachment.{u, u, u} G (range i) univ n) (e : ι ≃ c.ι),
        ∀ j, c.isotropy (e j) = H j ∧ ∀ s : sphere (0 : Fin n → ℝ) 1,
          c.charMap (e j) ⟨s, sphere_subset_closedBall s.2⟩ = i (ψ j s) := by
  set hemb := CellBoundary.isEmbedding_incl H n
  set Sb := range (CellBoundary.incl H n)
  let f : Sb → A := attachingMap H n ψ hψ ∘ hemb.toHomeomorph.symm
  have hf : Continuous f := (continuous_attachingMap H n ψ hψ).comp
    hemb.toHomeomorph.symm.continuous
  have hfq : ∀ q : CellBoundary H n, f ⟨_, ⟨q, rfl⟩⟩ = attachingMap H n ψ hψ q := fun q ↦ by
    simp only [f, Function.comp_apply]
    rw [hemb.toHomeomorph_symm_apply]
  have hSbG : ∀ (g : G), ∀ q ∈ Sb, g • q ∈ Sb := by
    rintro g _ ⟨⟨j, a, s⟩, rfl⟩
    exact ⟨⟨j, g • a, s⟩, rfl⟩
  have hglue : AdjunctionSpace.IsEquivariantGluing G Sb f := by
    refine ⟨hSbG, ?_⟩
    rintro g ⟨_, ⟨⟨j, a, s⟩, rfl⟩⟩
    have h1 : (⟨g • CellBoundary.incl H n ⟨j, a, s⟩, hSbG g _ ⟨_, rfl⟩⟩ : Sb) =
        ⟨_, ⟨⟨j, g • a, s⟩, rfl⟩⟩ := rfl
    rw [h1, hfq, hfq]
    induction a using QuotientGroup.induction_on with
    | H g' =>
      change attachingMap H n ψ hψ ⟨j, ((g * g' : G) : G ⧸ H j), s⟩ = _
      rw [attachingMap_mk, attachingMap_mk, mul_smul]
  have hSbeq : Sb = _ := CellBoundary.range_incl H n
  have hSb : IsClosed Sb := by
    rw [hSbeq]
    refine isClosed_sigma_iff.2 fun j ↦ ?_
    exact isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  have hmem : ∀ (j : ι) (a : G ⧸ H j) (x : CubeDisk n),
      (⟨j, (a, x)⟩ : CellSum H n) ∈ Sb ↔ ‖(x : Fin n → ℝ)‖ = 1 := fun j a x ↦ by
    rw [hSbeq]
    rfl
  let := AdjunctionSpace.mulAction hglue
  have hcs : ContinuousSMul G (AdjunctionSpace Sb f) := AdjunctionSpace.continuousSMul hglue
  let i : C(A, AdjunctionSpace Sb f) := ⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩
  have hi : IsClosedEmbedding i := AdjunctionSpace.isClosedEmbedding_inr hSb hf
  have hcellc : ∀ j : ι,
      Continuous fun x : CubeDisk n ↦ (⟨j, ((1 : G) : G ⧸ H j), x⟩ : CellSum H n) :=
    fun j ↦ continuous_sigmaMk.comp (continuous_const.prodMk continuous_id)
  let φ : ι → C(CubeDisk n, AdjunctionSpace Sb f) := fun j ↦
    ⟨fun x ↦ AdjunctionSpace.inl (⟨j, ((1 : G) : G ⧸ H j), x⟩ : CellSum H n),
      AdjunctionSpace.continuous_inl.comp (hcellc j)⟩
  have hsmulφ : ∀ (j : ι) (g : G) (x : CubeDisk n),
      g • φ j x = AdjunctionSpace.inl (⟨j, ((g : G) : G ⧸ H j), x⟩ : CellSum H n) := by
    intro j g x
    change AdjunctionSpace.inl (g • (⟨j, ((1 : G) : G ⧸ H j), x⟩ : CellSum H n)) = _
    rw [CellSum.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  let c : GCellAttachment.{u, u, u} G (range i) univ n :=
    { ι := ι
      isotropy := H
      isClosed_isotropy := hH
      charMap := φ
      smul_charMap := fun j h hh x ↦ by
        rw [hsmulφ]
        congr 3
        exact (QuotientGroup.eq.2 (by simpa using hh)).symm
      subset := subset_univ _
      smul_mem_base := by
        rintro g _ ⟨a, rfl⟩
        exact ⟨g • a, (AdjunctionSpace.smul_inr hglue g a).symm⟩
      smul_charMap_mem := fun _ _ _ ↦ trivial
      charMap_mem_base := fun j x hx ↦
        ⟨_, (AdjunctionSpace.inl_eq_inr_of_mem ((hmem j _ x).2 hx)).symm⟩
      charMap_notMem_base := fun j x hx h ↦
        hx.ne ((hmem j _ x).1 (AdjunctionSpace.inl_mem_range_inr_iff.1 h))
      injective := fun {j j' g g' x x'} hx hx' h ↦ by
        rw [hsmulφ, hsmulφ, AdjunctionSpace.inl_eq_inl_iff fun h' ↦ hx.ne ((hmem j _ x).1 h'),
          Sigma.mk.inj_iff] at h
        obtain ⟨rfl, h⟩ := h
        simp only [heq_eq_eq, Prod.mk.injEq] at h
        exact ⟨rfl, h.2, QuotientGroup.eq.1 h.1⟩
      exists_eq := fun y _ hy ↦ by
        rcases AdjunctionSpace.inl_or_inr y with ⟨⟨j, a, x⟩, rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
          have hx : ‖(x : Fin n → ℝ)‖ < 1 := (CubeDisk.norm_lt_one_or_eq_one x).resolve_right
            fun h ↦ hy (AdjunctionSpace.inl_mem_range_inr_iff.2 ((hmem j _ x).2 h))
          exact ⟨j, g, x, hx, hsmulφ j g x⟩
        · exact absurd ⟨y', rfl⟩ hy
      isClosed_of := fun S _ hSA hcell ↦ by
        rw [AdjunctionSpace.isClosed_iff]
        refine ⟨isClosed_sigma_iff.2 fun j ↦ ?_, ?_⟩
        · refine ((QuotientGroup.isOpenQuotientMap_mk.prodMap
            (IsOpenQuotientMap.id (X := CubeDisk n))).isQuotientMap.isClosed_preimage).1 ?_
          convert hcell j using 1
          ext p
          exact iff_of_eq (congrArg (· ∈ S) (hsmulφ j p.1 p.2).symm)
        · have : AdjunctionSpace.inr ⁻¹' S = AdjunctionSpace.inr ⁻¹' (S ∩ range i) := by
            ext y
            exact ⟨fun h ↦ ⟨h, y, rfl⟩, fun h ↦ h.1⟩
          rw [this]
          exact hSA.preimage AdjunctionSpace.continuous_inr }
  refine ⟨AdjunctionSpace Sb f, inferInstance, inferInstance, hcs, i,
    fun g a ↦ (AdjunctionSpace.smul_inr hglue g a).symm, hi, c, (Equiv.refl ι : ι ≃ c.ι),
    fun j ↦ ⟨rfl, fun s ↦ ?_⟩⟩
  change AdjunctionSpace.inl (CellBoundary.incl H n ⟨j, ((1 : G) : G ⧸ H j), s⟩) =
    AdjunctionSpace.inr (ψ j s)
  rw [AdjunctionSpace.inl_eq_inr_of_mem
    (show CellBoundary.incl H n ⟨j, ((1 : G) : G ⧸ H j), s⟩ ∈ Sb from ⟨_, rfl⟩), hfq,
    attachingMap_mk, one_smul]

end TopComb
