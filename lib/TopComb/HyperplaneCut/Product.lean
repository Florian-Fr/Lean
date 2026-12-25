module

public import TopComb.HyperplaneCut.Transfers

@[expose] public section

/-!
# Transfers of cross products of configuration spaces

For finite sets `α` and `β` let the elements of `α ⊕ β` be coloured by the summand. The orbit space
of the pattern `block (sumColour α β)` is the product of the spaces of unordered configurations for
`α` and for `β` (`blockHomeomorph`). So `gysin_transfer_block` gives `gysin_transfer_product`: for
the map `separate` from the coloured configurations of points of `W` to the product of the two
configuration spaces and the transfer to the unordered configurations, `i_! ∘ tr ∘ separate^* = 0`.
-/

noncomputable section

open Set Topology TopCat TauCeti

namespace TopComb.HyperplaneCut

namespace Pattern

variable (α β : Type) (W : Type) [TopologicalSpace W]

/-- The colouring of a disjoint union by the summands. -/
def sumColour : α ⊕ β → ℕ := Sum.elim (fun _ ↦ 0) fun _ ↦ 1

variable {α β} in
theorem exists_sumCongr [Finite α] [Finite β] {g : Equiv.Perm (α ⊕ β)}
    (hg : g ∈ colourGroup (sumColour α β)) :
    ∃ (a : Equiv.Perm α) (b : Equiv.Perm β), g = Equiv.sumCongr a b := by
  have h : MapsTo g (range Sum.inl) (range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have h' := hg (Sum.inl i)
    cases e : g (Sum.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      rw [e] at h'
      exact absurd h' one_ne_zero
  obtain ⟨⟨a, b⟩, h₁⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h
  exact ⟨a, b, h₁.symm⟩

/-- A family of the pattern `block` consists of two configurations. -/
def blockConfHomeomorph : (block (sumColour α β)).Conf (ContinuousMap.id W) ≃ₜ
    (full α).Conf (ContinuousMap.id W) × (full β).Conf (ContinuousMap.id W) where
  toFun x := (⟨fun i ↦ x (.inl i), fun i j h ↦ x.2 _ _ ⟨fun e ↦ h (Sum.inl_injective e), rfl⟩⟩,
    ⟨fun i ↦ x (.inr i), fun i j h ↦ x.2 _ _ ⟨fun e ↦ h (Sum.inr_injective e), rfl⟩⟩)
  invFun z := ⟨Sum.elim z.1.1 z.2.1, by
    rintro (i | i) (j | j) ⟨h, h'⟩
    · exact z.1.2 i j fun e ↦ h (congrArg _ e)
    · exact absurd h' zero_ne_one
    · exact absurd h' one_ne_zero
    · exact z.2.2 i j fun e ↦ h (congrArg _ e)⟩
  left_inv x := Conf.ext fun i ↦ by cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h (i : α ⊕ β) := Conf.continuous_eval (P := block (sumColour α β))
      (s := ContinuousMap.id W) i
    exact (Conf.continuous_mk fun i ↦ h (.inl i)).prodMk (Conf.continuous_mk fun i ↦ h (.inr i))
  continuous_invFun := Conf.continuous_mk fun i ↦ by
    cases i with
    | inl i => exact (Conf.continuous_eval i).comp continuous_fst
    | inr i => exact (Conf.continuous_eval i).comp continuous_snd

/-- The map that separates the two colours. -/
def blockMap [Finite α] [Finite β] :
    C((block (sumColour α β)).Base W, (full α).Base W × (full β).Base W) where
  toFun := Quotient.lift (fun x ↦ Prod.map ((full α).proj _) ((full β).proj _)
    (blockConfHomeomorph α β W x)) fun x y (hxy : _ ∈ _) ↦ by
      obtain ⟨⟨g, hg⟩, rfl⟩ := hxy
      obtain ⟨a, b, rfl⟩ := exists_sumCongr hg
      exact Prod.ext (proj_eq_iff.2 ⟨⟨a, trivial⟩, rfl⟩) (proj_eq_iff.2 ⟨⟨b, trivial⟩, rfl⟩)
  continuous_toFun := Continuous.quotient_lift ((((full α).proj _).continuous.prodMap
    ((full β).proj _).continuous).comp (blockConfHomeomorph α β W).continuous) _

theorem bijective_blockMap [Finite α] [Finite β] : Function.Bijective (blockMap α β W) := by
  refine ⟨fun x y h ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := proj_surjective _ x
    obtain ⟨y, rfl⟩ := proj_surjective _ y
    obtain ⟨a, ha⟩ := proj_eq_iff.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := proj_eq_iff.1 (congrArg Prod.snd h)
    refine proj_eq_iff.2 ⟨⟨Equiv.sumCongr a.1 b.1, fun i ↦ by cases i <;> rfl⟩,
      Conf.ext fun i ↦ ?_⟩
    cases i with
    | inl i => exact congrArg (fun z ↦ z.1 i) ha
    | inr i => exact congrArg (fun z ↦ z.1 i) hb
  · obtain ⟨u, rfl⟩ := proj_surjective _ u
    obtain ⟨v, rfl⟩ := proj_surjective _ v
    exact ⟨(block (sumColour α β)).proj _ ((blockConfHomeomorph α β W).symm (u, v)), rfl⟩

theorem isOpenMap_blockMap [Finite α] [Finite β] : IsOpenMap (blockMap α β W) := by
  intro U hU
  have h : blockMap α β W '' U = Prod.map ((full α).proj _) ((full β).proj _) ''
      (blockConfHomeomorph α β W '' ((block (sumColour α β)).proj _ ⁻¹' U)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := proj_surjective _ x
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [h]
  exact ((isOpenQuotientMap_proj _ _).isOpenMap.prodMap (isOpenQuotientMap_proj _ _).isOpenMap) _
    ((blockConfHomeomorph α β W).isOpenMap _ (hU.preimage (ContinuousMap.continuous _)))

/-- **The orbit space of the pattern `block`** for two colours is the product of the spaces of
unordered configurations of the two colours. -/
def blockHomeomorph [Finite α] [Finite β] :
    (block (sumColour α β)).Base W ≃ₜ (full α).Base W × (full β).Base W :=
  (Equiv.ofBijective _ (bijective_blockMap α β W)).toHomeomorphOfContinuousOpen
    (blockMap α β W).continuous (isOpenMap_blockMap α β W)

/-- The map from the configurations with two colours to the pairs of a configuration of each
colour. -/
def separate [Finite α] [Finite β] :
    C((coloured (sumColour α β)).Base W, (full α).Base W × (full β).Base W) :=
  (blockMap α β W).comp
    (spaceMap (coloured_le_block (sumColour α β)) (ContinuousMap.id W) fun _ _ e ↦ e)

variable {α β} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] [T2Space W]
  [LocallyCompactSpace W]

local notation "𝔽₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- **The Gysin map vanishes on the transfers of the classes from the product.** Let
`q = separate α β W` be the map from the configurations with two colours to the product of the
spaces of unordered configurations and `tr` the transfer to the unordered configurations. Then
`i_!(tr(q^* v)) = 0` for all classes `v`. -/
theorem gysin_transfer_product {p m : ℕ} (hm : p + codim (α ⊕ β) = m)
    (v : (TopCat.of ((full α).Base W × (full β).Base W)).singularCohomology 𝔽₂ (ZMod 2) 𝔽₂ p) :
    (full (α ⊕ β)).gysin W hm (transfer (coloured_le_full (sumColour α β))
      (coloured_rel_full (sumColour α β)) (ContinuousMap.id W) p
        (TopCat.singularCohomologyMap (ofHom (separate α β W)) p v)) = 0 := by
  have h := gysin_transfer_block W (c := sumColour α β)
    ⟨.inl (Classical.arbitrary α), .inr (Classical.arbitrary β), zero_ne_one⟩ hm
    (TopCat.singularCohomologyMap (ofHom (blockMap α β W)) p v)
  have e := CategoryTheory.ConcreteCategory.congr_hom
    (TopCat.singularCohomologyMap_comp (R := 𝔽₂) (k := ZMod 2) (M := 𝔽₂)
      (ofHom (spaceMap (coloured_le_block (sumColour α β)) (ContinuousMap.id W) fun _ _ e ↦ e))
      (ofHom (blockMap α β W)) p) v
  exact (congrArg (fun x ↦ (full (α ⊕ β)).gysin W hm (transfer (coloured_le_full (sumColour α β))
    (coloured_rel_full (sumColour α β)) (ContinuousMap.id W) p x)) e).trans h

end Pattern

end TopComb.HyperplaneCut
