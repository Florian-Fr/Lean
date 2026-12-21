module

public import TopComb.GCW.FixedPoints

/-!
# Fixed point complexes as `WH`-complexes

T. tom Dieck, *Transformation Groups*, II(1.14) states that the fixed point set `X^H` of a
`G`-complex is a `WH`-complex, `WH = NH/H`. `TopComb.RelGCWComplex.fixedPoints` gives the
fixed point set as a complex for the normalizer `NH` inside `X`, on which `H` acts trivially. Here
`WH` acts on the space `X^H` (`TopComb.weylAction`), and a relative `NH`-complex lying in `X^H` is
a relative `WH`-complex in `X^H` with the same skeleta (`TopComb.RelGCWComplex.toWeyl`): an
`NH`-cell `NH/L × Dⁿ` with `H ≤ L` is the `WH`-cell `WH/(L/H) × Dⁿ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] (H : Subgroup G)

/-- The action of `WH = NH/H` on the fixed point set `X^H`, `n H • x = n • x`. -/
instance weylAction : MulAction (NormalizerQuotient H) (MulAction.fixedPoints H X) where
  smul w y := Quotient.liftOn' w (fun n ↦ ⟨(n : G) • (y : X),
      smul_mem_fixedPoints_subgroup_of_mem_normalizer n.2 y.2⟩) fun n n' hnn ↦ by
    have hk : ((n : G)⁻¹ * n' : G) ∈ H := by
      simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.1 hnn
    refine Subtype.ext ?_
    change (n : G) • (y : X) = (n' : G) • (y : X)
    rw [show (n' : G) = n * ((n : G)⁻¹ * n') by group, mul_smul,
      show ((n : G)⁻¹ * n') • (y : X) = y from y.2 ⟨_, hk⟩]
  one_smul y := Subtype.ext (one_smul G (y : X))
  mul_smul w w' y := by
    induction w using QuotientGroup.induction_on with | H n =>
    induction w' using QuotientGroup.induction_on with | H n' =>
    exact Subtype.ext (mul_smul (n : G) (n' : G) (y : X))

theorem weyl_smul_mk (n : Subgroup.normalizer (H : Set G)) (y : MulAction.fixedPoints H X) :
    ((((n : NormalizerQuotient H) • y : MulAction.fixedPoints H X)) : X) = (n : G) • (y : X) :=
  rfl

variable [TopologicalSpace G] [TopologicalSpace X]

namespace GCellAttachment

variable {A B : Set X} {n : ℕ}
  (c : GCellAttachment.{u, v, w} (Subgroup.normalizer (H : Set G)) A B n)

/-- The subgroup `H`, inside `NH`, fixes the cells of an `NH`-cell attachment lying in `X^H`. -/
theorem subgroupOf_le_isotropy (hB : B ⊆ MulAction.fixedPoints H X) (j : c.ι) :
    H.subgroupOf (Subgroup.normalizer (H : Set G)) ≤ c.isotropy j := by
  intro k hk
  have h1 : k • c.charMap j (CubeDisk.center n) = (1 : Subgroup.normalizer (H : Set G)) •
      c.charMap j (CubeDisk.center n) := by
    rw [one_smul]
    exact hB (c.charMap_mem j _) ⟨k, hk⟩
  have := (c.injective (by simp) (by simp) h1).2.2
  simpa using (c.isotropy j).inv_mem this

variable [IsTopologicalGroup G] in
/-- An `NH`-cell attachment in `X^H` as a `WH`-cell attachment in the space `X^H`. -/
def toWeyl (hB : B ⊆ MulAction.fixedPoints H X) (hF : IsClosed (MulAction.fixedPoints H X)) :
    GCellAttachment.{u, v, w} (NormalizerQuotient H) ((↑) ⁻¹' A : Set (MulAction.fixedPoints H X))
      ((↑) ⁻¹' B) n where
  ι := c.ι
  isotropy j := (c.isotropy j).map (QuotientGroup.mk' _)
  isClosed_isotropy j := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk (G := Subgroup.normalizer (H : Set G))
      (N := H.subgroupOf _)).isQuotientMap.isClosed_preimage]
    convert c.isClosed_isotropy j using 1
    ext m
    simp only [mem_preimage, SetLike.mem_coe, Subgroup.mem_map, QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨l, hl, hlm⟩
      have := QuotientGroup.eq.1 hlm
      simpa using (c.isotropy j).mul_mem hl (c.subgroupOf_le_isotropy H hB j this)
    · exact fun hm ↦ ⟨m, hm, rfl⟩
  charMap j := ⟨fun x ↦ ⟨c.charMap j x, hB (c.charMap_mem j x)⟩, by fun_prop⟩
  smul_charMap j w hw x := by
    obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.1 hw
    exact Subtype.ext (c.smul_charMap j l hl x)
  subset := preimage_mono c.subset
  smul_mem_base w a ha := by
    induction w using QuotientGroup.induction_on with
    | H m => exact c.smul_mem_base m _ ha
  smul_charMap_mem j w x := by
    induction w using QuotientGroup.induction_on with
    | H m => exact c.smul_charMap_mem j m x
  charMap_mem_base j x hx := c.charMap_mem_base j x hx
  charMap_notMem_base j x hx := c.charMap_notMem_base j x hx
  injective {j j' w w' x x'} hx hx' h := by
    induction w using QuotientGroup.induction_on with | H m =>
    induction w' using QuotientGroup.induction_on with | H m' =>
    obtain ⟨rfl, rfl, hk⟩ := c.injective hx hx' (congrArg Subtype.val h)
    exact ⟨rfl, rfl, Subgroup.mem_map.2 ⟨_, hk, by simp⟩⟩
  exists_eq y hy hyA := by
    obtain ⟨j, m, x, hx, h⟩ := c.exists_eq (y : X) hy hyA
    exact ⟨j, (m : NormalizerQuotient H), x, hx, Subtype.ext h⟩
  isClosed_of S hS hSA hS' := by
    have hT : IsClosed ((↑) '' S : Set X) := by
      refine c.isClosed_of _ (by rintro _ ⟨y, hy, rfl⟩; exact hS hy) ?_ fun j ↦ ?_
      · have : ((↑) '' S : Set X) ∩ A = (↑) '' (S ∩ (↑) ⁻¹' A) := by
          ext y
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hyA⟩
            exact ⟨y, ⟨hy, hyA⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, hyA⟩
        rw [this]
        exact hF.isClosedMap_subtype_val _ hSA
      · convert (hS' j).preimage (f := fun p : Subgroup.normalizer (H : Set G) × CubeDisk n ↦
          ((p.1 : NormalizerQuotient H), p.2)) (by fun_prop) using 1
        ext ⟨m, x⟩
        simp only [mem_ofPred_eq, mem_preimage, mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          convert hy
          exact Subtype.ext hyx.symm
        · intro h
          exact ⟨_, h, rfl⟩
    have : S = (↑) ⁻¹' ((↑) '' S : Set X) := (Subtype.val_injective.preimage_image S).symm
    rw [this]
    exact hT.preimage continuous_subtype_val

end GCellAttachment

namespace RelGCWComplex

variable [IsTopologicalGroup G] {C D : Set X}
  (K : RelGCWComplex (Subgroup.normalizer (H : Set G)) C D)

/-- A relative `NH`-complex lying in `X^H` is a relative `WH`-complex in the space `X^H`, with the
same skeleta. -/
@[simps]
def toWeyl (hC : C ⊆ MulAction.fixedPoints H X) (hF : IsClosed (MulAction.fixedPoints H X)) :
    RelGCWComplex (NormalizerQuotient H) ((↑) ⁻¹' C : Set (MulAction.fixedPoints H X))
      ((↑) ⁻¹' D) where
  skeletonLT m := (↑) ⁻¹' K.skeletonLT m
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment m := ((K.cells m).toWeyl H
    ((K.skeletonLT_subset (m + 1)).trans hC) hF).isGCellAttachment
  isClosed_base := K.isClosed_base.preimage continuous_subtype_val
  iUnion_skeletonLT := by rw [← preimage_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter S hS h := by
    have hT : IsClosed ((↑) '' S : Set X) := by
      refine K.isClosed_of_inter _ (by rintro _ ⟨y, hy, rfl⟩; exact hS hy) fun m ↦ ?_
      have : ((↑) '' S : Set X) ∩ K.skeletonLT m = (↑) '' (S ∩ (↑) ⁻¹' K.skeletonLT m) := by
        ext y
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hym⟩
          exact ⟨y, ⟨hy, hym⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hym⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, hym⟩
      rw [this]
      exact hF.isClosedMap_subtype_val _ (h m)
    have : S = (↑) ⁻¹' ((↑) '' S : Set X) := (Subtype.val_injective.preimage_image S).symm
    rw [this]
    exact hT.preimage continuous_subtype_val

end RelGCWComplex

end TopComb
