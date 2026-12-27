module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Algebra.Group.End

/-!
# Configurations with distinct points in the blocks of a partition

Let `π` be a partition of a set `ι`, given as an equivalence relation. The space
`blockConfiguration V π` consists of the families `x : ι → V` with `x i ≠ x j` for all `i ≠ j` in
the same block of `π`. It contains the space `InjTuple V ι` of all injective families, that is, the
ordered configuration space of `V` for the index set `ι`.

## Main definitions and results

* `blockConfigurationHomeomorph`: the space is the product of the configuration spaces of the
  blocks.
* `blockInclusion π`: the inclusion of the configuration space.
* `Blocks ι j`: the partitions of `ι` with `j` blocks, with the action of the permutations of `ι`.
* `permuteMap σ`: the homeomorphism `x ↦ x ∘ σ` of the configuration space, which extends to a
  map from the space of `π` to the space of `σ⁻¹ • π`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.ConfigurationCohomology

variable (V : Type) {ι : Type}

/-! ### The spaces -/

/-- The families of points of `V` for which the points in every block of the partition `π` are
pairwise distinct. -/
def blockConfiguration (π : Setoid ι) : Set (ι → V) := {x | ∀ i j, π i j → x i = x j → i = j}

variable (ι) in
/-- The ordered configuration space of `V` for the index set `ι`: the injective families. -/
abbrev InjTuple : Type := {x : ι → V // Function.Injective x}

variable {V} {π π' : Setoid ι}

theorem ne_of_mem_blockConfiguration {x : ι → V} (hx : x ∈ blockConfiguration V π) {i j : ι}
    (h : π i j) (hij : i ≠ j) : x i ≠ x j := fun h' => hij (hx i j h h')

theorem blockConfiguration_anti (h : π' ≤ π) : blockConfiguration V π ⊆ blockConfiguration V π' :=
  fun _ hx i j hij => hx i j (h hij)

theorem mem_blockConfiguration_top {x : ι → V} :
    x ∈ blockConfiguration V (⊤ : Setoid ι) ↔ Function.Injective x :=
  ⟨fun h _ _ => h _ _ trivial, fun h _ _ _ hij => h hij⟩

theorem mem_blockConfiguration_of_injective {x : ι → V} (hx : Function.Injective x)
    (π : Setoid ι) : x ∈ blockConfiguration V π := fun _ _ _ h => hx h

variable [TopologicalSpace V]

theorem continuous_reindex {κ : Type} {p : (ι → V) → Prop} (f : κ → ι) :
    Continuous fun x : Subtype p => fun k => x.1 (f k) :=
  continuous_pi fun k => (continuous_apply (f k)).comp continuous_subtype_val

/-- The configuration space is the space of the partition with one block. -/
def injTupleHomeomorph : InjTuple V ι ≃ₜ blockConfiguration V (⊤ : Setoid ι) where
  toFun x := ⟨x.1, mem_blockConfiguration_top.2 x.2⟩
  invFun x := ⟨x.1, mem_blockConfiguration_top.1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The inclusion of the configuration space in the space of a partition. -/
def blockInclusion (π : Setoid ι) : C(InjTuple V ι, blockConfiguration V π) :=
  ⟨fun x => ⟨x.1, mem_blockConfiguration_of_injective x.2 π⟩, by fun_prop⟩

theorem isOpen_blockConfiguration [Finite ι] [T2Space V] (π : Setoid ι) :
    IsOpen (blockConfiguration V π) := by
  have : blockConfiguration V π = ⋂ p : {p : ι × ι // π p.1 p.2 ∧ p.1 ≠ p.2},
      {x : ι → V | x p.1.1 ≠ x p.1.2} := by
    ext x
    simp only [blockConfiguration, mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
    exact ⟨fun h i j hij h' => hij.2 (h i j hij.1 h'), fun h i j hij h' =>
      by_contra fun hne => h i j ⟨hij, hne⟩ h'⟩
  rw [this]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_ne_fun (continuous_apply _) (continuous_apply _)

/-- **The space of a partition is the product of the configuration spaces of its blocks.** -/
def blockConfigurationHomeomorph (π : Setoid ι) :
    blockConfiguration V π ≃ₜ ∀ q : Quotient π, InjTuple V {i : ι // Quotient.mk π i = q} where
  toFun x q := ⟨fun i => x.1 i.1, fun i j h =>
    Subtype.ext (x.2 i.1 j.1 (Quotient.exact (i.2.trans j.2.symm)) h)⟩
  invFun y := ⟨fun i => (y (Quotient.mk π i)).1 ⟨i, rfl⟩, fun i j hij h => by
    have hq : Quotient.mk π i = Quotient.mk π j := Quotient.sound hij
    have h' : ∀ (q : Quotient π) (hi : Quotient.mk π i = q) (hj : Quotient.mk π j = q),
        (y q).1 ⟨i, hi⟩ = (y q).1 ⟨j, hj⟩ → i = j := fun q hi hj h =>
      congrArg Subtype.val ((y q).2 h)
    refine h' _ hq rfl (Eq.trans ?_ h)
    have : ∀ (q : Quotient π) (hi : Quotient.mk π i = q),
        (y q).1 ⟨i, hi⟩ = (y (Quotient.mk π i)).1 ⟨i, rfl⟩ := by
      rintro _ rfl
      rfl
    exact this _ hq⟩
  left_inv _ := rfl
  right_inv y := by
    funext q
    refine Subtype.ext (funext fun ⟨i, hi⟩ => ?_)
    subst hi
    rfl
  continuous_toFun := continuous_pi fun _ => (continuous_reindex _).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h : Continuous fun y : ∀ q : Quotient π, InjTuple V {i : ι // Quotient.mk π i = q} =>
      y (Quotient.mk π i) := continuous_apply _
    exact (continuous_apply (⟨i, rfl⟩ : {j : ι // Quotient.mk π j = Quotient.mk π i})).comp
      (continuous_subtype_val.comp h)

/-! ### Partitions with a given number of blocks -/

/-- The permutations of `ι` act on the partitions: `i` and `j` lie in the same block of `σ • π` if
`σ⁻¹ i` and `σ⁻¹ j` lie in the same block of `π`. -/
instance setoidAction : MulAction (Equiv.Perm ι) (Setoid ι) where
  smul σ π := π.comap ⇑σ⁻¹
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_setoid_apply (σ : Equiv.Perm ι) (π : Setoid ι) (i j : ι) :
    (σ • π) i j ↔ π (σ⁻¹ i) (σ⁻¹ j) := Iff.rfl

theorem smul_setoid_apply_apply (σ : Equiv.Perm ι) (π : Setoid ι) (i j : ι) :
    (σ • π) (σ i) (σ j) ↔ π i j := by simp [smul_setoid_apply]

/-- The blocks of `σ • π` are the images of the blocks of `π`. -/
def quotientSmulEquiv (σ : Equiv.Perm ι) (π : Setoid ι) : Quotient π ≃ Quotient (σ • π) :=
  Quotient.congr σ fun i j => (smul_setoid_apply_apply σ π i j).symm

variable (ι) in
/-- The partitions of `ι` with `j` blocks. -/
abbrev Blocks (j : ℕ) : Type := {π : Setoid ι // Nat.card (Quotient π) = j}

/-- The permutations of `ι` act on the partitions with `j` blocks. -/
instance blocksAction (j : ℕ) : MulAction (Equiv.Perm ι) (Blocks ι j) where
  smul σ π := ⟨σ • π.1, (Nat.card_congr (quotientSmulEquiv σ π.1)).symm.trans π.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem coe_smul_blocks {j : ℕ} (σ : Equiv.Perm ι) (π : Blocks ι j) : (σ • π).1 = σ • π.1 := rfl

/-! ### Permutations -/

/-- The map `x ↦ x ∘ σ` of the configuration space. -/
def permuteMap (σ : Equiv.Perm ι) : C(InjTuple V ι, InjTuple V ι) :=
  ⟨fun x => ⟨x.1 ∘ σ, x.2.comp σ.injective⟩, (continuous_reindex _).subtype_mk _⟩

/-- The map `x ↦ x ∘ σ` from the space of the partition `σ • π` to the space of `π`. -/
def blockPermuteMap (σ : Equiv.Perm ι) (π : Setoid ι) :
    C(blockConfiguration V (σ • π), blockConfiguration V π) :=
  ⟨fun x => ⟨x.1 ∘ σ, fun i j hij h =>
    σ.injective (x.2 _ _ ((smul_setoid_apply_apply σ π i j).2 hij) h)⟩,
    (continuous_reindex _).subtype_mk _⟩

theorem blockPermuteMap_comp_blockInclusion (σ : Equiv.Perm ι) (π : Setoid ι) :
    (blockPermuteMap σ π).comp (blockInclusion (V := V) (σ • π)) =
      (blockInclusion π).comp (permuteMap σ) := rfl

/-- The map `x ↦ x ∘ σ` from the space of the partition `σ • π` to the space of `π` is a
homeomorphism. -/
def blockPermuteHomeomorph (σ : Equiv.Perm ι) (π : Setoid ι) :
    blockConfiguration V (σ • π) ≃ₜ blockConfiguration V π where
  toFun := blockPermuteMap σ π
  invFun x := ⟨x.1 ∘ ⇑σ⁻¹, fun _ _ hij h => σ⁻¹.injective (x.2 _ _ hij h)⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.1 (σ.apply_symm_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.1 (σ.symm_apply_apply i))
  continuous_toFun := (blockPermuteMap σ π).continuous
  continuous_invFun := (continuous_reindex _).subtype_mk _

/-! ### Change of the index set -/

/-- The space of a partition of `ι`, for the index set `κ ≃ ι`. -/
def blockReindex {κ : Type} (f : κ ≃ ι) (π : Setoid ι) :
    blockConfiguration V π ≃ₜ blockConfiguration V (π.comap f) where
  toFun x := ⟨x.1 ∘ f, fun _ _ hij h => f.injective (x.2 _ _ hij h)⟩
  invFun x := ⟨x.1 ∘ f.symm, fun i j hij h => f.symm.injective (x.2 _ _ (by
    simpa [Setoid.comap_rel] using hij) h)⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.1 (f.apply_symm_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.1 (f.symm_apply_apply i))
  continuous_toFun := (continuous_reindex _).subtype_mk _
  continuous_invFun := (continuous_reindex _).subtype_mk _

/-- The configuration space for the index set `κ ≃ ι`. -/
def injTupleReindex {κ : Type} (f : κ ≃ ι) : InjTuple V ι ≃ₜ InjTuple V κ where
  toFun x := ⟨x.1 ∘ f, x.2.comp f.injective⟩
  invFun x := ⟨x.1 ∘ f.symm, x.2.comp f.symm.injective⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.1 (f.apply_symm_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.1 (f.symm_apply_apply i))
  continuous_toFun := (continuous_reindex _).subtype_mk _
  continuous_invFun := (continuous_reindex _).subtype_mk _

end TopComb.ConfigurationCohomology
