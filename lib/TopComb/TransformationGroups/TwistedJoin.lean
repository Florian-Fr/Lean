module

public import TopComb.TransformationGroups.NumerableFamilies

/-!
# Milnor's countable join

The join of countably many copies of a space, as used by tom Dieck,
*Transformation Groups*, I(8.11). A point has finitely many positive weights summing
to one, with a label at each positive coordinate. The Milnor topology is the coarsest
making the weights continuous and the labels continuous on their domains of definition.
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

/-- Milnor's countable join of copies of `L`. -/
structure MilnorJoin (L : Type*) where
  weight : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ weight n
  finite : (support weight).Finite
  sum : HasSum weight 1
  label : ∀ n, 0 < weight n → L

namespace MilnorJoin

variable {L X K : Type*}

@[ext]
theorem ext {x y : MilnorJoin L} (hw : ∀ n, x.weight n = y.weight n)
    (hl : ∀ n hx hy, x.label n hx = y.label n hy) : x = y := by
  cases x
  cases y
  cases funext hw
  congr 1
  exact funext fun n => funext fun hn => hl n hn hn

theorem exists_pos (x : MilnorJoin L) : ∃ n, 0 < x.weight n := by
  by_contra! h
  have he : x.weight = 0 := funext fun n => le_antisymm (h n) (x.nonneg n)
  exact one_ne_zero (x.sum.unique (he.symm ▸ hasSum_zero))

section Topology

variable [TopologicalSpace L] [TopologicalSpace X]

/-- The Milnor topology, specified by its subbasis. -/
instance : TopologicalSpace (MilnorJoin L) :=
  TopologicalSpace.generateFrom {s | ∃ n : ℕ,
    (∃ U : Set ℝ, IsOpen U ∧ s = {x | x.weight n ∈ U}) ∨
    (∃ V : Set L, IsOpen V ∧ s = {x | ∃ h : 0 < x.weight n, x.label n h ∈ V})}

theorem continuous_weight (n : ℕ) : Continuous fun x : MilnorJoin L => x.weight n :=
  continuous_def.mpr fun U hU =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨n, .inl ⟨U, hU, rfl⟩⟩

theorem continuous_label (n : ℕ) :
    Continuous fun x : {x : MilnorJoin L // 0 < x.weight n} => x.val.label n x.2 := by
  refine continuous_def.mpr fun V hV => ?_
  have ho : IsOpen {x : MilnorJoin L | ∃ h : 0 < x.weight n, x.label n h ∈ V} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨n, .inr ⟨V, hV, rfl⟩⟩
  convert ho.preimage (continuous_subtype_val (p := fun x : MilnorJoin L => 0 < x.weight n)) using 1
  ext x
  exact ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩

theorem continuous {f : X → MilnorJoin L} (hw : ∀ n, Continuous fun x => (f x).weight n)
    (hl : ∀ n, Continuous fun x : {x : X // 0 < (f x).weight n} =>
      (f x.val).label n x.2) : Continuous f := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨n, (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)⟩
  · exact hU.preimage (hw n)
  · have ho : IsOpen {x : X | 0 < (f x).weight n} := isOpen_lt continuous_const (hw n)
    convert ho.isOpenMap_subtype_val _ (hV.preimage (hl n)) using 1
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩, by rintro ⟨⟨_, h⟩, hx, rfl⟩; exact ⟨h, hx⟩⟩

end Topology

variable [Group K] [MulAction K L]

instance : MulAction K (MilnorJoin L) where
  smul k x := { x with label := fun n h => k • x.label n h }
  one_smul x := by
    refine ext (fun _ => rfl) (fun n hx _ => ?_)
    exact one_smul K (x.label n hx)
  mul_smul k l x := by
    refine ext (fun _ => rfl) (fun n hx _ => ?_)
    exact mul_smul k l (x.label n hx)

@[simp] theorem weight_smul (k : K) (x : MilnorJoin L) (n : ℕ) :
    (k • x).weight n = x.weight n := rfl

theorem label_smul (k : K) (x : MilnorJoin L) (n : ℕ) (h : 0 < x.weight n) :
    (k • x).label n h = k • x.label n h := rfl

instance [TopologicalSpace K] [TopologicalSpace L] [ContinuousSMul K L] :
    ContinuousSMul K (MilnorJoin L) where
  continuous_smul := by
    apply continuous
    · exact fun n => (continuous_weight n).comp (f := Prod.snd) continuous_snd
    · intro n
      exact (continuous_fst.comp continuous_subtype_val).smul
        ((continuous_label n).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
          fun z => z.2))

end MilnorJoin

end TopComb
