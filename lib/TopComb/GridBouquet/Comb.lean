module

public import TopComb.GridWire.Basic
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contracting the comb in a rectangular grid

The bottom edge and every vertical wire form a closed contractible
subspace. Slide down the vertical wires, then along the bottom edge.
-/

@[expose] public section

noncomputable section

open TopComb.GridWire
open scoped unitInterval

namespace TopComb.GridBouquet

/-- The bottom horizontal wire together with all vertical wires. -/
def comb (p q : ℕ) : Set ↥(Wire p q) :=
  {x | x.val.2 = 0 ∨ ∃ i : ℕ, x.val.1 = i}

theorem closed (p q : ℕ) : IsClosed (comb p q) := by
  have he : comb p q = {x : Wire p q | x.val.2 = 0} ∪
      ⋃ i : Fin (p+1), {x : Wire p q | x.val.1 = i.val} := by
    ext x
    simp only [comb,Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi⟩
      have hp := x.property.1.1.2
      rw [hi] at hp
      exact ⟨⟨i,Nat.lt_succ_of_le (Nat.cast_le.mp hp)⟩,hi⟩
    rintro ⟨i,hi⟩
    exact ⟨i.val,hi⟩
  rw [he]
  exact (isClosed_eq continuous_subtype_val.snd continuous_const).union
    (isClosed_iUnion_of_finite fun _ => isClosed_eq continuous_subtype_val.fst continuous_const)

variable {p q : ℕ}

private theorem scale {a b : ℝ} (t : I) (h : 0 ≤ a ∧ a ≤ b) :
    0 ≤ (t : ℝ)*a ∧ (t : ℝ)*a ≤ b :=
  ⟨mul_nonneg t.property.1 h.1,(mul_le_of_le_one_left h.1 t.property.2).trans h.2⟩

private def bottom (q : ℕ) (r : ℝ) (h : 0 ≤ r ∧ r ≤ (p : ℝ)) : comb p q :=
  ⟨⟨(r,0),⟨h,le_rfl,Nat.cast_nonneg _⟩,.inr ⟨0,(Nat.cast_zero).symm⟩⟩,.inl rfl⟩

private def project (p q : ℕ) : C(↥(comb p q), ↥(comb p q)) where
  toFun x := bottom q x.val.val.1 x.val.property.1.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_val.fst.prodMk continuous_const

private def down (x : comb p q) (t : I) : comb p q := by
  have he : ((t : ℝ) * x.val.val.2 = 0 ∨ ∃ i : ℕ, x.val.val.1 = i) :=
    x.property.imp_left (fun h => by rw [h,mul_zero])
  refine ⟨⟨(x.val.val.1,(t : ℝ) * x.val.val.2),
    ⟨x.val.property.1.1,scale t x.val.property.1.2⟩,?_⟩,he⟩
  rcases he with h|h
  · exact .inr ⟨0,h.trans Nat.cast_zero.symm⟩
  exact .inl h

private def vertical (p q : ℕ) :
    (ContinuousMap.id ↥(comb p q)).Homotopy (project p q) where
  toFun z := down z.2 (σ z.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_snd.subtype_val.subtype_val.fst.prodMk
      (((unitInterval.continuous_symm.comp continuous_fst).subtype_val).mul
        continuous_snd.subtype_val.subtype_val.snd)
  map_zero_left x := Subtype.ext (Subtype.ext (by simp [down]))
  map_one_left x := Subtype.ext (Subtype.ext (by simp [down,project,bottom]))

private def horizontal (p q : ℕ) :
    (project p q).Homotopy
      (ContinuousMap.const _ (bottom q 0 ⟨le_rfl,Nat.cast_nonneg p⟩)) where
  toFun z := bottom q ((σ z.1 : ℝ)*z.2.val.val.1) (scale _ z.2.val.property.1.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (((unitInterval.continuous_symm.comp continuous_fst).subtype_val).mul
      continuous_snd.subtype_val.subtype_val.fst).prodMk continuous_const
  map_zero_left x := Subtype.ext (Subtype.ext (by simp [project,bottom]))
  map_one_left x := Subtype.ext (Subtype.ext (by simp [bottom]))

theorem tree (p q : ℕ) : ContractibleSpace ↥(comb p q) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨_,⟨(vertical p q).trans (horizontal p q)⟩⟩

end TopComb.GridBouquet
