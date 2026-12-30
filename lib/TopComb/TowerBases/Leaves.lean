module

public import TopComb.TowerBases.Edges
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finding leaves from the reduced incidence matrix

Every nonempty independent set of incidence columns has a row with exactly
one nonzero entry. A deleted row at the graveyard vertex is allowed. The
argument counts nonzero rows and entries and uses the total-coordinate
functional in the case of equality.
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

universe u

namespace TopComb.TowerBases.Leaf

variable {k : Type} [Field k] {I E V : Type u} [AddCommGroup V] [Module k V]
    (B : Basis I k V) (C : E → V)

/-- Edges incident to a row among the remaining edges. -/
def incident (S : Finset E) (i : I) := S.filter (fun e => B.coord i (C e) ≠ 0)

variable [Fintype I]

/-- Vertices incident to at least one surviving edge, excluding the deleted row. -/
def rows (S : Finset E) := univ.filter (fun i => (incident B C S i).Nonempty)

/-- Number of entries in one column after deleting the graveyard row. -/
def weight (v : V) := (univ.filter (fun i => B.coord i v ≠ 0)).card

theorem weight_single (j : I) : weight B (B j) = 1 := by
  have h : univ.filter (fun i => B.coord i (B j) ≠ 0) = {j} := by
    ext i
    by_cases he : j = i <;> simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, he,
      Ne.symm]
  rw [weight,h,card_singleton]

theorem weight_le {v : V} (h : Edge B v) : weight B v ≤ 2 := by
  rcases h with ⟨i,rfl⟩|⟨i,j,hi,rfl⟩
  · rw [weight_single]; exact Nat.le_succ _
  refine le_trans (card_le_card (t := {i,j}) ?_) (card_pair hi).le
  intro u hu
  by_contra hne
  have h₁ : i ≠ u := fun e => hne (by simp [e])
  have h₂ : j ≠ u := fun e => hne (by simp [e])
  exact (mem_filter.mp hu).2 (by
    simp [map_sub, Basis.coord_apply, Basis.repr_self, h₁, h₂])

theorem degree_sum (S : Finset E) :
    ∑ i ∈ rows B C S, (incident B C S i).card = ∑ e ∈ S, weight B (C e) := by
  unfold rows
  rw [sum_filter]
  have he (i : I) : (if (incident B C S i).Nonempty then (incident B C S i).card else 0) =
      (incident B C S i).card := by
    split
    · rfl
    · rename_i h
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  simp only [he]
  simp only [incident,weight,card_filter]
  rw [sum_comm]

theorem span_rows (S : Finset E) :
    Submodule.span k (Set.range (fun e : S => C e.val)) ≤
    Submodule.span k (Set.range (fun i : rows B C S => B i.val)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨e,rfl⟩
  refine Submodule.span_mono ?_ (B.mem_span_repr_support (C e.val))
  rintro _ ⟨i,hi,rfl⟩
  have hx : B.coord i (C e.val) ≠ 0 := Finsupp.mem_support_iff.mp hi
  exact ⟨⟨i,mem_filter.mpr ⟨mem_univ _,e.val,mem_filter.mpr ⟨e.property,hx⟩⟩⟩,rfl⟩

/-- If all incidence columns have two entries, their span omits every
individual basis vector, since their total coordinate sum is zero. -/
theorem deficient (S : Finset E) (he : ∀ e, Edge B (C e))
    (h : ∀ e ∈ S, weight B (C e) = 2) (i : I) :
    B i ∉ Submodule.span k (Set.range (fun e : S => C e.val)) := by
  let L := B.constr k (fun _ => (1 : k))
  have hz : Submodule.span k (Set.range (fun e : S => C e.val)) ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e,rfl⟩
    rcases he e.val with ⟨j,hj⟩|⟨j,l,_,hl⟩
    · have hw := h e.val e.property
      rw [hj,weight_single] at hw
      contradiction
    · apply LinearMap.mem_ker.mpr
      change L (C e.val) = 0
      rw [hl,map_sub,Basis.constr_basis,Basis.constr_basis,sub_self]
  intro hi
  have hx := LinearMap.mem_ker.mp (hz hi)
  rw [Basis.constr_basis] at hx
  exact one_ne_zero hx

/-- Existence of the next leaf for every nonempty remaining forest. -/
theorem exists_leaf (hi : LinearIndependent k C) (he : ∀ e, Edge B (C e))
    (S : Finset E) (hS : S.Nonempty) :
    ∃ i, (incident B C S i).card = 1 := by
  have hf := Module.Finite.of_basis B
  have hc := finrank_span_eq_card (hi.comp (fun e : S => e.val) Subtype.val_injective)
  have hr := finrank_span_eq_card
    (B.linearIndependent.comp (fun i : rows B C S => i.val) Subtype.val_injective)
  simp only [Function.comp_def, Fintype.card_coe] at hc hr
  have hm := Submodule.finrank_mono (span_rows B C S)
  rw [hc,hr] at hm
  by_contra! hn
  have hlow : (rows B C S).card * 2 ≤ ∑ e ∈ S, weight B (C e) := by
    rw [← degree_sum]
    calc
      _ = ∑ _i ∈ rows B C S, 2 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i h => ?_
        have := card_pos.mpr (mem_filter.mp h).2
        exact Nat.succ_le_of_lt (lt_of_le_of_ne this (Ne.symm (hn i)))
  have hhigh : ∑ e ∈ S, weight B (C e) ≤ S.card * 2 := by
    simpa using (sum_le_sum (s := S) (g := fun _ => 2)
      (fun e _ => weight_le B (he e)))
  have hall (e : E) (h : e ∈ S) : weight B (C e) = 2 := by
    by_contra hn'
    have hx := sum_lt_sum (s := S) (g := fun _ => 2)
      (fun e _ => weight_le B (he e)) ⟨e,h,lt_of_le_of_ne (weight_le B (he e)) hn'⟩
    simp only [sum_const,smul_eq_mul] at hx
    omega
  have hs := Submodule.eq_of_le_of_finrank_eq (span_rows B C S) (by rw [hc,hr]; omega)
  obtain ⟨i,h⟩ := card_pos.mp ((card_pos.mpr hS).trans_le hm)
  apply deficient B C S he hall i
  rw [hs]
  exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

end TopComb.TowerBases.Leaf
