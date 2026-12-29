module

public import TopComb.OneAngle.Means
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# Constant inner products and dimension

Deleting one member of a set of distinct unit vectors with common inner product
leaves a linearly independent family. This version includes a negative common value.
-/

noncomputable section

namespace TopComb.OneAngle

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {P I K : Finset E}

/-- A spherical code with one permitted value above `-b`. -/
structure Code (a b : ℝ) (P : Finset E) : Prop where
  unit : ∀ x ∈ P, ‖x‖ = 1
  pair : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ⟪x, y⟫ ≤ -b ∨ ⟪x, y⟫ = a

lemma Code.mono (h : Code a b P) (s : I ⊆ P) : Code a b I :=
  ⟨fun x hx => h.unit x (s hx), fun x hx y hy => h.pair x (s hx) y (s hy)⟩

lemma Code.upper (h : Code a b P) (ha : -b ≤ a) :
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ⟪x, y⟫ ≤ a := by
  intro x hx y hy he
  exact (h.pair x hx y hy he).elim (fun l => l.trans ha) Eq.le

/-- A set with all off-diagonal inner products equal to `a`. -/
def Uniform (a : ℝ) (I : Finset E) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ⟪x, y⟫ = a

/-- A set with all off-diagonal inner products at most `-b`. -/
def Negative (b : ℝ) (K : Finset E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ⟪x, y⟫ ≤ -b

lemma maximal_uniform (a : ℝ) (P : Finset E) :
    ∃ I ⊆ P, Uniform a I ∧ ∀ x ∈ P, x ∉ I → ∃ i ∈ I, ⟪x, i⟫ ≠ a := by
  classical
  let parts := P.powerset.filter (Uniform a)
  have h : ∅ ∈ parts := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset P), by simp [Uniform]⟩
  obtain ⟨I, hI, hm⟩ := exists_max_image parts card ⟨∅, h⟩
  obtain ⟨hIP, hi⟩ := mem_filter.mp hI
  have si := mem_powerset.mp hIP
  refine ⟨I, si, hi, ?_⟩
  intro x hx nx
  by_contra! hn
  have u : Uniform a (insert x I) := by
    intro y hy z hz he
    rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz
    · exact (he rfl).elim
    · exact hn z hz
    · rw [real_inner_comm]
      exact hn y hy'
    · exact hi y hy' z hz he
  have le := hm (insert x I) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx si), u⟩)
  rw [card_insert_of_notMem nx] at le
  omega

/-- Deleting the base point `p` gives linearly independent vectors, detected by taking
inner products with their differences from `p`. -/
lemma Uniform.independent [DecidableEq E] (hi : Uniform a I) (hu : ∀ x ∈ I, ‖x‖ = 1)
    {p : E} (hp : p ∈ I) : LinearIndependent ℝ (fun x : I.erase p => (x : E)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨hne, hmem⟩ := mem_erase.mp i.property
  have d : ⟪(i : E), (i : E) - p⟫ ≠ 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu _ hmem]
    have pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, hu _ hmem, hu p hp] at pos
    linarith
  have h := congrArg (fun x : E => ⟪x, (i : E) - p⟫) hg
  rw [sum_inner, inner_zero_left, sum_eq_single i] at h
  · rw [real_inner_smul_left] at h
    exact (mul_eq_zero.mp h).resolve_right d
  · intro j _ hj
    obtain ⟨n, m⟩ := mem_erase.mp j.property
    rw [real_inner_smul_left, inner_sub_right, hi _ m _ hmem (Subtype.coe_injective.ne hj),
      hi _ m _ hp n, sub_self, mul_zero]
  · simp

lemma Uniform.card_le [Module.Finite ℝ E] (hi : Uniform a I) (hu : ∀ x ∈ I, ‖x‖ = 1) :
    I.card ≤ 2 * Module.finrank ℝ E := by
  classical
  by_cases h : I.Nonempty
  · obtain ⟨p, hp⟩ := h
    have hne : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hu p hp]; norm_num)
    let _ : Nontrivial E := ⟨p, 0, hne⟩
    have hli := (hi.independent hu hp).finset_card_le_finrank
    have hd := Module.finrank_pos (R := ℝ) (M := E)
    have hc := card_erase_add_one hp
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end TopComb.OneAngle
