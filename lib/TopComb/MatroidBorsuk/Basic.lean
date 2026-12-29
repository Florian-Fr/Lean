module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Matroid Borsuk numbers

The distance of two bases is the cardinality of their symmetric difference.
A partition is given by a map to a finite palette. The strict diameter
condition is equivalent, for finite matroids, to the requirement that
each same-color pair have a larger distance somewhere in the full family.

G. López-Campos, F. Meunier and J. L. Ramírez Alfonsín,
*Matroids, intersecting bases, and Borsuk property*, arXiv:2506.17082.
-/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid
open scoped Classical symmDiff

variable {α : Type*} {M : Matroid α} {n k : ℕ}

/-- The bases, as an indexing type for colorings. -/
abbrev Bases (M : Matroid α) := {B : Set α // M.IsBase B}

/-- Rank of a finite matroid. -/
noncomputable def rank (M : Matroid α) : ℕ := M.eRank.toNat

theorem card_base (B : Bases M) : B.val.ncard = rank M := by
  rw [ncard_def, B.property.encard_eq_eRank, rank]

/-- Hamming distance between the indicator vectors of two bases. -/
noncomputable def distance (A B : Bases M) : ℕ := (A.val ∆ B.val).ncard

/-- A matroid has two distinct disjoint bases. -/
def Separated (M : Matroid α) : Prop :=
  ∃ A B : Bases M, A ≠ B ∧ Disjoint A.val B.val

/-- Every pair of bases has a point in common. -/
def Intersecting (M : Matroid α) : Prop :=
  ∀ A B : Bases M, (A.val ∩ B.val).Nonempty

/-- A partition into at most `n` parts of strictly smaller diameter. -/
def Split (M : Matroid α) (n : ℕ) : Prop :=
  ∃ c : Bases M → Fin n, ∀ A B, c A = c B →
    ∃ C D : Bases M, distance A B < distance C D

/-- The Borsuk number, equal to infinity when no such partition exists. -/
noncomputable def number (M : Matroid α) : ℕ∞ :=
  if h : ∃ n, Split M n then Nat.find h else ⊤

theorem split_of_map {ι : Type*} [Finite ι] (hn : Nat.card ι ≤ n)
    (c : Bases M → ι) (hc : ∀ A B, c A = c B →
      ∃ C D : Bases M, distance A B < distance C D) : Split M n := by
  let e := (Finite.equivFin ι).toEmbedding.trans (Fin.castLEEmb hn)
  exact ⟨fun A => e (c A),fun A B he => hc A B (e.injective he)⟩

theorem Split.mono (h : Split M n) (hle : n ≤ k) : Split M k := by
  obtain ⟨c,hc⟩ := h
  exact split_of_map (by simpa using hle : Nat.card (Fin n) ≤ k) c hc

theorem number_le : number M ≤ n ↔ Split M n := by
  unfold number
  split
  · rename_i h
    rw [Nat.cast_le]
    exact ⟨fun hle => (Nat.find_spec h).mono hle, Nat.find_min' h⟩
  · rename_i h
    exact iff_of_false (not_le.mpr (ENat.natCast_lt_top n)) fun H => h ⟨n,H⟩

theorem number_single (h : Subsingleton (Bases M)) : number M = ⊤ := by
  have hnone : ¬ ∃ n, Split M n := by
    rintro ⟨n,c,hc⟩
    obtain ⟨B,hB⟩ := M.exists_isBase
    obtain ⟨C,D,hlt⟩ := hc ⟨B,hB⟩ ⟨B,hB⟩ rfl
    rw [h.elim C ⟨B,hB⟩,h.elim D ⟨B,hB⟩] at hlt
    exact lt_irrefl _ hlt
  rw [number, dite_eq_right hnone]

end TopComb.MatroidBorsuk
