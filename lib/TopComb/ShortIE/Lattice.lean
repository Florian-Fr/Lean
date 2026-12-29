module

public import TopComb.ShortIE.Measures
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-! # A lower bound on all inclusion-exclusion vectors

In the lattice construction for Theorem 1.2 of arXiv:1207.2591,
index the family by all nonbottom elements. Every intersection is
again a principal filter. The sum of the coefficients for intersections
supported at the top is forced by Möbius inversion.
-/

@[expose] public section
noncomputable section
namespace TopComb.ShortIE

open Finset IncidenceAlgebra

variable {P : Type*} [Lattice P] [BoundedOrder P]

/-- Nonbottom elements of the lattice. -/
abbrev Positive (P : Type*) [Lattice P] [BoundedOrder P] := {x : P // x ≠ ⊥}

/-- The indexed family of principal filters. -/
def principal (x : Positive P) : Set P := {y | x.val ≤ y}

theorem principal_injective : Function.Injective (principal (P := P)) := by
  intro x y he
  apply Subtype.ext
  have hx : x.val ∈ principal x := le_rfl
  have hy : y.val ∈ principal y := le_rfl
  rw [he] at hx
  rw [← he] at hy
  exact le_antisymm hy hx

variable [Fintype P] [DecidableEq P]

theorem index_mem {x : Positive P} {y : P} : x ∈ pattern principal y ↔ x.val ≤ y := by
  classical
  rw [pattern,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩

theorem row_nonempty (y : P) : (pattern principal y).Nonempty ↔ y ≠ ⊥ := by
  constructor
  · rintro ⟨x,hx⟩ rfl
    exact x.property (le_bot_iff.mp (index_mem.mp hx))
  exact fun h => ⟨⟨y,h⟩,index_mem.mpr le_rfl⟩

theorem principal_size (P : Type*) [Lattice P] [BoundedOrder P] [Fintype P] [DecidableEq P] :
    #(venn (principal (P := P))) + 1 = Fintype.card P := by
  let U := (univ : Finset P).erase ⊥
  have he : venn principal = U.image (pattern (principal (P := P))) := by
    ext A
    rw [mem_venn,mem_image]
    constructor
    · rintro ⟨ha,y,rfl⟩
      exact ⟨y,mem_erase.mpr ⟨(row_nonempty y).mp ha,mem_univ _⟩,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨(row_nonempty y).mpr (mem_erase.mp hy).1,y,rfl⟩
  have hi : Set.InjOn (pattern (principal (P := P))) U := by
    intro x hx y hy he
    have hx' : (⟨x,(mem_erase.mp hx).1⟩ : Positive P) ∈ pattern principal x :=
      index_mem.mpr le_rfl
    have hy' : (⟨y,(mem_erase.mp hy).1⟩ : Positive P) ∈ pattern principal y :=
      index_mem.mpr le_rfl
    rw [he] at hx'
    rw [← he] at hy'
    exact le_antisymm (index_mem.mp hx') (index_mem.mp hy')
  rw [he,card_image_iff.mpr hi,← card_univ]
  exact card_erase_add_one (mem_univ _)

variable [DecidableLE P] [LocallyFiniteOrder P]

omit [LocallyFiniteOrder P] in
private theorem row_sum {w : Finset (Positive P) → ℝ} (h : Valid (venn principal) w) (y : P) :
    ∑ T, (if T.sup Subtype.val ≤ y then w T else 0) = if y = ⊥ then 0 else 1 := by
  have he : (univ.filter fun T : Finset (Positive P) => T.sup Subtype.val ≤ y) =
      (pattern principal y).powerset := by
    ext T
    simp only [mem_filter,mem_univ,true_and,Finset.sup_le_iff,mem_powerset,subset_iff,index_mem]
  rw [← sum_filter,he]
  split
  next he =>
    have ht : pattern principal y = ∅ :=
      not_nonempty_iff_eq_empty.mp fun hn => (row_nonempty _).mp hn he
    simp [ht,h.1]
  next he => exact h.2 _ (mem_venn.mpr ⟨(row_nonempty _).mpr he,y,rfl⟩)

private theorem invert (x : P) :
    ∑ y, (if x ≤ y then mu ℝ y (⊤ : P) else 0) = if x = ⊤ then 1 else 0 := by
  have he : (univ.filter fun y => x ≤ y) = Icc x ⊤ := by ext; simp
  rw [← sum_filter,he,sum_Icc_mu_left]

/-- Every IE-vector for the principal filters has norm at least the
absolute value of the Möbius number of the lattice. -/
theorem lattice_bound [Nontrivial P] {w : Finset (Positive P) → ℝ}
    (h : Valid (venn principal) w) :
    |mu ℝ (⊥ : P) ⊤| ≤ ∑ T, |w T| := by
  have h₀ : ∑ y : P, mu ℝ y ⊤ = 0 := by
    simpa [show Icc (⊥ : P) ⊤ = univ by ext; simp] using sum_Icc_mu_left (𝕜 := ℝ) (⊥ : P) ⊤
  have he : ∑ T, w T * (if T.sup Subtype.val = ⊤ then 1 else 0) = -mu ℝ (⊥ : P) ⊤ := by
    simp_rw [← invert,mul_sum]
    rw [sum_comm]
    have aux (T : Finset (Positive P)) (y : P) :
        w T * (if T.sup Subtype.val ≤ y then mu ℝ y ⊤ else 0) =
          (if T.sup Subtype.val ≤ y then w T else 0) * mu ℝ y ⊤ := by split <;> simp
    simp_rw [aux,← sum_mul,row_sum h]
    have hu (y : P) : (if y = ⊥ then 0 else 1) * mu ℝ y ⊤ =
        mu ℝ y ⊤ - (if y = ⊥ then mu ℝ y ⊤ else 0) := by split <;> simp
    simp_rw [hu]
    simp [sum_sub_distrib,h₀]
  rw [← abs_neg,← he]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => by split <;> simp)

end TopComb.ShortIE
