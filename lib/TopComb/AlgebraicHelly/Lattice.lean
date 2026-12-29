module

public import TopComb.AlgebraicHelly.Discrete
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! # Lattice points, translates and parity -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {d : ℕ}

/-- Coordinate inclusion of the integer lattice. -/
def grid (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i

/-- The integer lattice. -/
def lattice (d : ℕ) := Set.range (grid (d := d))

/-- Closure shared by translates of subgroups. -/
def Coset {V : Type} [AddCommGroup V] (A : Set V) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x - y + z ∈ A

/-- Real image of a translated integer sublattice. -/
def translate (L : AddSubgroup (Fin d → ℤ)) (o : Fin d → ℤ) :=
  (fun z => grid (o + z)) '' (L : Set (Fin d → ℤ))

theorem translate_coset (L : AddSubgroup (Fin d → ℤ)) (o : Fin d → ℤ) :
    Coset (translate L o) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  refine ⟨x-y+z,L.add_mem (L.sub_mem hx hy) hz,?_⟩
  ext i
  simp only [grid,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  abel

theorem discrete_grid {S : Set (Fin d → ℝ)} (hS : S ⊆ lattice d) : DiscreteSet S := by
  intro K hk
  have hi (i : Fin d) : ∃ a b : ℤ, ∀ z : Fin d → ℤ, grid z ∈ K → z i ∈ Set.Icc a b := by
    have hc := hk.image (continuous_apply i)
    obtain ⟨a,ha⟩ := hc.bddBelow
    obtain ⟨b,hb⟩ := hc.bddAbove
    refine ⟨⌊a⌋,⌈b⌉,fun z hz => ⟨Int.cast_le (R := ℝ) |>.mp ?_,
      Int.cast_le (R := ℝ) |>.mp ?_⟩⟩
    · exact (Int.floor_le a).trans (ha ⟨_,hz,rfl⟩)
    · exact le_trans (hb ⟨_,hz,rfl⟩) (Int.le_ceil b)
  choose a b hab using hi
  refine ((Set.Finite.pi' (fun i => Set.finite_Icc (a i) (b i))).image grid).subset ?_
  rintro x ⟨hx,hk⟩
  obtain ⟨z,rfl⟩ := hS hx
  exact ⟨z,fun i => hab i z hk,rfl⟩

/-- Coordinate parity on the integer grid. -/
def parity (x : Fin d → ℝ) : Fin d → Fin 2 :=
  fun i => ⟨(⌊x i⌋ % 2).toNat,by omega⟩

theorem grid_mid {x y : Fin d → ℝ} (hx : x ∈ lattice d) (hy : y ∈ lattice d)
    (he : parity x = parity y) : midpoint ℝ x y ∈ lattice d := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  refine ⟨fun i => (x i + y i) / 2,?_⟩
  ext i
  have h := congrArg Fin.val (congrFun he i)
  simp only [parity,grid,Int.floor_intCast] at h
  have hi : (x i + y i) / 2 + (x i + y i) / 2 = x i + y i := by omega
  have h' := congrFun (midpoint_add_self ℝ (grid x) (grid y)) i
  simp only [Pi.add_apply,grid] at h' ⊢
  have hh := congrArg (Int.cast (R := ℝ)) hi
  simp only [Int.cast_add] at hh
  linarith only [h',hh]

end TopComb.AlgebraicHelly
