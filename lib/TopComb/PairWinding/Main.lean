module

public import TopComb.PairWinding.Homology

/-!
# A common summand in first homology

For every board with two vacancies the inclusion maps a free direct
summand with one generator per pair isomorphically onto a direct
summand of the point space. The retractions are the winding numbers.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability
open scoped Classical

namespace TopComb.PairWinding

variable {n w h : ℕ}

/-- All integral pairwise winding numbers of an ordered point configuration. -/
def winding (n : ℕ) : First (Points n) →ₗ[ℤ] (Pair n → ℤ) :=
  LinearMap.pi number

/-- All windings after taking centers. -/
def readBoard (n w h : ℕ) : First (Squares n w h) →ₗ[ℤ] (Pair n → ℤ) :=
  (winding n).comp (induced (inclusion n w h))

variable (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h)

/-- One first homology class per pair. -/
def basis (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h) (a : Pair n) :
    First (Squares n w h) :=
  induced (turn (room a hn).some hw hh) generator

theorem entry (a b : Pair n) :
    readBoard n w h (basis hn hw hh a) b = if b = a then 1 else 0 := by
  change number b (induced _ (induced _ generator)) = _
  by_cases he : b = a
  · subst b
    rw [ite_eq_left rfl]
    exact own _ _ _
  rw [ite_eq_right he]
  exact others _ _ _ he

/-- Linear combination with a given finite family. -/
def combination {M : Type} [AddCommGroup M] [mod : Module ℤ M] (v : Pair n → M) :
    (Pair n → ℤ) →ₗ[ℤ] M where
  toFun c := ∑ a, c a • v a
  map_add' c d := by simp only [Pi.add_apply,add_zsmul,Finset.sum_add_distrib]
  map_smul' k c := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (mul_smul k (c i) (v i)).trans (int_smul_eq_zsmul mod k _).symm

/-- Realize prescribed integers by a linear combination of two-tile motions. -/
def lift (hn : n+2 ≤ w*h) (hw : 2 ≤ w) (hh : 2 ≤ h) :
    (Pair n → ℤ) →ₗ[ℤ] First (Squares n w h) :=
  combination (basis hn hw hh)

theorem left_inverse (c : Pair n → ℤ) :
    readBoard n w h (lift hn hw hh c) = c := by
  ext b
  change readBoard n w h (∑ a, c a • basis hn hw hh a) b = _
  simp [map_sum,Finset.sum_apply,entry]

theorem realize (c : Pair n → ℤ) :
    winding n (induced (inclusion n w h) (lift hn hw hh c)) = c :=
  left_inverse hn hw hh c

include hn hw hh in
theorem split :
    ∃ s : (Pair n → ℤ) →ₗ[ℤ] First (Squares n w h),
      (winding n).comp ((induced (inclusion n w h)).comp s) = LinearMap.id := by
  exact ⟨lift hn hw hh,LinearMap.ext (realize hn hw hh)⟩

theorem injective : Function.Injective (lift hn hw hh) ∧
    Function.Injective ((induced (inclusion n w h)).comp (lift hn hw hh)) :=
  ⟨Function.LeftInverse.injective (g := readBoard n w h) (left_inverse hn hw hh),
    Function.LeftInverse.injective (g := winding n) (realize hn hw hh)⟩

end TopComb.PairWinding
