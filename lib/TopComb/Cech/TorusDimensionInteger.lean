module

public import TopComb.Cech.TorusDimensionConnected

/-!
# Borel's formula in integer dimensions

The dimension function uses the value `−1` for an empty fixed space. The
stationary dimension can have this value as well. The sum below is finite
and omits precisely the zero summands.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open MulAction BorelFormula
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

/-- Dimension of a rational Čech sphere, with value `−1` on the empty space. -/
def dimension (X : Type*) [TopologicalSpace X] : ℤ :=
  if h : ∃ d, IsRatCohomologySphere X d then (h.choose : ℤ) else -1

theorem dimension_shift {d : ℕ} (h : ShiftedSphere X d) : dimension X = (d : ℤ) - 1 := by
  rcases h with ⟨rfl, he⟩ | ⟨j, rfl, hj⟩
  · have hn : ¬ ∃ d, IsRatCohomologySphere X d :=
      fun ⟨_, hh⟩ => not_nonempty_iff.mpr he (nonempty_of_isRatCohomologySphere hh)
    rw [dimension, dite_eq_right hn]
    simp
  have hh : ∃ d, IsRatCohomologySphere X d := ⟨j, hj⟩
  rw [dimension, dite_eq_left hh, hh.choose_spec.eq hj]
  omega

variable {k n r : ℕ} {m : Subtorus k →₀ ℕ} [MulAction (Fin k → Circle) X]

/-- The excess of the fixed dimension over the stationary dimension is
twice the multiplicity of the corresponding primitive weight. -/
theorem Table.drop (h : Table X n r m) (H : Subtorus k) :
    dimension (fixedPoints H.val X) - dimension (fixedPoints (Fin k → Circle) X) =
      2 * (m H : ℤ) := by
  rw [dimension_shift (h.piece H), dimension_shift h.stationary]
  omega

/-- The dimension test for membership of a principal linear ideal in the
factorization of the polynomial encoding the fixed dimensions. -/
theorem Table.ideal (h : Table X n r m) (H : Subtorus k) :
    dimension (fixedPoints (Fin k → Circle) X) < dimension (fixedPoints H.val X) ↔
      ∃ J ∈ m.support, Ideal.span {(torusForms k).s H} = Ideal.span {(torusForms k).s J} := by
  rw [← h.factor_iff H (h.piece H), dimension_shift (h.piece H), dimension_shift h.stationary]
  omega

/-- The integer dimension formula includes both possibilities for the
stationary space. -/
theorem Table.integer (h : Table X n r m) :
    (n : ℤ) - dimension (fixedPoints (Fin k → Circle) X) =
      ∑ H ∈ m.support, (dimension (fixedPoints H.val X) -
        dimension (fixedPoints (Fin k → Circle) X)) := by
  simp_rw [h.drop, dimension_shift h.stationary]
  have hs := congrArg (fun z : ℕ => (z : ℤ)) h.sum
  push_cast at hs
  omega

variable [T2Space X] [ContinuousSMul (Fin k → Circle) X] [ParacompactSpace X]

/-- Every connected subgroup gives the partial sum over the weight kernels
containing it. -/
theorem Table.integer_connected (h : Table X n r m) (hX : TorusFinitistic k X)
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (hS : IsRatCohomologySphere X n)
    (A : Subgroup (Fin k → Circle)) (hn : IsConnected (A : Set (Fin k → Circle))) :
    dimension (fixedPoints A X) - dimension (fixedPoints (Fin k → Circle) X) =
      ∑ H ∈ m.support with A ≤ H.val, (dimension (fixedPoints H.val X) -
        dimension (fixedPoints (Fin k → Circle) X)) := by
  simp_rw [h.drop, dimension_shift h.stationary, dimension_shift (h.connected hX hfin hS A hn)]
  push_cast
  omega

end TopComb.Cech.TorusDimension
