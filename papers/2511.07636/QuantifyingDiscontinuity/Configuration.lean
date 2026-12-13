module

public import TopComb.Basic.Rep
public import TopComb.Index.Products.Hopf

/-!
# Configuration spaces and the sum-zero representation

The configuration space of two distinct points and the Euclidean sum-zero representation
used in Sections 3 and 4 of arXiv:2511.07636. The coordinate equivalence identifies the latter
with the representation used by the library's deleted-product obstructions.
-/

@[expose] public section

noncomputable section

open Set TopComb
open scoped BigOperators

namespace QuantifyingDiscontinuity

/-! The ordered configuration space `Conf₂ X` of two distinct points (Section 3.1 of
arXiv:2511.07636) and its swap are the library's `TopComb.Conf₂` and `TopComb.Conf₂.swap`. -/

namespace Conf₂

variable {X Y : Type*}

@[simp] theorem swap_val (z : Conf₂ X) : (Conf₂.swap z).1 = z.1.swap := rfl

@[simp] theorem swap_swap (z : Conf₂ X) : Conf₂.swap (Conf₂.swap z) = z := rfl

theorem continuous_swap [TopologicalSpace X] : Continuous (Conf₂.swap : Conf₂ X → Conf₂ X) :=
  (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _

theorem isometry_swap [MetricSpace X] : Isometry (Conf₂.swap : Conf₂ X → Conf₂ X) := by
  apply Isometry.of_dist_eq
  intro x y
  change max (dist x.1.2 y.1.2) (dist x.1.1 y.1.1) =
    max (dist x.1.1 y.1.1) (dist x.1.2 y.1.2)
  exact max_comm _ _

/-- An injection induces a function between ordered configuration spaces. -/
def map (f : X → Y) (hf : Function.Injective f) (z : Conf₂ X) : Conf₂ Y :=
  ⟨(f z.1.1, f z.1.2), fun h => z.2 (hf h)⟩

theorem continuous_map [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Function.Injective f) (hc : Continuous f) : Continuous (map f hf) :=
  ((hc.comp continuous_subtype_val.fst).prodMk
    (hc.comp continuous_subtype_val.snd)).subtype_mk _

@[simp] theorem map_swap (f : X → Y) (hf : Function.Injective f) (z : Conf₂ X) :
    map f hf (Conf₂.swap z) = Conf₂.swap (map f hf z) := rfl

end Conf₂

/-- Flattened Euclidean coordinates as a tuple of vectors. -/
def tupleCoords (r d : ℕ) :
    EuclideanSpace ℝ (Fin r × Fin d) ≃ₗ[ℝ] (Fin r → Fin d → ℝ) where
  toFun v i j := v (i, j)
  invFun v := WithLp.toLp 2 (fun ij => v ij.1 ij.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem tupleCoords_apply {r d : ℕ} (v : EuclideanSpace ℝ (Fin r × Fin d))
    (i : Fin r) (j : Fin d) : tupleCoords r d v i j = v (i, j) := rfl

theorem continuous_tupleCoords (r d : ℕ) : Continuous (tupleCoords r d) :=
  (tupleCoords r d).toContinuousLinearEquiv.continuous

theorem continuous_tupleCoords_symm (r d : ℕ) : Continuous (tupleCoords r d).symm :=
  (tupleCoords r d).symm.toContinuousLinearEquiv.continuous

/-- The sum-zero representation `W_r^{⊕d}` with its Euclidean inner product, as in
Section 4.1 of arXiv:2511.07636. -/
def SumZero (r d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin r × Fin d)) :=
  (TopComb.Wsub r d).comap (tupleCoords r d).toLinearMap

theorem mem_SumZero {r d : ℕ} {v : EuclideanSpace ℝ (Fin r × Fin d)} :
    v ∈ SumZero r d ↔ tupleCoords r d v ∈ W r d :=
  TopComb.mem_Wsub

theorem mem_SumZero_iff {r d : ℕ} {v : EuclideanSpace ℝ (Fin r × Fin d)} :
    v ∈ SumZero r d ↔ ∀ j, ∑ i, v (i, j) = 0 := by
  rw [mem_SumZero, mem_W_iff_forall]
  rfl

/-- The coordinate equivalence on the sum-zero subspaces. -/
def SumZero.coords (r d : ℕ) : SumZero r d ≃ₗ[ℝ] TopComb.Wsub r d where
  toFun v := ⟨tupleCoords r d v, v.2⟩
  invFun v := ⟨(tupleCoords r d).symm v, by
    change tupleCoords r d ((tupleCoords r d).symm v) ∈ TopComb.Wsub r d
    simp⟩
  left_inv v := by ext; rfl
  right_inv v := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_SumZero {r d : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℝ (SumZero r d) = d * (r - 1) := by
  rw [(SumZero.coords r d).finrank_eq, TopComb.finrank_Wsub hr, Nat.mul_comm]

end QuantifyingDiscontinuity
