module

public import TopComb.SimonProductTverberg.Dimensions
public import TopComb.Prescribable.Exact

@[expose] public section

/-!
# Tensor hulls of rectangular grid partitions

Simon, arXiv:2608.02979v2, Corollary 1.6, for binary singleton factors covered by the
polynomial criterion. Barycentric coordinates are allowed to be zero, so faces can
be enlarged to complete partitions.
-/

noncomputable section

open Finset Set

namespace TopComb.SimonProductTverberg

variable {k d : ℕ} {n : Fin k → ℕ}

/-- The multi-affine extension of a point array to the Cartesian product of simplices.
The array itself is indexed by the grid of vertices. -/
def tensorEval (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ)
    (x : Ambient n) : Fin d → ℝ :=
  fun l => ∑ v, (∏ i, x i (v i)) * a v l

theorem continuous_tensorEval (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ) :
    Continuous (tensorEval a) :=
  continuous_pi fun _ => continuous_finsetSum _ fun v _ =>
    (continuous_finsetProd _ fun i _ =>
      (continuous_apply (v i)).comp (continuous_apply i)).mul continuous_const

/-- The tensor hull of the entries of the array in the rectangle of vertex sets sigma.
Using zero coordinates off sigma expresses the product of the barycentric weights in
the formula over the full grid without including contributions from outside the rectangle. -/
def tensorHull (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ)
    (σ : ∀ i, Finset (Fin (n i + 1))) : Set (Fin d → ℝ) :=
  tensorEval a '' {x | ∀ i, x i ∈ face (σ i)}

theorem tensorHull_mono (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ)
    {σ τ : ∀ i, Finset (Fin (n i + 1))} (h : ∀ i, σ i ⊆ τ i) :
    tensorHull a σ ⊆ tensorHull a τ :=
  Set.image_mono fun _ hx i => face_mono (h i) (hx i)

/-- The rectangular tensor hulls of a grid partition intersect. Each factor's two subsets
are disjoint, nonempty, and cover its whole vertex set. -/
theorem Admissible.tensor_partition
    (h : Admissible (fun _ => ZMod 2) d n)
    (a : (∀ i, Fin (n i + 1)) → Fin d → ℝ) :
    ∃ σ : ∀ i, ZMod 2 → Finset (Fin (n i + 1)),
      (∀ i b, (σ i b).Nonempty) ∧
      (∀ i, Disjoint (σ i 0) (σ i 1) ∧ σ i 0 ∪ σ i 1 = Finset.univ) ∧
      ∃ y, ∀ b : Fin k → ZMod 2, y ∈ tensorHull a (fun i => σ i (b i)) := by
  obtain ⟨σ, hn, hd, y, hy⟩ := h (tensorEval a) (continuous_tensorEval a).continuousOn
  let τ (i : Fin k) (b : ZMod 2) := if b = 0 then σ i 0 else (σ i 0)ᶜ
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hcases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hs (i : Fin k) (b : ZMod 2) : σ i b ⊆ τ i b := by
    rcases hcases b with rfl | rfl
    · simp [τ]
    · simp only [τ, one_ne_zero, ↓reduceIte]
      exact fun v hv => mem_compl.2 fun hv0 => (Finset.disjoint_left.mp (hd i 0 1 h01)) hv0 hv
  refine ⟨τ, fun i b => (hn i b).mono (hs i b), fun i => ?_, y, fun b => ?_⟩
  · simp [τ]
    exact disjoint_compl_right
  · exact tensorHull_mono a (fun i => hs i (b i)) (hy b)

/-- The paper's grid-array corollary for all tuples certified by the binary criterion. -/
theorem BinaryCriterion.tensor_partition {m : Fin k → ℕ}
    (h : BinaryCriterion m d)
    (a : (∀ i, Fin (m i + 2)) → Fin d → ℝ) :
    ∃ σ : ∀ i, ZMod 2 → Finset (Fin (m i + 2)),
      (∀ i b, (σ i b).Nonempty) ∧
      (∀ i, Disjoint (σ i 0) (σ i 1) ∧ σ i 0 ∪ σ i 1 = Finset.univ) ∧
      ∃ y, ∀ b : Fin k → ZMod 2, y ∈ tensorHull a (fun i => σ i (b i)) :=
  h.admissible.tensor_partition a

end TopComb.SimonProductTverberg
