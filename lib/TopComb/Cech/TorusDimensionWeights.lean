module

public import TopComb.Cech.TorusDimensionFormula
public import TopComb.Cohomology.BorelFormulaSubtori

/-!
# Multiplicities of the torus fixed dimensions

The stationary dimension and the dimensions of the codimension-one fixed
spaces determine unique nonnegative multiplicities. We use dimension plus one
throughout, assigning zero to the empty space. The polynomial of primitive
weights records each multiplicity by divisibility and their sum by its degree.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open MulAction BorelFormula
open scoped Classical

variable {k : ℕ} {X : Type*} [TopologicalSpace X]
  [MulAction (Fin k → Circle) X] {n r : ℕ} {m : Subtorus k →₀ ℕ}

/-- Borel's formula in shifted dimensions. The stationary space contributes
`r`, and each codimension-one subtorus contributes `2 * m H`. -/
structure Table (X : Type*) [TopologicalSpace X] [MulAction (Fin k → Circle) X]
    (n r : ℕ) (m : Subtorus k →₀ ℕ) : Prop where
  stationary : ShiftedSphere (fixedPoints (Fin k → Circle) X) r
  piece : ∀ H, ShiftedSphere (fixedPoints H.val X) (r + 2 * m H)
  sum : n + 1 = r + ∑ H ∈ m.support, 2 * m H

/-- The multiplicities are intrinsic to the torus action. -/
theorem Table.unique {t : ℕ} {b : Subtorus k →₀ ℕ} (h : Table X n r m)
    (h' : Table X n t b) : r = t ∧ m = b := by
  have hr := h.stationary.eq h'.stationary
  refine ⟨hr, ?_⟩
  ext H
  have := (h.piece H).eq (h'.piece H)
  omega

/-- The weighted degree of the product is the dimension drop. The exact
exponent of a primitive linear factor recovers the corresponding dimension. -/
theorem Table.polynomial (h : Table X n r m) :
    n + 1 = r + 2 * ((torusForms k).product m).totalDegree ∧
      ∀ (H : Subtorus k) (j : ℕ),
        ((torusForms k).s H ^ j ∣ (torusForms k).product m ↔
          r + 2 * j ≤ r + 2 * m H) := by
  constructor
  · rw [Forms.product_degree, Finset.mul_sum, ← h.sum]
  intro H j
  rw [Forms.pow_dvd_product_iff]
  omega

variable [T2Space X] [ParacompactSpace X] [ContinuousSMul (Fin k → Circle) X]

/-- The same formula holds whether or not the torus has stationary points. -/
theorem exists_table (hX : TorusFinitistic k X)
    (hfin : (Set.range fun x : X => stabilizer (Fin k → Circle) x).Finite)
    (hS : IsRatCohomologySphere X n) :
    ∃ (r : ℕ) (m : Subtorus k →₀ ℕ), Table X n r m := by
  rcases torus_fixed_isRatCohomologySphere hX hfin hS with ⟨he, _⟩ | ⟨t, _, hF, _⟩
  · have hf : fixedPoints (Fin k → Circle) X = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => he.false ⟨x, hx⟩
    obtain ⟨a, ha, _, hs, _⟩ := torus_formula hX hfin hf hS
    exact ⟨0, a, Or.inl ⟨rfl, he⟩, fun H => by simpa using ha H, by simpa using hs⟩
  obtain ⟨ht, _, d, s, hd, hs, hsum⟩ := formula hX hfin hF hS
  let a : Subtorus k →₀ ℕ := Finsupp.onFinset s (fun H => (d H - t) / 2)
    (by intro H h; rw [hs]; omega)
  have half (H : Subtorus k) : 2 * a H = d H - t := by
    obtain ⟨u, hu⟩ := (hd H).2.2.1
    rw [show a H = (d H - t) / 2 from Finsupp.onFinset_apply]
    omega
  have ha : a.support = s := by
    ext H
    rw [Finsupp.mem_support_iff, hs]
    have := half H
    omega
  refine ⟨t + 1, a, Or.inr ⟨t, rfl, hF⟩, fun H => Or.inr ⟨d H, ?_, (hd H).2.2.2⟩, ?_⟩
  · have := (hd H).1
    rw [half]
    omega
  rw [ha, Finset.sum_congr (s₁ := s) rfl (fun H _ => half H), ← hsum]
  omega

end TopComb.Cech.TorusDimension
