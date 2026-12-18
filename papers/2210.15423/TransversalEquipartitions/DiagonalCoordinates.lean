module

public import TransversalEquipartitions.DiagonalDefs

/-!
# Character coordinates on the swap-fixed subspace

Simultaneous negation fixes the Walsh coordinate corresponding to the character
`(1,1)` in every copy of `U₂`. Use one such coordinate as the last coordinate.
-/

@[expose] public section

noncomputable section

open TopComb.Dihedral

namespace TransversalEquipartitions

private abbrev DiagIndex (m e : ℕ) := (Fin m × Fin 2) ⊕ Fin e

private def diagEntry {m e : ℕ} (v : DiagCrd m e) : DiagIndex m e → ℝ
  | .inl (i, j) => v.1 i j
  | .inr i => v.2 i

private def diagChar {m e : ℕ} : DiagIndex m e → Finset (Fin 2)
  | .inl (_, j) => if j = 0 then {0} else ∅
  | .inr _ => {0}

private def diagEquiv {N m e : ℕ} (p : Fin (N + 1) ≃ DiagIndex m e) :
    DiagCrd m e ≃L[ℝ] (Fin (N + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v j => diagEntry v (p j)
      invFun := fun w => (fun i j => w (p.symm (.inl (i, j))), fun i => w (p.symm (.inr i)))
      left_inv := by
        intro v
        ext <;> simp [diagEntry]
      right_inv := by
        intro w
        funext j
        generalize h : p j = k
        have hj : j = p.symm k := by simp [← h]
        cases k <;> simp [diagEntry, hj]
      map_add' := by
        intro v w
        funext j
        simp only [Pi.add_apply]
        cases p j <;> rfl
      map_smul' := by
        intro r v
        funext j
        simp only [Pi.smul_apply]
        cases p j <;> rfl }

/-- Coordinates adapted to simultaneous negation, with trivial character in the last slot. -/
theorem diagonal_coordinates {N m e : ℕ} (hm : 0 < m) (hdim : N + 1 = 2 * m + e) :
    ∃ (χ : Fin (N + 1) → Finset (Fin 2)) (L : DiagCrd m e ≃L[ℝ] (Fin (N + 1) → ℝ)),
      χ (Fin.last N) = ∅ ∧
      ∀ v j, L (diagCrdNeg m e v) j = (if 0 ∈ χ j then -1 else 1) * L v j := by
  let q : Fin (N + 1) ≃ DiagIndex m e :=
    Fintype.equivOfCardEq (by simp [DiagIndex, hdim, mul_comm])
  let b : DiagIndex m e := .inl (⟨0, hm⟩, 1)
  let p := q.trans (Equiv.swap (q (Fin.last N)) b)
  refine ⟨diagChar ∘ p, diagEquiv p, ?_, fun v j => ?_⟩
  · simp [p, b, diagChar]
  · change diagEntry (diagCrdNeg m e v) (p j) =
      (if 0 ∈ diagChar (p j) then -1 else 1) * diagEntry v (p j)
    rcases p j with ⟨i, k⟩ | i
    · fin_cases k <;> simp [diagEntry, diagChar, diagCrdNeg_apply]
    · simp [diagEntry, diagChar, diagCrdNeg_apply]

end TransversalEquipartitions
