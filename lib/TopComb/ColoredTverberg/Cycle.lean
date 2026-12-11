module

public import TopComb.ColoredTverberg.Reindex
public import TopComb.ColoredTverberg.BoundarySign
public import TopComb.ColoredTverberg.OrbitSum

@[expose] public section

/-!
# The BMZ signed cycle and equivariant coboundaries

Ordinary-color boundary facets cancel in pairs. A facet missing the singleton-color vertex
has `r` cofaces, all with the same signed incidence. The remaining star-face sum is invariant
under the free permutation action, so a coboundary evaluates to a multiple of `r * r!`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

theorem bmzEval_cobdry (hr : 2 ≤ r) (hd : 1 ≤ d)
    (c : Cochain r ((r - 1) * (d + 1))) :
    bmzEval r d (cobdry (bmzCx r d) (fun _ => (r - 1) * (d + 1)) c) =
      (r : ℤ) * ∑ τ ∈ bmzStarCells r d, bmzStarSign r d τ * c τ := by
  classical
  rw [bmzEval_cobdry_reindex hr]
  have hcoeff (τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)))
      (u : Fin ((r - 1) * (d + 1) + 1)) :
      (if IsBMZCodimOne r d τ ∧ cellVerts τ = univ.erase u then
        (∑ j, if insert u (τ j) ∈ (bmzCx r d).faces then
          bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u else 0) * c τ else 0) =
      if u = Fin.last ((r - 1) * (d + 1)) then
        if IsBMZStar r d τ then (r : ℤ) * (bmzStarSign r d τ * c τ) else 0 else 0 := by
    by_cases hu : u = Fin.last ((r - 1) * (d + 1))
    · subst u
      by_cases hτ : IsBMZCodimOne r d τ ∧
          cellVerts τ = univ.erase (Fin.last ((r - 1) * (d + 1)))
      · have hstar : IsBMZStar r d τ := ⟨hτ.1, by simp [hτ.2]⟩
        rw [ite_eq_left hτ, sum_bmzSign_insert hr hτ.1.1 hτ.2]
        simp [hstar, mul_assoc]
      · have hstar : ¬ IsBMZStar r d τ := fun h =>
          hτ ⟨h.1, ((isBMZStar_iff hr hd).mp h).2⟩
        simp [hτ, hstar]
    · by_cases hτ : IsBMZCodimOne r d τ ∧ cellVerts τ = univ.erase u
      · rw [ite_eq_left hτ, sum_bmzSign_insert hr hτ.1.1 hτ.2]
        simp [hu]
      · simp [hτ, hu]
  simp_rw [hcoeff]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [bmzStarCells, sum_filter, mul_sum]
  apply sum_congr rfl
  intro τ _
  split_ifs <;> simp

/-- Every equivariant coboundary evaluates to a multiple of `r * r!`. -/
theorem dvd_bmzEval_cobdry (hr : 2 ≤ r) (hd : 1 ≤ d)
    {c : Cochain r ((r - 1) * (d + 1))} (hc : IsEquivariant d c) :
    ((r * r.factorial : ℕ) : ℤ) ∣
      bmzEval r d (cobdry (bmzCx r d) (fun _ => (r - 1) * (d + 1)) c) := by
  rw [bmzEval_cobdry hr hd, Nat.cast_mul]
  exact mul_dvd_mul_left (r : ℤ) (factorial_dvd_bmzStarSum hc)

end TopComb
