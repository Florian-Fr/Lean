module

public import AdmissiblePrescribable.PLTop.Surgery.SAsmHyp

@[expose] public section

/-!
# The assembly: the avoidance bundle (C1♭)

`Pre.late_avoid`: from the apex step (`ApexOK`), for small `ε₁` every admissible bundle with
apex `c'` satisfies the avoidance hypotheses `Avoid` (`S5Extra`, `Par/S5Setup.lean`) with the apex
distance `δ` (offsets `≤ δ / 5`, by `exists_offsets`).
-/

noncomputable section

open Set Filter Topology

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {d p q k nN : ℕ}

/-- **The avoidance bundle.** -/
theorem late_avoid {H : ConeHyp d p q k} {P : Pre k nN q d p} (hP : P.Fits H) {c' : Fin d → ℝ}
    {δ : ℝ} (hc : P.ApexOK H c' δ) :
    P.Late c' (fun A hA => ∃ Lo Ly, (P.setup A hA).S5Extra Lo Ly δ) := by
  have hδ := hc.hδ
  obtain ⟨ε', hε', hoff⟩ := P.exists_offsets (show 0 < δ / 5 by positivity)
  refine ⟨ε', hε', fun ε₁ hε₁ R rτ _ => ⟨1, one_pos, fun A hA hAc hAε _ _ _ _ => ?_⟩⟩
  have hμ := P.μ_pos
  have hμT := P.μ_le_T
  have hI : ∀ t ∈ Icc (P.data A).μ (1 - (P.data A).μ), t ∈ Icc (-P.T) (1 + P.T) := fun t ht =>
    ⟨by have := ht.1; change P.μ ≤ t at this; linarith,
      by have := ht.2; change t ≤ 1 - P.μ at this; linarith⟩
  have hε₁' : A.ε₁ ≤ ε' := hAε ▸ hε₁.2
  refine ⟨δ / 5, δ / 5, ?_⟩
  exact
    { hε₁ := hA.hε.1
      hz0 := fun x hx => P.abs_z0_le hA hx.1 x.2.1
      hτD := fun m h => P.τD hA m h
      hτcc := fun m => P.τcc A m
      hlam0 := by have := hA.hlam.1; change (0 : ℝ) ≤ A.lam; linarith
      hlam2 := by have := hA.hlam.2; change A.lam < 2; linarith
      hoA := fun t ht m hm => (hoff A hA hε₁' t (hI t ht) m hm 0 (by simp)).1
      hoB := fun t ht m hm => (hoff A hA hε₁' t (hI t ht) m hm 0 (by simp)).2.1
      hyv := fun t ht m hm z hz => (hoff A hA hε₁' t (hI t ht) m hm z hz).2.2.1
      hLδ := by linarith
      hcone := fun y hy v hv => by
        have hy' : y ∈ coneOver c' P.polys := by rw [← hAc]; exact hy
        have hv' : v ∈ H.bG := ⟨hv.1, by
          have := hv.2; change P.h (P.G v) ≤ 0 at this; rwa [hP.h, hP.G] at this⟩
        have := hc.hdist y hy' v hv'
        change δ ≤ dist y (P.G v)
        rwa [hP.G] }

end Pre

end SBox

end AdmissiblePrescribable
