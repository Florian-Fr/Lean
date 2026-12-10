module

public import AdmissiblePrescribable.PLTop.Surgery.SPreAvoid
public import AdmissiblePrescribable.PLTop.Whitney.Proof

@[expose] public section

/-!
# The generic apex for `q ≤ d − 3` (C1♭)

`Pre.exists_apex_generic`: if the polygon curves miss `G(b_G)`, a generic apex `c′` near any `c`
makes the cone over them miss `G(b_G)`, at a positive distance `δ`. The `β̂`-curve misses `G(b_G)`
by the collar (`Pre.polyB_not_mem`). The `α`-curve (a piece of `λ_F`) is an input. This gives the
cone distance of `Data.Avoid` for `q ≤ d − 3`; the argument is that of the proof of `whitneyCone`
(`PLTop/Whitney/Proof.lean`).
-/

noncomputable section

open Set Metric Matrix Module

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

/-- The base of the cone (independent of the late choices). -/
def polys : Set (Fin d → ℝ) :=
  polygon P.Na P.ba P.Pa '' Icc 0 1 ∪ polygon P.Nb P.bb P.Pb '' Icc 0 1

theorem coneSet_eq (A : Params k q d) : (P.data A).coneSet = coneOver A.c P.polys := rfl

/-- The `β̂`-curve misses `G(b_G)` (the collar). -/
theorem polyB_not_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {v : Fin q → ℝ} (hv : v ∈ unitCube q)
    (hhv : P.h (P.G v) ≤ 0) : P.G v ≠ polygon P.Nb P.bb P.Pb r := by
  rw [P.hpolyB r hr]
  have hz : (Fin.cons (-(P.T / 4) / P.εc) 0 : Fin (nN + 1) → ℝ) ≠ 0 := fun h0 => by
    have := congrFun h0 0
    simp only [Fin.cons_zero, Pi.zero_apply, div_eq_zero_iff, neg_eq_zero] at this
    rcases this with (h | h) | h
    · linarith [P.hT]
    · norm_num at h
    · exact P.hεc.ne' h
  have hz1 : ∀ i, |(Fin.cons (-(P.T / 4) / P.εc) 0 : Fin (nN + 1) → ℝ) i| ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun j => by simp) i
    simp only [Fin.cons_zero]
    rw [abs_div, abs_neg, abs_of_pos (by linarith [P.hT] : (0 : ℝ) < P.T / 4),
      abs_of_pos P.hεc, div_le_one P.hεc]
    linarith [P.hTεc, P.hT]
  have h := P.hcollar (apexPath P.vX P.cg P.vY r) ⟨r, hr, by
    rw [dist_self]; have := P.hKG; have := P.hKG0; have := P.hε₀; nlinarith⟩
    _ hz hz1 v hv hhv
  rwa [P.hπγ r hr] at h

theorem isCompact_polys : IsCompact P.polys :=
  (isCompact_Icc.image (continuousOn_univ.1 (isPL_polygon P.Na P.ba P.Pa).continuousOn)).union
    (isCompact_Icc.image (continuousOn_univ.1 (isPL_polygon P.Nb P.bb P.Pb).continuousOn))

/-- **The generic apex (`q ≤ d − 3`).** If the `α`-polygon misses `G(b_G)`, then for every `c` and
`r > 0` some `c′ ∈ B(c, r)` makes the cone over the polygons miss `G(b_G)` at distance `δ > 0`. -/
theorem exists_apex_generic (hqd : q + 3 ≤ d)
    (hαG : ∀ r ∈ Icc (0 : ℝ) 1, ∀ v ∈ unitCube q, P.h (P.G v) ≤ 0 →
      P.G v ≠ polygon P.Na P.ba P.Pa r)
    (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ c' ∈ ball c r, ∃ δ > 0, ∀ y ∈ coneOver c' P.polys, ∀ v ∈ unitCube q, P.h (P.G v) ≤ 0 →
      δ ≤ dist y (P.G v) := by
  have hIcc : DimLE (Icc (0 : ℝ) 1) 1 := dimLE_univ_real.mono (subset_univ _) le_rfl
  have hdimC : DimLE P.polys 1 :=
    (DimLE.image_of_isPiecewiseAffineOn (isPL_polygon P.Na P.ba P.Pa) (subset_univ _) hIcc).union
      (DimLE.image_of_isPiecewiseAffineOn (isPL_polygon P.Nb P.bb P.Pb) (subset_univ _) hIcc)
  have hdimcube : DimLE (unitCube q) q :=
    dimLE_of_subset (P := ⊤) (subset_univ _) (by
      rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun])
  have hdimG : DimLE (P.G '' unitCube q) ((finrank ℝ (Fin d → ℝ) : ℤ) - 3) :=
    (DimLE.image_of_isPiecewiseAffineOn P.hGpl subset_rfl hdimcube).mono subset_rfl (by
      rw [Module.finrank_fin_fun]; omega)
  obtain ⟨c', hc'b, hc'gen⟩ := genericFilter.exists_mem isOpen_ball ⟨c, mem_ball_self hr⟩
    (eventually_generic_coneOver_inter_subset hdimC hdimG)
  set bG : Set (Fin q → ℝ) := {v | v ∈ unitCube q ∧ P.h (P.G v) ≤ 0}
  have hhc : Continuous P.h := continuousOn_univ.1 P.hhpl.continuousOn
  have hGc : ContinuousOn P.G (unitCube q) := P.hGpl.continuousOn
  have hbG : IsCompact bG :=
    (isCompact_unitCube q).of_isClosed_subset ((hhc.comp_continuousOn hGc).preimage_isClosed_of_isClosed
      (isCompact_unitCube q).isClosed isClosed_Iic) fun v hv => hv.1
  have hcone : coneOver c' P.polys ⊆ (P.G '' bG)ᶜ := by
    rintro w hw ⟨v, hv, rfl⟩
    rcases hc'gen ⟨hw, ⟨v, hv.1, rfl⟩⟩ with ⟨r', hr', he⟩ | ⟨r', hr', he⟩
    · exact hαG r' hr' v hv.1 hv.2 he.symm
    · exact P.polyB_not_mem hr' hv.1 hv.2 he.symm
  obtain ⟨δ, hδ, hδG⟩ := exists_thick (isCompact_coneOver c' P.isCompact_polys)
    (hbG.image_of_continuousOn (hGc.mono fun v hv => hv.1)).isClosed.isOpen_compl hcone
  refine ⟨c', hc'b, δ, hδ, fun y hy v hv hhv => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hδG (P.G v) y hy (by rwa [dist_comm]) ⟨v, ⟨hv, hhv⟩, rfl⟩

end Pre

end SBox

end AdmissiblePrescribable
