module

public import TopComb.PLTop.Whitney.InjProof
public import TopComb.PLTop.Whitney.LocalMoveStatement

@[expose] public section

/-!
# The Whitney move for two PL cells, inside a neighbourhood of the cone: the proof

`whitneyMoveCellsIn : WhitneyMoveCellsIn d` (`PLTop/Whitney/LocalMoveStatement.lean`) from the
injective Whitney move `whitneyConeInj` (`PLTop/Whitney/InjProof.lean`), as in
`whitneyMoveCells_of_whitneyConeInj`: a PL function `h` with the cone in `{h < 0}` and
`{h ≤ 0}` compact inside `N` (`exists_pl_sublevel_nbhd`), the compact set
`K = {u ∈ I^p | h (F u) ≤ 0}`, and `F'` the injective move on `K`, `F` off `K`.
-/

noncomputable section

open Set Filter Topology Metric

namespace TopComb

/-- **The Whitney move for two PL cells, inside a neighbourhood of the cone**, from the injective
Whitney move. -/
theorem whitneyMoveCellsIn_of_whitneyConeInj {d : ℕ} (hW : WhitneyConeInj d) :
    WhitneyMoveCellsIn d := by
  intro p q hpq hp hq F G hF hFi hG hGi uX uY vX vY huX huY hvX hvY hXG hYG hXY hmeet AFX AFY
    AGX AGY hAFX hAFY hAGX hAGY htX htY hsign c N hN hcone
  have hΛ : IsCompact (F '' segment ℝ uX uY ∪ G '' segment ℝ vX vY) :=
    (isCompact_segment_image hF.continuousOn (interior_subset huX) (interior_subset huY)).union
      (isCompact_segment_image hG.continuousOn (interior_subset hvX) (interior_subset hvY))
  obtain ⟨h, hhPL, hCh, hhN, -⟩ := exists_pl_sublevel_nbhd (isCompact_coneOver c hΛ) hN hcone
  have hhc : Continuous h := continuousOn_univ.1 hhPL.continuousOn
  have hmeet' : ∀ u ∈ unitCube p, h (F u) ≤ 0 → ∀ v ∈ unitCube q, h (G v) ≤ 0 → F u = G v →
      F u = F uX ∨ F u = F uY := by
    intro u hu _ v hv _ e
    rcases hmeet u hu v hv e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨F', hF'c, hF'inj, hF'0, hF'h, hF'G⟩ := hW p q hp hpq hq h hhPL F G hF hFi hG
    (hGi.mono fun v hv => hv.1) (F uX) (F uY) hXY uX uY vX vY huX huY hvX hvY rfl rfl hXG.symm
    hYG.symm hmeet' AFX AFY AGX AGY hAFX hAFY hAGX hAGY htX htY hsign c hCh
  have hXh : h (F uX) < 0 := hCh (subset_coneOver c _
    (.inl ⟨uX, left_mem_segment ℝ uX uY, rfl⟩))
  have hYh : h (F uY) < 0 := hCh (subset_coneOver c _
    (.inl ⟨uY, right_mem_segment ℝ uX uY, rfl⟩))
  have hhF : ContinuousOn (fun u => h (F u)) (unitCube p) :=
    hhc.comp_continuousOn hF.continuousOn
  classical
  refine ⟨{u | u ∈ unitCube p ∧ h (F u) ≤ 0}, fun u => if h (F u) ≤ 0 then F' u else F u,
    ?_, fun u hu => hu.1, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · exact (isCompact_unitCube p).of_isClosed_subset
      (hhF.preimage_isClosed_of_isClosed (isCompact_unitCube p).isClosed isClosed_Iic)
      fun u hu => hu.1
  · simp only [hu.2, ↓reduceIte]
    exact ⟨hhN hu.2, hhN (hF'h u hu.1 hu.2)⟩
  · -- continuity: `F'` on `{h ∘ F ≤ 0}`, `F` on `{h ∘ F ≥ 0}`, equal on `{h ∘ F = 0}`
    have hAc : IsClosed (unitCube p ∩ (fun u => h (F u)) ⁻¹' Iic 0) :=
      hhF.preimage_isClosed_of_isClosed (isCompact_unitCube p).isClosed isClosed_Iic
    have hBc : IsClosed (unitCube p ∩ (fun u => h (F u)) ⁻¹' Ici 0) :=
      hhF.preimage_isClosed_of_isClosed (isCompact_unitCube p).isClosed isClosed_Ici
    have h1 : ContinuousOn (fun u => if h (F u) ≤ 0 then F' u else F u)
        (unitCube p ∩ (fun u => h (F u)) ⁻¹' Iic 0) :=
      hF'c.congr fun u hu => by simp only [show h (F u) ≤ 0 from hu.2, ↓reduceIte]
    have h2 : ContinuousOn (fun u => if h (F u) ≤ 0 then F' u else F u)
        (unitCube p ∩ (fun u => h (F u)) ⁻¹' Ici 0) := by
      refine (hF.continuousOn.mono inter_subset_left).congr fun u hu => ?_
      by_cases h0 : h (F u) ≤ 0
      · simp only [h0, ↓reduceIte]
        exact hF'0 u hu.1 (le_antisymm h0 hu.2)
      · simp only [h0, ↓reduceIte]
    refine (h1.union_of_isClosed h2 hAc hBc).mono fun u hu => ?_
    rcases le_total (h (F u)) 0 with h0 | h0
    · exact .inl ⟨hu, h0⟩
    · exact .inr ⟨hu, h0⟩
  · -- injectivity
    intro u hu u' hu' e
    simp only at e
    by_cases h1 : h (F u) ≤ 0 <;> by_cases h2 : h (F u') ≤ 0
    · simp only [h1, h2, ↓reduceIte] at e
      exact hF'inj ⟨hu, h1⟩ ⟨hu', h2⟩ e
    · simp only [h1, h2, ↓reduceIte] at e
      exact absurd (e ▸ hF'h u hu h1) h2
    · simp only [h1, h2, ↓reduceIte] at e
      exact absurd (e.symm ▸ hF'h u' hu' h2) h1
    · simp only [h1, h2, ↓reduceIte] at e
      exact hFi hu hu' e
  · intro u _ hK
    have : ¬ h (F u) ≤ 0 := fun h0 => hK ⟨‹_›, h0⟩
    simp only [this, ↓reduceIte]
  · intro u hu v hv e
    by_cases h1 : h (F u) ≤ 0
    · simp only [h1, ↓reduceIte] at e
      by_cases h2 : h (G v) ≤ 0
      · exact hF'G u hu h1 v hv h2 e
      · exact h2 (e ▸ hF'h u hu h1)
    · simp only [h1, ↓reduceIte] at e
      rcases hmeet u hu v hv e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h1 hXh.le
      · exact h1 hYh.le

/-- **The Whitney move for two PL cells, inside a neighbourhood of the cone**
(`WhitneyMoveCellsIn d`), proved. -/
theorem whitneyMoveCellsIn (d : ℕ) : WhitneyMoveCellsIn d :=
  whitneyMoveCellsIn_of_whitneyConeInj (whitneyConeInj d)

end TopComb
