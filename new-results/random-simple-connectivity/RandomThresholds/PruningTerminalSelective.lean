import RandomThresholds.PruningNormalizationMap

/-! Apply the precise selective-density hypothesis to the actual pure
face support corresponding to a normalized terminal block. The old
support may have pinched vertices: its normalization, not itself, is
bijective to the component. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Pruning Monoid.CoprodI SimpleGraph
variable {V E F : Type} (X : TriComplex V E F)
variable (c : X.normalize.GraphComponent) (hf : Nonempty (X.normalize.ComponentF c))

noncomputable def normComponent_supportMap :
    (X.NormComponent c).CellMap (X.supportComplex (X.normComponentFaceSet c)) where
  vertex := X.normComponent_supportVertexMap c hf
  edge := X.normComponent_supportEdgeEquiv c hf
  face := id
  endpoint_comm _ _ := Subtype.ext rfl
  boundary_comm _ _ := Prod.ext (Subtype.ext rfl) rfl

noncomputable def normComponent_supportNormEquiv :
    X.normalize.ComponentV c ≃ (X.supportComplex (X.normComponentFaceSet c)).NormalVertex :=
  (X.normComponent_idem c).vertex.symm.trans (Equiv.ofBijective _
    ((X.normComponent_supportMap c hf).normalMap_bijective_of_cells
      (X.normComponent_supportEdgeEquiv c hf).bijective Function.surjective_id))

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq V] [DecidableEq F]
variable [Fintype (X.normalize.ComponentE c)] [Fintype (X.normalize.ComponentF c)]
variable [Fintype (X.normalize.ComponentV c)] [DecidableEq (X.normalize.ComponentV c)]

include hf
theorem normComponent_closed_degree (hclosed : ∀ e, X.degree e ≠ 1) :
    ∀ e, 2 ≤ (X.NormComponent c).degree e := by
  classical
  intro e
  have hp : 0 < (X.NormComponent c).degree e := by
    obtain ⟨f,h⟩ := X.normalized_component_pure c (Classical.choice hf) e
    exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hn := hclosed e.1
  rw [← X.normComponent_degree c e] at hn
  omega

theorem normComponent_selective_constraints (flag : Bool) (hd : X.SelectiveDensity flag)
    (hfree : (X.boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, X.degree e ≠ 1) :
    if flag then
      (Fintype.card (X.normalize.ComponentE c) : ℤ) ≤
        3 * ((Fintype.card (X.normalize.ComponentV c) : ℤ)-1)
    else
      (Fintype.card (X.normalize.ComponentF c) : ℤ) <
        2 * (Fintype.card (X.normalize.ComponentV c) : ℤ) := by
  classical
  let Y := X.NormComponent c
  let Z := X.supportComplex (X.normComponentFaceSet c)
  let g := X.normComponent_supportMap c hf
  let : Fintype (X.normComponentFaceSet c) := Fintype.ofFinite _
  have hY : Y.chi ≤ 1 := by
    let : Nonempty (X.normalize.ComponentV c) := X.normalize.component_nonempty c
    exact Y.rational_H2_free_chi_le_one (X.normalize.component_connected c)
      (X.normComponent_boundary2_ker c hfree)
  have hc : Z.DualConnected := g.dualConnected_of_cells
    (X.normComponent_supportEdgeEquiv c hf).injective Function.surjective_id
    (X.normComponent_dualConnected c hf)
  have hdeg (e : X.SupportEdge (X.normComponentFaceSet c)) : 2 ≤ Z.degree e := by
    obtain ⟨e',rfl⟩ := (X.normComponent_supportEdgeEquiv c hf).surjective e
    have h := g.degree_eq_of_cells (X.normComponent_supportEdgeEquiv c hf).injective
      Function.bijective_id e'
    change Z.degree (X.normComponent_supportEdgeEquiv c hf e') = Y.degree e' at h
    rw [h]
    exact X.normComponent_closed_degree c hf hclosed e'
  have hχ : Z.normalizedChi = Y.chi := by
    simp only [normalizedChi,chi,← Nat.card_eq_fintype_card]
    change (Nat.card (X.supportComplex (X.normComponentFaceSet c)).NormalVertex : ℤ) -
      Nat.card (X.SupportEdge (X.normComponentFaceSet c)) +
      Nat.card (X.normalize.ComponentF c) =
      (Nat.card (X.normalize.ComponentV c) : ℤ) - Nat.card (X.normalize.ComponentE c) +
      Nat.card (X.normalize.ComponentF c)
    rw [← Nat.card_congr (X.normComponent_supportNormEquiv c hf),
      ← Nat.card_congr (X.normComponent_supportEdgeEquiv c hf)]
  have H := hd (X.normComponentFaceSet c) hc hdeg (by change Z.normalizedChi ≤ 2; rw [hχ]; omega)
  rw [← Nat.card_congr (X.normComponent_supportNormEquiv c hf),
    ← Nat.card_congr (X.normComponent_supportEdgeEquiv c hf)] at H
  simp only [← Nat.card_eq_fintype_card]
  exact H

/-- Genuine normalized terminal pure block classification under the
exact sharp selective premise retained by rational redundancy and
elementary collapses. -/
theorem normComponent_selective_classification (flag : Bool) (hd : X.SelectiveDensity flag)
    (hfree : (X.boundary2 (K := ℚ)).ker = ⊥)
    (hclosed : ∀ e, X.degree e ≠ 1) :
    ∀ b : X.normalize.ComponentV c, Nonempty ((X.NormComponent c).WordClass b b ≃*
      Multiplicative (ZMod 2)) := by
  have h := X.normComponent_selective_constraints c hf flag hd hfree hclosed
  cases flag
  · exact X.normComponent_lm_classification c hfree hclosed h hf
  · exact X.normComponent_flag_classification c hfree hclosed h hf

#print axioms normComponent_supportNormEquiv
#print axioms normComponent_selective_constraints
#print axioms normComponent_selective_classification
end RandomThresholds.TriComplex
