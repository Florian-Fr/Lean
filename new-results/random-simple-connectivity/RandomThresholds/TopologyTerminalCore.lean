import RandomThresholds.TopologyNormalizationEquiv

/-! Actual rational-H2-free terminal closed pure components under the
flag and LM density bounds are projective planes, with genuine loop
group order two. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem rational_H2_free_chi_le_one (hg : X.GraphConnected) [Nonempty V]
    (h : (X.boundary2 (K:=ℚ)).ker = ⊥) : X.chi ≤ 1 := by
  classical
  have hv := X.boundary1_rank_lower (K:=ℚ) hg
  have h₁ := LinearMap.finrank_range_add_finrank_ker (X.boundary1 (K:=ℚ))
  have h₂ := LinearMap.finrank_range_add_finrank_ker (X.boundary2 (K:=ℚ))
  rw [Module.finrank_fintype_fun_eq_card] at h₁ h₂
  rw [h,finrank_bot,add_zero] at h₂
  have hr : (X.boundary2 (K:=ℚ)).range ≤ (X.boundary1 (K:=ℚ)).ker := by
    rintro x ⟨y,rfl⟩
    exact LinearMap.mem_ker.mpr (X.boundary1_boundary2 y)
  have hm := Submodule.finrank_mono hr
  simp only [chi]
  omega

section Normalize
variable [DecidableEq X.NormalVertex] [Fintype X.NormalVertex]

/-- If vertex links already have the genuine corner connectedness
property, normalization preserves the vertex count and Euler characteristic. -/
theorem normalize_chi_eq_of_connected_germs
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) : X.normalize.chi = X.chi := by
  have h := Fintype.card_congr (X.normalVertexEquiv hconn hv)
  simp only [chi,h]

/-- Actual FLAG terminal component theorem: every closed pure
dual-connected rational-H2-free component with already normalized links
and e <= 3(v-1) has genuine word group C2 at every basepoint. -/
theorem flag_terminal_closed_component
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hdual : X.DualConnected)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hclosed : ∀ e, 2 ≤ X.degree e)
    (hfree : (X.boundary2 (K:=ℚ)).ker = ⊥)
    (hdense : (Fintype.card E : ℤ) ≤ 3 * ((Fintype.card V : ℤ)-1)) :
    X.chi = 1 ∧ (∀ e, X.degree e = 2) ∧
      ∀ a : V, Nonempty (X.WordClass a a ≃* Multiplicative (ZMod 2)) := by
  classical
  have : Nonempty V := ⟨X.corner (Classical.choice hdual.1) 0⟩
  have hχ := X.rational_H2_free_chi_le_one (X.graphConnected_of_dual he hv hdual) hfree
  obtain ⟨h1,_,hd⟩ := X.closed_equality hclosed hχ hdense
  have hnorm := X.normalize_chi_eq_of_connected_germs hconn hv
  refine ⟨h1,hd,?_⟩
  intro a
  let b := (X.normalVertexEquiv hconn hv).symm a
  obtain ⟨iso⟩ := X.normalized_projectivePlane_pi1 hd hdual (hnorm.trans h1) b
  have heq : X.normalProjection b = a := (X.normalVertexEquiv hconn hv).apply_symm_apply a
  have H := ((X.loopWordMulEquiv _).symm.trans
    ((X.normalizeLoopEquiv_of_connected_germs hconn hv b).symm.trans iso))
  exact heq ▸ ⟨H⟩

/-- Actual LM terminal component theorem, with f < 2v. -/
theorem lm_terminal_closed_component
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hdual : X.DualConnected)
    (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)
    (hclosed : ∀ e, 2 ≤ X.degree e)
    (hfree : (X.boundary2 (K:=ℚ)).ker = ⊥)
    (hdense : (Fintype.card F : ℤ) < 2 * (Fintype.card V : ℤ)) :
    X.chi = 1 ∧ (∀ e, X.degree e = 2) ∧
      ∀ a : V, Nonempty (X.WordClass a a ≃* Multiplicative (ZMod 2)) := by
  classical
  have : Nonempty V := ⟨X.corner (Classical.choice hdual.1) 0⟩
  have hχ := X.rational_H2_free_chi_le_one (X.graphConnected_of_dual he hv hdual) hfree
  obtain ⟨h1,_,hd⟩ := X.lm_closed_equality hclosed hχ hdense
  have hnorm := X.normalize_chi_eq_of_connected_germs hconn hv
  refine ⟨h1,hd,?_⟩
  intro a
  let b := (X.normalVertexEquiv hconn hv).symm a
  obtain ⟨iso⟩ := X.normalized_projectivePlane_pi1 hd hdual (hnorm.trans h1) b
  have heq : X.normalProjection b = a := (X.normalVertexEquiv hconn hv).apply_symm_apply a
  have H := ((X.loopWordMulEquiv _).symm.trans
    ((X.normalizeLoopEquiv_of_connected_germs hconn hv b).symm.trans iso))
  exact heq ▸ ⟨H⟩

end Normalize
end TriComplex
end RandomThresholds
