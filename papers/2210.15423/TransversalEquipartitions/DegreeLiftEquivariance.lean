module

public import TransversalEquipartitions.DegreeCoordinates
public import TransversalEquipartitions.DegreeProduct
public import TransversalEquipartitions.DegreeReference

@[expose] public section

/-! # Equivariance of the lifted degree reference -/

noncomputable section

open Metric TopComb TopComb.Dihedral TopComb.MassPartition TopComb.SphereDegree

namespace TransversalEquipartitions

variable {a e m n : ℕ}

private theorem degreeLow_wkAct (g : Wk 2) (x : Pt (a + e)) :
    degreeLow a e (wkAct g x) = wkAct g (degreeLow a e x) := by
  funext i
  simp only [degreeLow, wkAct, coe_signFlip_sphere]
  rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> simp [h]

private theorem degreeHigh_wkAct (g : Wk 2) (x : Pt (a + e)) (i : Fin 2) (j : Fin e) :
    degreeHigh a e (wkAct g x) (i, j) = wkAct g (fun l => degreeHigh a e x (l, j)) i := by
  simp only [degreeHigh, wkAct, coe_signFlip_sphere]
  rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h <;> simp [h]

/-- The extension by normal coordinates preserves dihedral equivariance. -/
theorem degreeLift_equivariant (f : C(Pt a, testSpace m 2))
    (hf : ∀ g x, f (wkAct g x) = wkTest m 2 g (f x)) (g : Wk 2) (x : Pt (a + e)) :
    degreeLift f (wkAct g x) = degreeRep m e g (degreeLift f x) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · change degreeLiftLow f (wkAct g x) = (degreeRep m e g (degreeLift f x)).fst
    rw [degreeRep_fst]
    change degreeLiftLow f (wkAct g x) = wkTest m 2 g (degreeLiftLow f x)
    simp only [degreeLiftLow, degreeLow_wkAct, map_smul]
    have hscale : ‖wkAct g (degreeLow a e x) 0‖ * ‖wkAct g (degreeLow a e x) 1‖ =
        ‖degreeLow a e x 0‖ * ‖degreeLow a e x 1‖ := by
      calc
        _ = ∏ i : Fin 2, ‖wkAct g (degreeLow a e x) i‖ := (Fin.prod_univ_two _).symm
        _ = ∏ i : Fin 2, ‖degreeLow a e x i‖ :=
          Fintype.prod_equiv g.right.symm _ _ fun i => norm_signFlip _ _
        _ = _ := Fin.prod_univ_two _
    rw [hscale]
    by_cases hz : ∀ i, degreeLow a e x i ≠ 0
    · have hpt : ptOf (wkAct g (degreeLow a e x)) = wkAct g (ptOf (degreeLow a e x)) := by
        funext i
        simp only [wkAct, ptOf]
        rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h
        · simp [h]
        · simp only [h, signFlip_one, normalize_neg _ (hz _)]
      rw [hpt, hf]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hi' := not_ne_iff.mp hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [hi']
      · simp [hi']
  · ext ⟨i, j⟩
    change degreeHigh a e (wkAct g x) (i, j) = (degreeRep m e g (degreeLift f x)).snd (i, j)
    rw [degreeRep_snd, degreeHigh_wkAct]
    rfl

/-- The radial projection preserves equivariance for the orthogonal product action. -/
theorem degreeNormalize_equivariant (f : C(Pt n, DegreeTarget m e)) (hn : ∀ x, f x ≠ 0)
    (hf : ∀ g x, f (wkAct g x) = degreeRep m e g (f x)) (g : Wk 2) (x : Pt n) :
    (degreeNormalize f hn (wkAct g x) : DegreeTarget m e) =
      degreeRep m e g (degreeNormalize f hn x) := by
  rw [coe_degreeNormalize, coe_degreeNormalize, hf, norm_degreeRep, map_smul]

/-- A continuous representative of the reference with unit length in `U₂ᵐ`. -/
def degreeReference (hdim : 2 * (a + 1) = 3 * m + 1) : C(Pt a, testSpace m 2) :=
  (ContinuousMap.mk Subtype.val continuous_subtype_val).comp
    (restrictedTestMap hdim)

theorem degreeReference_ne_zero (hdim : 2 * (a + 1) = 3 * m + 1) (x : Pt a) :
    degreeReference hdim x ≠ 0 := by
  have hnorm := norm_eq_of_mem_sphere (restrictedTestMap hdim x)
  intro h
  change (restrictedTestMap hdim x : testSpace m 2) = 0 at h
  simp [h] at hnorm

theorem degreeReference_equivariant (hdim : 2 * (a + 1) = 3 * m + 1) (g : Wk 2) (x : Pt a) :
    degreeReference hdim (wkAct g x) = wkTest m 2 g (degreeReference hdim x) :=
  restrictedTestMap_equivariant hdim g x

theorem degreeNormalize_reference (hdim : 2 * (a + 1) = 3 * m + 1) :
    degreeNormalize (degreeReference hdim) (degreeReference_ne_zero hdim) =
      restrictedTestMap hdim := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rw [coe_degreeNormalize, show ‖degreeReference hdim x‖ = 1 from
    norm_eq_of_mem_sphere (restrictedTestMap hdim x), inv_one, one_smul]
  rfl

end TransversalEquipartitions
