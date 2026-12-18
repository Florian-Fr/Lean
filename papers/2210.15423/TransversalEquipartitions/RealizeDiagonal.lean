module

public import TransversalEquipartitions.DiagonalDefs
public import TransversalEquipartitions.TransverseMapWalsh

/-!
# Realizing diagonal maps on the product

A map to the swap-fixed coordinates equivariant for simultaneous negation determines a
`D₄`-map on the product. Extend radially along the diagonal and add the translate along the
antidiagonal. These two terms recover the prescribed values on their respective spheres.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.Dihedral

namespace TransversalEquipartitions

variable {N m e : ℕ}

private def radialDiag (a : Examples.Sphere N → DiagCrd m e)
    (v : EuclideanSpace ℝ (Fin (N + 1))) : DiagCrd m e :=
  ‖v‖ • a (normalize v)

private theorem continuous_radialDiag {a : Examples.Sphere N → DiagCrd m e}
    (hc : Continuous a) : Continuous (radialDiag a) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact continuous_smul_of_bounded continuous_norm (fun v => hC _ (mem_univ _))
    fun v hv => hc.continuousAt.comp (continuousAt_normalize (norm_ne_zero_iff.mp hv))

private theorem radialDiag_neg {a : Examples.Sphere N → DiagCrd m e}
    (he : ∀ x, a (-x) = diagCrdNeg m e (a x)) (v : EuclideanSpace ℝ (Fin (N + 1))) :
    radialDiag a (-v) = diagCrdNeg m e (radialDiag a v) := by
  by_cases h : v = 0
  · simp [radialDiag, h]
  simp only [radialDiag, norm_neg, normalize_neg _ h, he, map_smul]

private def extendDiag (a : Examples.Sphere N → DiagCrd m e) (z : Amb N) : Crd m e :=
  diagCrdIncl m e (radialDiag a ((2 : ℝ)⁻¹ • (z 0 + z 1))) +
    crdNeg m e 1 (diagCrdIncl m e (radialDiag a ((2 : ℝ)⁻¹ • (z 0 - z 1))))

private theorem equivariant_extendDiag {a : Examples.Sphere N → DiagCrd m e}
    (he : ∀ x, a (-x) = diagCrdNeg m e (a x)) :
    (dihedralCrdAct N m e).Equivariant (fun p : ℝ × Amb N => extendDiag a p.2) := by
  have h11 (y : Crd m e) : crdNeg m e 1 (crdNeg m e 1 y) = y :=
    (dihedralCrdAct N m e).T₁_T₁ y
  have hτ (y : Crd m e) : crdSwap m e (crdNeg m e 1 y) =
      crdNeg m e 0 (crdSwap m e y) := (dihedralCrdAct N m e).Tτ_T₁ y
  have h1 (v : DiagCrd m e) : crdNeg m e 1 (diagCrdIncl m e (diagCrdNeg m e v)) =
      crdNeg m e 0 (diagCrdIncl m e v) := congrArg Prod.snd (tgtNeg_one_diagTgtIncl_neg v)
  constructor
  · intro t z
    change extendDiag a (ambNeg N 0 z) = crdNeg m e 0 (extendDiag a z)
    have hd : -z 0 + z 1 = -(z 0 - z 1) := by abel
    have hs : -z 0 - z 1 = -(z 0 + z 1) := by abel
    simp only [extendDiag, ambNeg_apply, Function.update_self, Function.update_of_ne
      (by decide : (1 : Fin 2) ≠ 0), hd, hs, smul_neg, radialDiag_neg he, h1, map_add,
      crdNeg_both_diagCrdIncl]
    exact add_comm _ _
  · intro t z
    change extendDiag a (ambNeg N 1 z) = crdNeg m e 1 (extendDiag a z)
    simp [extendDiag, ambNeg_apply, h11, sub_eq_add_neg, add_comm]
  · intro t z
    change extendDiag a (ambSwap N z) = crdSwap m e (extendDiag a z)
    have hd : z 1 - z 0 = -(z 0 - z 1) := by abel
    simp only [extendDiag, ambSwap_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hd, smul_neg, radialDiag_neg he, h1, map_add, hτ,
      crdSwap_diagCrdIncl, add_comm (z 1) (z 0)]

/-- Realize a nonzero equivariant diagonal map as the restriction of a `D₄`-map on the
whole product that is nonzero on its non-free part. -/
theorem realize_diagonal {a : Examples.Sphere N → DiagCrd m e} (hc : Continuous a)
    (he : ∀ x, a (-x) = diagCrdNeg m e (a x)) (hn : ∀ x, a x ≠ 0) :
    ∃ (f : Pt N → Fin m → (Fin 2 → ZMod 2) → ℝ) (g : Pt N → Fin 2 → Fin e → ℝ),
      IsD4Map f g ∧ IsD4MapOn f g ∧ (∀ x, NonFree x → x ∉ zeroSet f g) ∧
      diagRestriction f g = a := by
  have hr := continuous_radialDiag hc
  have hcont : Continuous (extendDiag a) := by unfold extendDiag; fun_prop
  have h := isD4Map_productMaps hcont (equivariant_extendDiag he)
  have hd (y : Examples.Sphere N) :
      extendDiag a (pointsAmbient (nonFreeDiag y)) = diagCrdIncl m e (a y) := by
    have hs : (2 : ℝ)⁻¹ • (y.val + y.val) = y.val := by module
    simp [extendDiag, pointsAmbient, nonFreeDiag, hs, radialDiag, normalize_of_norm_eq_one]
  refine ⟨_, _, h, h.isD4MapOn, ?_, ?_⟩
  · intro x hx hz
    have hz' := (coordMap_eq_zero_iff h.sum_eq_zero x).mpr hz
    apply hn (x 0)
    apply (diagCrdIncl_eq_zero_iff _).mp
    rw [← hd, ← coordMap_productMaps (extendDiag a)]
    rcases hx with hx | hx
    · have hx' : nonFreeDiag (x 0) = x := by
        funext i
        fin_cases i
        · rfl
        · exact hx.symm
      rwa [hx']
    · have hx' : nonFreeDiag (x 0) = Function.update x 1 (-x 1) := by
        funext i
        fin_cases i <;> simp [nonFreeDiag, hx]
      rw [hx', coordMap_update_neg h, hz', map_zero]
  · funext y
    rw [diagRestriction, coordMap_productMaps, hd, diagCrdProj_diagCrdIncl]

end TransversalEquipartitions
