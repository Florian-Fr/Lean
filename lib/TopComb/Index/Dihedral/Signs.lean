module

public import TopComb.Index.Dihedral.Cell1
public import TopComb.Index.Dihedral.Action

@[expose] public section

/-!
# Determinants of the `D₄`-action on the target

The antipodal maps act on `U₂^{⊕m} ⊕ (ℝ^e)² ⊕ W₂` (in Walsh coordinates) with determinant
`(−1)^e` (`det_tgtNeg`), the swap with determinant `(−1)^{1+m+e}` (`det_tgtSwap`). These are the
signs of the target in the pairings of the walls (arXiv:1509.02959, Example 3.12 and Remark 4.3,
with the summand `(ℝ^e)²`).
-/

noncomputable section

open Set Real

namespace TopComb.Dihedral

variable {m e : ℕ}

theorem det_smul_id_real (c : ℝ) : ((c • LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = c := by
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]; ring

theorem det_smul_id_fun {k : ℕ} (c : ℝ) :
    ((c • LinearMap.id : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))).det = c ^ k := by
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]; ring

theorem det_crdNeg (i : Fin 2) : (crdNeg m e i : Crd m e →L[ℝ] Crd m e).det = (-1) ^ e := by
  let s : Fin 3 → ℝ := fun k => if i ∈ walshSet k then -1 else 1
  let D : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun k => (s k • LinearMap.id : ℝ →ₗ[ℝ] ℝ).comp (LinearMap.proj k)
  let A : (Fin m → Fin 3 → ℝ) →ₗ[ℝ] (Fin m → Fin 3 → ℝ) :=
    LinearMap.pi fun l => D.comp (LinearMap.proj l)
  let t : Fin 2 → ℝ := fun i' => if i' = i then -1 else 1
  let B : (Fin 2 → Fin e → ℝ) →ₗ[ℝ] (Fin 2 → Fin e → ℝ) :=
    LinearMap.pi fun i' => (t i' • LinearMap.id : (Fin e → ℝ) →ₗ[ℝ] _).comp (LinearMap.proj i')
  have h : ((crdNeg m e i : Crd m e →L[ℝ] Crd m e) : Crd m e →ₗ[ℝ] Crd m e) = A.prodMap B := by
    refine LinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.coe_coe, LinearMap.prodMap_apply]
    ext l k <;> simp only [crdNeg_apply, ContinuousLinearEquiv.coe_coe] <;>
      simp [A, B, D, s, t] <;> split_ifs <;> simp
  have hD : D.det = 1 := by
    rw [LinearMap.det_pi]
    simp only [det_smul_id_real, Fin.prod_univ_three, s]
    fin_cases i <;> simp [walshSet]
  show LinearMap.det _ = _
  have hA : A.det = 1 := by
    simp only [A]; rw [LinearMap.det_pi, hD, Finset.prod_const_one]
  have hB : B.det = (-1) ^ e := by
    simp only [B]; rw [LinearMap.det_pi]
    simp only [det_smul_id_fun, Fin.prod_univ_two, t]
    fin_cases i <;> simp
  rw [h, LinearMap.det_prodMap, hA, hB, one_mul]

theorem det_tgtNeg (i : Fin 2) : (tgtNeg m e i : Tgt m e →L[ℝ] Tgt m e).det = (-1) ^ e := by
  rw [tgtNeg, det_prodCongr, det_refl_real, det_crdNeg, one_mul]

theorem det_swap3 :
    (LinearMap.funLeft ℝ ℝ swap3 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).det = -1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, LinearMap.funLeft_apply, swap3, Equiv.swap_apply_def]

theorem det_crdSwap : (crdSwap m e : Crd m e →L[ℝ] Crd m e).det = (-1) ^ m * (-1) ^ e := by
  let A : (Fin m → Fin 3 → ℝ) →ₗ[ℝ] (Fin m → Fin 3 → ℝ) :=
    LinearMap.pi fun l => (LinearMap.funLeft ℝ ℝ swap3).comp (LinearMap.proj l)
  have h : ((crdSwap m e : Crd m e →L[ℝ] Crd m e) : Crd m e →ₗ[ℝ] Crd m e) =
      A.prodMap ((swapW e : (Fin 2 → Fin e → ℝ) →L[ℝ] (Fin 2 → Fin e → ℝ)) :
        (Fin 2 → Fin e → ℝ) →ₗ[ℝ] (Fin 2 → Fin e → ℝ)) := by
    refine LinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.coe_coe, crdSwap_apply, LinearMap.prodMap_apply,
      ContinuousLinearEquiv.coe_coe, swapW_apply]
    ext l k <;> simp [A, LinearMap.funLeft_apply]
  show LinearMap.det _ = _
  rw [h, LinearMap.det_prodMap, LinearMap.det_pi]
  simp only [det_swap3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show LinearMap.det ((swapW e : (Fin 2 → Fin e → ℝ) →L[ℝ] (Fin 2 → Fin e → ℝ)) :
    (Fin 2 → Fin e → ℝ) →ₗ[ℝ] (Fin 2 → Fin e → ℝ)) = (-1) ^ e from det_swapW]

theorem det_tgtSwap :
    (tgtSwap m e : Tgt m e →L[ℝ] Tgt m e).det = (-1) ^ (1 + m + e) := by
  rw [tgtSwap, det_prodCongr, det_neg_real, det_crdSwap]; ring

/-- The sign of the determinant of a conjugate. -/
theorem det_conj_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ι : X ≃L[ℝ] Y) (T : X ≃L[ℝ] X) :
    (((ι.symm.trans T).trans ι : Y ≃L[ℝ] Y) : Y →L[ℝ] Y).det = (T : X →L[ℝ] X).det :=
  LinearMap.det_conj (T : X →ₗ[ℝ] X) ι.toLinearEquiv

end TopComb.Dihedral
