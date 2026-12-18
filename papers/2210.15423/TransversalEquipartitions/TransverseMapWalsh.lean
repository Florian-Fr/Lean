module

public import TransversalEquipartitions.TransverseMapBase
public import TopComb.MassPartition.MomentCurve.Chart

@[expose] public section

/-! # Recovering the test map from its Walsh coordinates -/

noncomputable section

open Finset TopComb TopComb.Dihedral TopComb.Products TopComb.MassPartition

namespace TransversalEquipartitions

variable {n m e : ℕ}

/-- Recover the `U₂` components using the inverse Walsh transform. -/
def productMapF (f : Amb n → Crd m e) (x : Pt n) (l : Fin m) : (Fin 2 → ZMod 2) → ℝ :=
  invW ((f (pointsAmbient x)).1 l)

/-- Recover the two extra Euclidean components. -/
def productMapG (f : Amb n → Crd m e) (x : Pt n) : Fin 2 → Fin e → ℝ :=
  (f (pointsAmbient x)).2

theorem coordMap_productMaps (f : Amb n → Crd m e) (x : Pt n) :
    coordMap (productMapF f) (productMapG f) x = f (pointsAmbient x) := by
  ext l k
  · exact walsh_invW _ k
  · rfl

private theorem eq_of_walsh_coordinates {g h : (Fin 2 → ZMod 2) → ℝ}
    (hg : ∑ β, g β = 0) (hh : ∑ β, h β = 0)
    (heq : ∀ j, walsh g (walshSet j) = walsh h (walshSet j)) : g = h := by
  rw [← invW_walsh hg, ← invW_walsh hh]
  exact congrArg invW (funext heq)

private theorem pointsAmbient_update_neg (x : Pt n) (i : Fin 2) :
    pointsAmbient (Function.update x i (-x i)) = ambNeg n i (pointsAmbient x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [pointsAmbient, ambNeg_apply, coe_neg_sphere]
  · simp [pointsAmbient, ambNeg_apply, Function.update_of_ne h]

theorem isD4Map_productMaps {f : Amb n → Crd m e} (hfc : Continuous f)
    (hf : (dihedralCrdAct n m e).Equivariant (fun p : ℝ × Amb n => f p.2)) :
    IsD4Map (productMapF f) (productMapG f) := by
  have hbase : Continuous (fun x : Pt n => f (pointsAmbient x)) :=
    hfc.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hneg (x : Pt n) (i : Fin 2) :
      f (pointsAmbient (Function.update x i (-x i))) = crdNeg m e i (f (pointsAmbient x)) := by
    rw [pointsAmbient_update_neg]
    fin_cases i
    · exact hf.map_A₀ 0 _
    · exact hf.map_A₁ 0 _
  have hswap (x : Pt n) :
      f (pointsAmbient (x ∘ Equiv.swap 0 1)) = crdSwap m e (f (pointsAmbient x)) := by
    rw [show pointsAmbient (x ∘ Equiv.swap 0 1) = ambSwap n (pointsAmbient x) from rfl]
    exact hf.map_Aτ 0 (pointsAmbient x)
  refine ⟨?_, hbase.snd, fun x l => sum_invW _, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun l => continuous_pi fun β => ?_
    simp only [productMapF, invW]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
    exact (continuous_apply j).comp ((continuous_apply l).comp hbase.fst)
  · intro x i l β
    let g := productMapF f x l
    have hsum : ∑ γ, g (γ + Pi.single i 1) = 0 :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).trans (sum_invW _)
    have hrow : productMapF f (Function.update x i (-x i)) l = fun γ =>
        g (γ + Pi.single i 1) := by
      refine eq_of_walsh_coordinates (sum_invW _) hsum fun j => ?_
      simp only [productMapF, walsh_invW, g, walsh_translate]
      simpa only [crdNeg_apply] using congrArg (fun v : Crd m e => v.1 l j) (hneg x i)
    exact congrFun hrow β
  · intro x i i' k
    simpa only [productMapG, crdNeg_apply] using
      congrArg (fun v : Crd m e => v.2 i' k) (hneg x i)
  · intro x l β
    let g := productMapF f x l
    let σ : Equiv.Perm (Fin 2 → ZMod 2) := (Equiv.swap 0 1).arrowCongr (Equiv.refl _)
    have hσ (γ : Fin 2 → ZMod 2) : σ γ = γ ∘ Equiv.swap 0 1 := rfl
    have hsum : ∑ γ, g (γ ∘ Equiv.swap 0 1) = 0 :=
      (Fintype.sum_equiv σ _ _ fun γ => congrArg g (hσ γ).symm).trans (sum_invW _)
    have hrow : productMapF f (x ∘ Equiv.swap 0 1) l = fun γ => g (γ ∘ Equiv.swap 0 1) := by
      refine eq_of_walsh_coordinates (sum_invW _) hsum fun j => ?_
      simp only [productMapF, g, walsh_comp_swap, walshSet_map_swap, walsh_invW]
      simpa only [crdSwap_apply] using congrArg (fun v : Crd m e => v.1 l j) (hswap x)
    exact congrFun hrow β
  · intro x i k
    simpa only [productMapG, crdSwap_apply] using
      congrArg (fun v : Crd m e => v.2 i k) (hswap x)

theorem joinMap_productMaps (f : Amb n → Crd m e) :
    joinMap (productMapF f) (productMapG f) = smoothJoinMap f := by
  funext z
  simp only [joinMap, smoothJoinMap, coordMap_productMaps]
  by_cases h₀ : z 0 = 0
  · simp [h₀]
  by_cases h₁ : z 1 = 0
  · simp [h₁]
  rw [radialProduct_eq_pointsAmbient h₀ h₁]

end TransversalEquipartitions
