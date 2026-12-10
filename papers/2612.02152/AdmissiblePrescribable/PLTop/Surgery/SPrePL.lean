module

public import AdmissiblePrescribable.PLTop.Surgery.SPreSetup

@[expose] public section

/-!
# The instantiation: the box map is PL (C1♭)

`Pre.isPL_Q`: `Q` of `P.data A` is PL on the box, from `SBox.Data.isPL_Q`. The inputs:
`α`, `Fψ` (`F ∘ Ψ`), the bases `G ∘ W`, `G ∘ W_s` and the path parameters `π ∘ W`, `π ∘ W_s`.
-/

noncomputable section

open Set Metric Matrix

namespace AdmissiblePrescribable

namespace SBox

namespace Pre

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)


theorem isPL_sP : TauCeti.IsPiecewiseAffineOn P.sP univ := by
  have hid : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => t) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ
  have h1 : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => (t - P.μ) / (1 - 2 * P.μ)) univ :=
    (Box.pl_const_mul (hid.sub (TauCeti.isPiecewiseAffineOn_const P.μ _)) (1 / (1 - 2 * P.μ))).congr
      fun t _ => by simp [div_eq_inv_mul]
  exact ((TauCeti.isPiecewiseAffineOn_const 0 _).max
    ((TauCeti.isPiecewiseAffineOn_const 1 _).min h1)).congr fun t _ => rfl

theorem W_eq_pack (ε₁ t : ℝ) (m : Fin k → ℝ) :
    P.W ε₁ t m = P.ΨG ε₁ (SChart.pack P.hnG P.hkrG ε₁ (P.sP t, m, 0)) := rfl

/-- `W` is PL in `(t, m)`. -/
theorem isPL_W {ε₁ : ℝ} (hε : ε₁ ∈ Ioc 0 P.ε₀) :
    TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => P.W ε₁ y.1 y.2) univ := by
  have hfst : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => y.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).toContinuousAffineMap univ
  have hsnd : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => y.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).toContinuousAffineMap univ
  have harg : TauCeti.IsPiecewiseAffineOn
      (fun y : ℝ × (Fin k → ℝ) => ((P.sP y.1, y.2, (0 : Fin P.rG → ℝ)) :
        ℝ × (Fin k → ℝ) × (Fin P.rG → ℝ))) univ :=
    (P.isPL_sP.comp hfst (mapsTo_univ _ _)).prodMk
      (hsnd.prodMk (TauCeti.isPiecewiseAffineOn_vconst 0 _))
  exact (P.hΨGpl ε₁ hε).comp ((SChart.isPL_pack P.hnG P.hkrG ε₁ univ).comp harg
    (mapsTo_univ _ _)) (mapsTo_univ _ _)

theorem isPL_push (A : Params k q d) : TauCeti.IsPiecewiseAffineOn
    (fun x : X3 => P.push A x.1 x.2.1 ‖x.2.2‖) univ := by
  have ht : TauCeti.IsPiecewiseAffineOn (fun x : X3 => x.1) univ := pl_t
  have hτ : TauCeti.IsPiecewiseAffineOn (fun x : X3 => P.τP A x.2.1) univ :=
    (isPL_τfun _ _ _ _).comp pl_m (mapsTo_univ _ _)
  have hρ : TauCeti.IsPiecewiseAffineOn (fun x : X3 => max 0 (‖x.2.2‖ - 1 / 8)) univ :=
    (TauCeti.isPiecewiseAffineOn_const 0 _).max (pl_ρ.sub (TauCeti.isPiecewiseAffineOn_const _ _))
  have hr1 : TauCeti.IsPiecewiseAffineOn (fun x : X3 => 1 / 2 * max 0 (x.1 + 2 * (P.T / 2)))
      univ := Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
        (ht.add (TauCeti.isPiecewiseAffineOn_const _ _))) (1 / 2) |>.congr fun x _ => by ring
  have hr2 : TauCeti.IsPiecewiseAffineOn (fun x : X3 => 1 / 2 * max 0 (1 + 2 * (P.T / 2) - x.1))
      univ := Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
        ((TauCeti.isPiecewiseAffineOn_const _ _).sub ht)) (1 / 2) |>.congr fun x _ => by ring
  exact ((TauCeti.isPiecewiseAffineOn_const 0 _).max
    ((hτ.sub (Box.pl_const_mul hρ (8 * P.T) |>.congr fun x _ => by ring)).min
      (hr1.min hr2))).congr fun x _ => rfl

theorem isPL_Ws {A : Params k q d} (hA : Params.Ok P A) :
    TauCeti.IsPiecewiseAffineOn (fun x : X3 => P.Ws A x.1 x.2.1 ‖x.2.2‖) univ := by
  have hRm : TauCeti.IsPiecewiseAffineOn (fun x : X3 => A.R *ᵥ x.2.1) univ :=
    (pl_m.clm_comp (LinearMap.toContinuousLinearMap (mulVecLin A.R))).congr fun x _ => rfl
  have hW : TauCeti.IsPiecewiseAffineOn (fun x : X3 => P.W A.ε₁ x.1 (A.R *ᵥ x.2.1)) univ :=
    (P.isPL_W hA.hε).comp (pl_t.prodMk hRm) (mapsTo_univ _ _)
  exact (hW.vadd ((P.isPL_push A).smul_const A.v)).congr fun x _ => rfl

/-- **The box map of the instantiation is PL on the box.** -/
theorem isPL_Q {A : Params k q d} (hA : Params.Ok P A) :
    TauCeti.IsPiecewiseAffineOn (fun x : X3 => (P.data A).Q x.1 x.2.1 x.2.2)
      (Data.box (-P.T) (1 + P.T)) := by
  have hε := hA.hε
  have hΨ : TauCeti.IsPiecewiseAffineOn (P.Ψ A.ε₁) univ :=
    SChart.isPL_fbox _ _ (P.hΦpl A.ε₁ hε) _
  have hbox := P.hbox A.ε₁ hε
  have hfst : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => y.1) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).toContinuousAffineMap univ
  have hsnd : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => A.R *ᵥ y.2) univ :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((LinearMap.toContinuousLinearMap (mulVecLin A.R)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).toContinuousAffineMap univ
  have hy0 : TauCeti.IsPiecewiseAffineOn
      (fun y : ℝ × (Fin k → ℝ) => ((y.1, A.R *ᵥ y.2, 0) : X3)) univ :=
    hfst.prodMk (hsnd.prodMk (TauCeti.isPiecewiseAffineOn_vconst 0 _))
  have hRm : TauCeti.IsPiecewiseAffineOn (fun x : X3 => (x.1, A.R *ᵥ x.2.1, x.2.2)) univ :=
    isPL_turn A.R univ
  have hWy : TauCeti.IsPiecewiseAffineOn
      (fun y : ℝ × (Fin k → ℝ) => P.W A.ε₁ y.1 (A.R *ᵥ y.2)) univ :=
    (P.isPL_W hε).comp (hfst.prodMk hsnd) (mapsTo_univ _ _)
  have hWc : ∀ y ∈ Data.boxM (k := k) (-P.T) (1 + P.T), P.W A.ε₁ y.1 (A.R *ᵥ y.2) ∈ unitCube q :=
    fun y hy => (P.htube _ (W_mem_tube hε y.1 ((hA.hR _).trans hy.2))).1
  have hWsc : ∀ x ∈ Data.box (k := k) (nN := nN) (-P.T) (1 + P.T),
      P.Ws A x.1 x.2.1 ‖x.2.2‖ ∈ unitCube q :=
    fun x hx => (P.htube _ (Ws_mem_tube hA x.1 hx.2.1 _)).1
  refine Data.isPL_Q (D := P.data A) ?_ ?_ ?_ ?_ ?_ ?_ (isPL_τfun _ _ _ _) isPL_Dfun
    Dfun_mem
  · exact P.hFpl.comp ((hΨ.comp hy0 (mapsTo_univ _ _)).mono (subset_univ _)) fun y hy =>
      interior_subset (hbox (y.1, A.R *ᵥ y.2, 0) ⟨hy.1, (hA.hR _).trans hy.2, by simp⟩).1
  · exact P.hGpl.comp (hWy.mono (subset_univ _)) hWc
  · exact (isPL_pathParam _ _ _).comp (hWy.mono (subset_univ _)) (mapsTo_univ _ _)
  · exact P.hFpl.comp ((hΨ.comp hRm (mapsTo_univ _ _)).mono (subset_univ _)) fun x hx =>
      interior_subset (hbox (x.1, A.R *ᵥ x.2.1, x.2.2) ⟨hx.1, (hA.hR _).trans hx.2.1, hx.2.2⟩).1
  · exact P.hGpl.comp ((P.isPL_Ws hA).mono (subset_univ _)) hWsc
  · exact (isPL_pathParam _ _ _).comp ((P.isPL_Ws hA).mono (subset_univ _)) (mapsTo_univ _ _)

end Pre

end SBox

end AdmissiblePrescribable
