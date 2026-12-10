module

public import AdmissiblePrescribable.PLTop.Surgery.SBox
public import AdmissiblePrescribable.PLTop.Whitney.BoxPL

@[expose] public section

/-!
# The surgery box map is PL (C1♭)

`SBox.Data.isPL_Q`: if the fields `α`, `GW`, `sW` are PL on `[tlo, thi] × {‖m‖ ≤ 1}`, `Fψ` on
the box `[tlo, thi] × {‖m‖ ≤ 1} × {‖z‖ ≤ 1}`, and `τ`, `D` everywhere (with `D ∈ [0, 1]`), then
`(t, m, z) ↦ Q t m z` is PL on the box. Every piece is a composition of PL maps (`max`, `min`,
`c01`, `clampS`, `coneRect`, `Steps.disp`) with maps that keep the box.
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace SBox

open Box (c01 c01_nonneg c01_le_one pl_const_mul pl_c01 pl_vsub pl_vsmul pl_cons pl_pi)

variable {k nN d : ℕ}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

/-- PL on all of `X3`. -/
local notation "PLX" f => TauCeti.IsPiecewiseAffineOn f (univ : Set X3)

theorem pl_t : PLX (fun x : X3 => x.1) :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ ℝ ((Fin k → ℝ) × (Fin nN → ℝ))).toContinuousAffineMap univ

theorem pl_m : PLX (fun x : X3 => x.2.1) :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin nN → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin k → ℝ) × (Fin nN → ℝ)))).toContinuousAffineMap univ

theorem pl_z : PLX (fun x : X3 => x.2.2) :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin nN → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin k → ℝ) × (Fin nN → ℝ)))).toContinuousAffineMap univ

theorem pl_ρ : PLX (fun x : X3 => ‖x.2.2‖) :=
  (isPL_norm nN).comp pl_z (mapsTo_univ _ _)

theorem pl_coord {n : ℕ} {f : X3 → Fin n → ℝ} (hf : PLX f) (i : Fin n) : PLX (fun x => f x i) :=
  hf.clm_comp (ContinuousLinearMap.proj i)

theorem pl_shrink {l : X3 → ℝ} {f : X3 → Fin k → ℝ} (hl : PLX l) (hf : PLX f) :
    PLX (fun x => shrink (l x) (f x)) :=
  pl_pi fun i => ((TauCeti.isPiecewiseAffineOn_const 1 _).sub hl).clampS (pl_coord hf i)

theorem pl_gy {l : X3 → ℝ} (hl : PLX l) : PLX (fun x : X3 => gy (l x) x.2.2) := by
  refine pl_vsub pl_z (pl_pi fun i => ?_)
  have ha : PLX (fun x : X3 => min (l x) (min 1 (2 * (1 - ‖x.2.2‖)))) :=
    hl.min ((TauCeti.isPiecewiseAffineOn_const 1 _).min
      (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_ρ) 2))
  exact ha.clampS (pl_coord pl_z i)

theorem pl_tgt {u : X3 → ℝ} (hu : PLX u) : PLX (fun x => tgt (u x)) :=
  pl_c01 ((pl_const_mul hu 3).sub (TauCeti.isPiecewiseAffineOn_const 1 _))

theorem pl_sl {u p : X3 → ℝ} (hu : PLX u) (hp : PLX p) : PLX (fun x => sl (u x) (p x)) :=
  ((pl_tgt hu).min (hu.max hp)).max (hu.min ((TauCeti.isPiecewiseAffineOn_const 1 _).sub hp))

theorem pl_ph (j : ℕ) {ℓ : X3 → ℝ} (hℓ : PLX ℓ) : PLX (fun x => ph j (ℓ x)) :=
  pl_c01 ((pl_const_mul hℓ 5).sub (TauCeti.isPiecewiseAffineOn_const (j : ℝ) _))

theorem pl_σ : PLX (fun x : X3 => σ ‖x.2.2‖) :=
  pl_c01 ((pl_const_mul pl_ρ 4).sub (TauCeti.isPiecewiseAffineOn_const 1 _))

namespace Data

variable (D : Data k nN d) (tlo thi : ℝ)

/-- The `(t, m)`-box. -/
def boxM : Set (ℝ × (Fin k → ℝ)) := {y | y.1 ∈ Icc tlo thi ∧ ‖y.2‖ ≤ 1}

/-- The box. -/
def box : Set X3 := {x | x.1 ∈ Icc tlo thi ∧ ‖x.2.1‖ ≤ 1 ∧ ‖x.2.2‖ ≤ 1}

variable {D tlo thi}

/-- **The surgery box map is PL on the box.** -/
theorem isPL_Q
    (hα : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => D.α y.1 y.2) (boxM tlo thi))
    (hGW : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => D.GW y.1 y.2) (boxM tlo thi))
    (hsW : TauCeti.IsPiecewiseAffineOn (fun y : ℝ × (Fin k → ℝ) => D.sW y.1 y.2) (boxM tlo thi))
    (hFψ : TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.Fψ x.1 x.2.1 x.2.2) (box tlo thi))
    (hGWs : TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.GWs x.1 x.2.1 ‖x.2.2‖) (box tlo thi))
    (hsWs : TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.sWs x.1 x.2.1 ‖x.2.2‖) (box tlo thi))
    (hτ : TauCeti.IsPiecewiseAffineOn D.τ univ) (hDpl : TauCeti.IsPiecewiseAffineOn D.D univ)
    (hD01 : ∀ m, D.D m ∈ Icc (0 : ℝ) 1) :
    TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.Q x.1 x.2.1 x.2.2) (box tlo thi) := by
  set B := box (k := k) (nN := nN) tlo thi
  -- compositions with the `(t, m)` fields
  have hM : ∀ {g : ℝ × (Fin k → ℝ) → Fin d → ℝ},
      TauCeti.IsPiecewiseAffineOn g (boxM tlo thi) → ∀ {f : X3 → Fin k → ℝ}, (PLX f) →
        (∀ x ∈ B, ‖f x‖ ≤ 1) → TauCeti.IsPiecewiseAffineOn (fun x => g (x.1, f x)) B :=
    fun hg f hf hf1 => hg.comp ((pl_t.prodMk hf).mono (subset_univ _)) fun x hx => ⟨hx.1, hf1 x hx⟩
  have hMs : ∀ {f : X3 → Fin k → ℝ}, (PLX f) → (∀ x ∈ B, ‖f x‖ ≤ 1) →
      TauCeti.IsPiecewiseAffineOn (fun x => D.sW x.1 (f x)) B := fun {f} hf hf1 =>
    hsW.comp ((pl_t.prodMk hf).mono (subset_univ _)) fun x hx => ⟨hx.1, hf1 x hx⟩
  have hdisp : ∀ {f : X3 → Fin k → ℝ} {w : X3 → Fin (nN + 1) → ℝ}, (PLX f) →
      (∀ x ∈ B, ‖f x‖ ≤ 1) → (PLX w) → TauCeti.IsPiecewiseAffineOn
        (fun x => D.disp x.1 (f x) (w x)) B := fun {f w} hf hf1 hw =>
    pl_vsmul ((D.S.isPL).comp ((hMs hf hf1).prodMk (hw.mono (subset_univ _)))
      (mapsTo_univ _ _)) D.εc
  have hdep : PLX (fun x : X3 => D.dep x.1) :=
    pl_t.min ((TauCeti.isPiecewiseAffineOn_const D.μ _).min
      ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_t))
  have hβh : ∀ {f : X3 → Fin k → ℝ}, (PLX f) → (∀ x ∈ B, ‖f x‖ ≤ 1) →
      TauCeti.IsPiecewiseAffineOn (fun x => D.βh x.1 (f x)) B := fun {f} hf hf1 =>
    (hM hGW hf hf1).vadd (hdisp hf hf1 (pl_cons (pl_const_mul hdep.neg (1 / D.εc) |>.congr
      fun x _ => by simp [div_eq_inv_mul]) (TauCeti.isPiecewiseAffineOn_vconst 0 _)))
  have hz0m : PLX (fun _ : X3 => (0 : Fin k → ℝ)) := TauCeti.isPiecewiseAffineOn_vconst 0 _
  have h0 : ∀ x ∈ B, ‖(0 : Fin k → ℝ)‖ ≤ 1 := fun _ _ => by simp
  have hm1 : ∀ x ∈ B, ‖x.2.1‖ ≤ 1 := fun x hx => hx.2.1
  have hu : PLX (fun x : X3 => D.uP x.1) :=
    pl_const_mul (pl_t.sub (TauCeti.isPiecewiseAffineOn_const D.μ _)) (1 / (1 - 2 * D.μ)) |>.congr
      fun x _ => by simp [Data.uP, div_eq_inv_mul]
  have hkk : PLX (fun x : X3 => D.kk x.1) :=
    (pl_c01 (pl_const_mul (pl_t.sub (TauCeti.isPiecewiseAffineOn_const D.μ _)) (1 / D.κ))).min
      (pl_c01 (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const (1 - D.μ) _).sub pl_t)
        (1 / D.κ))) |>.congr
      fun x _ => by simp [Data.kk, div_eq_inv_mul]
  have hℓ : PLX (fun x : X3 => D.ell x.2.1 ‖x.2.2‖) :=
    ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_σ).min (hDpl.comp pl_m (mapsTo_univ _ _))
  have hcA : ∀ {u r : X3 → ℝ}, (PLX u) → (PLX r) → PLX (fun x => D.cA (u x) (r x)) :=
    fun hu hr => (isPL_coneRect _ _ _ _).comp (hu.prodMk hr) (mapsTo_univ _ _)
  have hcB : ∀ {u r : X3 → ℝ}, (PLX u) → (PLX r) → PLX (fun x => D.cB (u x) (r x)) :=
    fun hu hr => (isPL_coneRect _ _ _ _).comp (hu.prodMk hr) (mapsTo_univ _ _)
  have hsh : PLX (fun x : X3 => shrink (ph 2 (D.ell x.2.1 ‖x.2.2‖)) x.2.1) := pl_shrink (pl_ph 2 hℓ) pl_m
  have hsh1 : ∀ x ∈ B, ‖shrink (ph 2 (D.ell x.2.1 ‖x.2.2‖)) x.2.1‖ ≤ 1 := fun x hx =>
    (norm_shrink_le (ph_le_one _ _) _).trans hx.2.1
  have hcore : TauCeti.IsPiecewiseAffineOn
      (fun x : X3 => D.core x.1 x.2.1 (D.ell x.2.1 ‖x.2.2‖)) B := by
    have h1 := hM hα pl_m hm1
    have h2 := (pl_vsub (hcA hu (hkk.min (pl_ph 0 hℓ)))
      (hcA hu (TauCeti.isPiecewiseAffineOn_const 0 _))).mono (subset_univ B)
    have h3 := (pl_vsub (hcA (pl_sl hu (pl_ph 1 hℓ)) hkk) (hcA hu hkk)).mono (subset_univ B)
    have hoA : ∀ {f : X3 → Fin k → ℝ}, (PLX f) → (∀ x ∈ B, ‖f x‖ ≤ 1) →
        TauCeti.IsPiecewiseAffineOn (fun x => D.oA x.1 (f x)) B := fun hf hf1 =>
      pl_vsub (hM hα hf hf1) (hM hα hz0m h0)
    have hoB : ∀ {f : X3 → Fin k → ℝ}, (PLX f) → (∀ x ∈ B, ‖f x‖ ≤ 1) →
        TauCeti.IsPiecewiseAffineOn (fun x => D.oB x.1 (f x)) B := fun hf hf1 =>
      pl_vsub (hβh hf hf1) (hβh hz0m h0)
    have h4 := pl_vsub (hoA hsh hsh1) (hoA pl_m hm1) |>.vadd (pl_vsub (hoB pl_m hm1) (hoB hsh hsh1))
    have h5 := (pl_vsub (hcB (pl_sl hu ((TauCeti.isPiecewiseAffineOn_const 1 _).sub (pl_ph 3 hℓ))) hkk)
      (hcB (pl_tgt hu) hkk)).mono (subset_univ B)
    have h6 := (pl_vsub (hcB hu (hkk.min ((TauCeti.isPiecewiseAffineOn_const 1 _).sub (pl_ph 4 hℓ))))
      (hcB hu hkk)).mono (subset_univ B)
    exact ((((h1.vadd h2).vadd h3).vadd h4).vadd h5).vadd h6
  have hz0 : PLX (fun x : X3 => D.z0 x.1 x.2.1 ‖x.2.2‖) := by
    have hinner : PLX (fun x : X3 => max 0 (min (D.τ x.2.1 - D.cc * max 0 (‖x.2.2‖ - D.ρ₁))
        (min (D.κ' * max 0 (x.1 + 2 * D.a)) (D.κ' * max 0 (1 + 2 * D.a - x.1))))) :=
      (TauCeti.isPiecewiseAffineOn_const 0 _).max
        (((hτ.comp pl_m (mapsTo_univ _ _)).sub (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
          (pl_ρ.sub (TauCeti.isPiecewiseAffineOn_const D.ρ₁ _))) D.cc)).min
        ((pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
          (pl_t.vadd (TauCeti.isPiecewiseAffineOn_const (2 * D.a) _))) D.κ').min
         (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
          ((TauCeti.isPiecewiseAffineOn_const (1 + 2 * D.a) _).sub pl_t)) D.κ'))) |>.congr
            fun x _ => by simp
    exact hdep.neg.vadd (pl_const_mul hinner D.lam) |>.congr fun x _ => by simp [Data.z0]
  have hdispS : ∀ {w : X3 → Fin (nN + 1) → ℝ}, (PLX w) → TauCeti.IsPiecewiseAffineOn
      (fun x => D.dispS x.1 x.2.1 ‖x.2.2‖ (w x)) B := fun {w} hw =>
    pl_vsmul ((D.S.isPL).comp (hsWs.prodMk (hw.mono (subset_univ _))) (mapsTo_univ _ _)) D.εc
  have hcollar : TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.collar x.1 x.2.1 ‖x.2.2‖) B :=
    pl_vsub (hGWs.vadd (hdispS (pl_cons (pl_const_mul hz0 (1 / D.εc) |>.congr fun x _ => by
        simp [div_eq_inv_mul]) (TauCeti.isPiecewiseAffineOn_vconst 0 _))))
      (hβh pl_m hm1)
  have hyv : TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.yv x.1 x.2.1 x.2.2) B := by
    have hD' : PLX (fun x : X3 => D.D x.2.1) := hDpl.comp pl_m (mapsTo_univ _ _)
    have h1 : TauCeti.IsPiecewiseAffineOn (fun x : X3 => D.Fψ x.1 x.2.1 (gy (D.D x.2.1) x.2.2)) B :=
      hFψ.comp ((pl_t.prodMk (pl_m.prodMk (pl_gy hD'))).mono (subset_univ _)) fun x hx =>
        ⟨hx.1, hx.2.1, (norm_gy_le (hD01 _).1 hx.2.2).trans hx.2.2⟩
    exact (pl_vsub h1 (hM hα pl_m hm1)).vadd (hdispS (pl_cons
      (TauCeti.isPiecewiseAffineOn_const 0 _) (pl_vsmul (pl_vsub pl_z (pl_gy hD')) _)))
  exact (hcore.vadd hcollar).vadd hyv

end Data

end SBox

end AdmissiblePrescribable
