module

public import AdmissiblePrescribable.PLTop.Whitney.BoxMap

@[expose] public section

/-!
# The box map is PL (C2♭)

`isPL_Q`: on the box `t ∈ [-T, 1 + T]`, `‖y‖ ≤ 1`, the box map `Q` is PL in `(t, y)`. Every piece
is a composition of `max`, `min`, affine maps, the sup norm, the step frame displacement, the PL
cones over the polygons, `F` (on the cube) and `β` (on `[0, 1]`).
-/

noncomputable section

open Set Matrix

namespace AdmissiblePrescribable

namespace Box

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set E}

theorem pl_const_mul {f : E → ℝ} (hf : TauCeti.IsPiecewiseAffineOn f S) (a : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x => a * f x) S :=
  (hf.clm_comp (a • ContinuousLinearMap.id ℝ ℝ)).congr fun x _ => by simp

theorem pl_c01 {f : E → ℝ} (hf : TauCeti.IsPiecewiseAffineOn f S) :
    TauCeti.IsPiecewiseAffineOn (fun x => c01 (f x)) S :=
  (TauCeti.isPiecewiseAffineOn_const 0 _).max (hf.min (TauCeti.isPiecewiseAffineOn_const 1 _))

theorem pl_vsub {f g : E → V} (hf : TauCeti.IsPiecewiseAffineOn f S)
    (hg : TauCeti.IsPiecewiseAffineOn g S) : TauCeti.IsPiecewiseAffineOn (fun x => f x - g x) S :=
  (hf.vadd (hg.clm_comp (-ContinuousLinearMap.id ℝ V))).congr fun x _ => by
    simp [sub_eq_add_neg]

theorem pl_vsmul {f : E → V} (hf : TauCeti.IsPiecewiseAffineOn f S) (a : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x => a • f x) S :=
  (hf.clm_comp (a • ContinuousLinearMap.id ℝ V)).congr fun x _ => by simp

/-- `Fin.cons` as a continuous linear map. -/
def consL (n : ℕ) : ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Fin.cons x.1 x.2
      map_add' := fun x y => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun a x => by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

theorem pl_cons {n : ℕ} {f : E → ℝ} {g : E → Fin n → ℝ} (hf : TauCeti.IsPiecewiseAffineOn f S)
    (hg : TauCeti.IsPiecewiseAffineOn g S) :
    TauCeti.IsPiecewiseAffineOn (fun x => (Fin.cons (f x) (g x) : Fin (n + 1) → ℝ)) S :=
  ((hf.prodMk hg).clm_comp (consL n)).congr fun _ _ => rfl

/-- A map into `ℝ^n` with PL coordinates is PL. -/
theorem pl_pi {n : ℕ} {f : E → Fin n → ℝ} (hf : ∀ i, TauCeti.IsPiecewiseAffineOn (fun x => f x i) S) :
    TauCeti.IsPiecewiseAffineOn f S := by
  classical
  refine (TauCeti.IsPiecewiseAffineOn.finset_sum
    (f := fun i x => f x i • (fun j : Fin n => if j = i then (1 : ℝ) else 0))
    Finset.univ fun i _ => (hf i).smul_const _).congr fun x _ => ?_
  ext j
  simp [Finset.sum_apply]

namespace Data

variable {p' d : ℕ} (D : Data p' d)

/-- The box. -/
def box : Set (ℝ × (Fin p' → ℝ)) := {x | x.1 ∈ Icc (-D.T) (1 + D.T) ∧ ‖x.2‖ ≤ 1}

local notation "PLu" f => TauCeti.IsPiecewiseAffineOn f (univ : Set (ℝ × (Fin p' → ℝ)))

theorem pl_t : PLu (fun x : ℝ × (Fin p' → ℝ) => x.1) :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ ℝ (Fin p' → ℝ)).toContinuousAffineMap univ

theorem pl_y : PLu (fun x : ℝ × (Fin p' → ℝ) => x.2) :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ ℝ (Fin p' → ℝ)).toContinuousAffineMap univ

theorem pl_ρ : PLu (fun x : ℝ × (Fin p' → ℝ) => ‖x.2‖) :=
  (isPL_norm p').comp pl_y (mapsTo_univ _ _)

variable {D}

theorem pl_affine {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) (a b : ℝ) : PLu (fun x => a * f x + b) :=
  (pl_const_mul hf a).add (TauCeti.isPiecewiseAffineOn_const b _)

theorem pl_uP {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) : PLu (fun x => D.uP (f x)) :=
  (pl_affine hf (1 - 2 * D.μ)⁻¹ (-(D.μ / (1 - 2 * D.μ)))).congr fun x _ => by
    simp only [uP]; ring

theorem pl_sP {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) : PLu (fun x => D.sP (f x)) :=
  pl_c01 (pl_uP hf)

theorem pl_dep {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) : PLu (fun x => D.dep (f x)) :=
  show PLu (fun x => min (f x) (min D.μ (1 - f x))) from
  hf.min ((TauCeti.isPiecewiseAffineOn_const _ _).min
    ((TauCeti.isPiecewiseAffineOn_const 1 _).sub hf))

theorem pl_τb {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) : PLu (fun x => D.τb (f x)) :=
  show PLu (fun x => max (min D.μ (2 * f x + D.T)) (min (f x) (max (1 - D.μ)
    (2 * f x - 1 - D.T)))) from
  ((TauCeti.isPiecewiseAffineOn_const _ _).min (pl_affine hf 2 D.T)).max
    (hf.min ((TauCeti.isPiecewiseAffineOn_const _ _).max
      (((pl_const_mul hf 2).sub (TauCeti.isPiecewiseAffineOn_const 1 _)).sub
        (TauCeti.isPiecewiseAffineOn_const D.T _))))

theorem pl_kk {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) : PLu (fun x => D.kk (f x)) :=
  pl_c01 (((TauCeti.isPiecewiseAffineOn_const 1 _).add (pl_const_mul (hf.min
    ((TauCeti.isPiecewiseAffineOn_const 1 _).sub hf)) (4 / D.T))).congr fun x _ => by ring)

theorem pl_slide {l f : ℝ × (Fin p' → ℝ) → ℝ} (hl : PLu l) (hf : PLu f) :
    PLu (fun x => D.slide (l x) (f x)) :=
  (hf.sub (pl_const_mul hl 2)).max ((pl_τb hf).min (hf.add (pl_const_mul hl 2)))

theorem pl_disp {f : ℝ × (Fin p' → ℝ) → ℝ} {z : ℝ × (Fin p' → ℝ) → Fin (p' + 1) → ℝ}
    (hf : PLu f) (hz : PLu z) : PLu (fun x => D.disp (f x) (z x)) :=
  D.S.isPL.comp ((pl_sP hf).prodMk hz) (mapsTo_univ _ _)

theorem pl_coneA {f r : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) (hr : PLu r) :
    PLu (fun x => D.coneA (f x) (r x)) :=
  (isPL_coneRect _ _ _ _).comp ((pl_uP hf).prodMk hr) (mapsTo_univ _ _)

theorem pl_coneB {f r : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) (hr : PLu r) :
    PLu (fun x => D.coneB (f x) (r x)) :=
  (isPL_coneRect _ _ _ _).comp ((pl_uP hf).prodMk hr) (mapsTo_univ _ _)

theorem pl_αt {f : ℝ × (Fin p' → ℝ) → ℝ} (hf : PLu f) : PLu (fun x => D.αt (f x)) :=
  (pl_coneA hf (TauCeti.isPiecewiseAffineOn_const 0 _)).congr fun _ _ => (coneA_zero _).symm

theorem pl_βh (hβ : TauCeti.IsPiecewiseAffineOn D.β (Icc 0 1)) {f : ℝ × (Fin p' → ℝ) → ℝ}
    (hf : PLu f) : PLu (fun x => D.βh (f x)) :=
  (hβ.comp (pl_sP hf) fun _ _ => ⟨c01_nonneg _, c01_le_one _⟩).vadd
    (pl_disp hf (pl_cons (pl_dep hf).neg (TauCeti.isPiecewiseAffineOn_vconst 0 _)))

theorem pl_σ : PLu (fun x : ℝ × (Fin p' → ℝ) => σ ‖x.2‖) :=
  pl_c01 ((pl_const_mul pl_ρ 4).sub (TauCeti.isPiecewiseAffineOn_const 1 _))

theorem pl_ψ {f : ℝ × (Fin p' → ℝ) → ℝ} {g : ℝ × (Fin p' → ℝ) → Fin p' → ℝ} (hf : PLu f)
    (hg : PLu g) : PLu (fun x => D.ψ (f x) (g x)) :=
  (TauCeti.isPiecewiseAffineOn_vconst D.uX _).vadd
    ((pl_cons hf (pl_vsmul hg D.ε₁)).clm_comp (LinearMap.toContinuousLinearMap (mulVecLin D.M)))

theorem pl_gy : PLu (fun x : ℝ × (Fin p' → ℝ) => gy x.2) := by
  refine pl_vsub pl_y (pl_pi fun i => ?_)
  have ha : PLu (fun x : ℝ × (Fin p' → ℝ) => min 1 (2 * (1 - ‖x.2‖))) :=
    (TauCeti.isPiecewiseAffineOn_const 1 _).min
      (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_ρ) 2)
  have hyi : PLu (fun x : ℝ × (Fin p' → ℝ) => x.2 i) :=
    TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin p' → ℝ))).toContinuousAffineMap univ
  exact ha.clampS hyi

variable {X Y : Fin d → ℝ} (hD : D.Good X Y)
include hD

/-- **The box map is PL on the box.** -/
theorem isPL_Q (hF : TauCeti.IsPiecewiseAffineOn D.F (unitCube (p' + 1)))
    (hβ : TauCeti.IsPiecewiseAffineOn D.β (Icc 0 1))
    (hψ : ∀ t ∈ Icc (-D.T) (1 + D.T), ∀ y : Fin p' → ℝ, ‖y‖ ≤ 1 → D.ψ t y ∈ unitCube (p' + 1)) :
    TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p' → ℝ) => D.Q x.1 x.2) D.box := by
  -- `α` on `[-T, 1 + T]`
  have hα : TauCeti.IsPiecewiseAffineOn D.α (Icc (-D.T) (1 + D.T)) := by
    have hl : TauCeti.IsPiecewiseAffineOn (fun t : ℝ => D.ψ t 0) univ :=
      (TauCeti.isPiecewiseAffineOn_vconst D.uX _).vadd
        ((pl_cons (TauCeti.isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ)
          (TauCeti.isPiecewiseAffineOn_vconst _ _)).clm_comp
          (LinearMap.toContinuousLinearMap (mulVecLin D.M)))
    exact hF.comp (hl.mono (subset_univ _)) fun t ht => hψ t ht 0 (by simp)
  have hαf : ∀ {l : ℝ × (Fin p' → ℝ) → ℝ}, (PLu l) → (∀ x, 0 ≤ l x) →
      TauCeti.IsPiecewiseAffineOn (fun x => D.α (D.slide (l x) x.1)) D.box := by
    intro l hl hl0
    refine hα.comp ((pl_slide (D := D) hl pl_t).mono (subset_univ _)) fun x hx => ?_
    exact uIcc_τb_subset hD hx.1 (D.slide_mem (hl0 x) x.1)
  have hlA : PLu (fun x : ℝ × (Fin p' → ℝ) => lA (σ ‖x.2‖)) :=
    pl_c01 (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_σ) 4)
  have hlB : PLu (fun x : ℝ × (Fin p' → ℝ) => lB (σ ‖x.2‖)) :=
    pl_c01 (pl_const_mul pl_σ 4)
  have hrA : PLu (fun x : ℝ × (Fin p' → ℝ) => D.rA x.1 (σ ‖x.2‖)) :=
    (pl_kk (D := D) pl_t).min (pl_c01 (pl_const_mul ((TauCeti.isPiecewiseAffineOn_const (3 / 4) _).sub
      pl_σ) 4))
  have hrB : PLu (fun x : ℝ × (Fin p' → ℝ) => D.rB x.1 (σ ‖x.2‖)) :=
    (pl_kk (D := D) pl_t).min (pl_c01 (pl_const_mul (pl_σ.sub (TauCeti.isPiecewiseAffineOn_const (1 / 4)
      _)) 4))
  have hz0 : PLu (fun x : ℝ × (Fin p' → ℝ) => D.z0 x.1 ‖x.2‖) :=
    ((TauCeti.isPiecewiseAffineOn_const D.ε _).sub (pl_const_mul pl_ρ (4 * (D.ε + 1)))).max
      (pl_dep (D := D) pl_t).neg
  have hbase : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p' → ℝ) => D.base x.1 ‖x.2‖)
      D.box := by
    have h1 := hαf hlA fun x => c01_nonneg _
    have h2 := (pl_vsub (pl_coneA (D := D) pl_t hrA) (pl_αt (D := D) pl_t)).mono (subset_univ D.box)
    have h3 := (pl_vsub (pl_coneB (D := D) pl_t hrB) (pl_coneB (D := D) pl_t (pl_kk (D := D) pl_t))).mono
      (subset_univ D.box)
    have h4 := (pl_vsub (pl_βh (D := D) hβ (pl_slide (D := D) hlB pl_t)) (pl_βh (D := D) hβ (pl_τb (D := D) pl_t))).mono
      (subset_univ D.box)
    have h5 := (pl_vsub (pl_disp (D := D) pl_t (pl_cons hz0 (TauCeti.isPiecewiseAffineOn_vconst 0 _)))
      (pl_disp (D := D) pl_t (pl_cons (pl_dep (D := D) pl_t).neg (TauCeti.isPiecewiseAffineOn_vconst 0 _)))).mono
      (subset_univ D.box)
    exact (((h1.vadd h2).vadd h3).vadd h4).vadd h5
  have hyv : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p' → ℝ) => D.yv x.1 x.2) D.box := by
    have h1 : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p' → ℝ) => D.F (D.ψ x.1 (gy x.2)))
        D.box :=
      hF.comp ((pl_ψ (D := D) pl_t pl_gy).mono (subset_univ _)) fun x hx =>
        hψ _ hx.1 _ ((norm_gy_le hx.2).trans hx.2)
    have h2 : TauCeti.IsPiecewiseAffineOn (fun x : ℝ × (Fin p' → ℝ) => D.α x.1) D.box :=
      hα.comp (pl_t.mono (subset_univ _)) fun x hx => hx.1
    have h3 := (pl_disp (D := D) pl_t (pl_cons (TauCeti.isPiecewiseAffineOn_const 0 _)
      (pl_vsmul (pl_vsub pl_y pl_gy) D.ε₁))).mono (subset_univ D.box)
    exact (pl_vsub h1 h2).vadd h3
  exact hbase.vadd hyv

end Data

end Box

end AdmissiblePrescribable
