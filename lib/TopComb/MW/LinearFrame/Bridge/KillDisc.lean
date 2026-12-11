module

public import TopComb.Homotopy.Cube
public import TopComb.Unknot.CrossShell
public import TopComb.Unknot.CubeChart

@[expose] public section

/-!
# The killing disc (the surgery-step bridge)

Given an embedded annulus `A` from a `k`-sphere `u` to the parallel copy
`h(·, y₁)` (`|y₁| = 3/2`) of the core of an embedded tube `h : I^{k+1} × I^{q′}_2 → ℝ^N`, missing
`h(I^{k+1} × {|y| < 3/2})` (`KillAnnulusStmt`), the disc
`D = A ∪ h((∂I^{k+1} × [ŷ, y₁]) ∪ (I^{k+1} × {ŷ}))`, `ŷ = ⅔ y₁`, is an embedded PL disc bounded
by `u` (`Model.killing_disc_subset`).

The disc is parametrized on the cross-polytope: the shell `{½ ≤ ‖z‖₁ ≤ 1}` is a product
`crossSphere × [0, 1]` (`UKCollar.shellEquiv`) and carries the annulus and the collar
`∂I × [ŷ, y₁]`; the inner cross-polytope carries the lid `I × {ŷ}`. The PL chart
`exists_plCubeChart` moves it to the cube. No pseudo-radial projection is built by hand.

## Main results

* `TopComb.MW.LinearFrame.KillDisc.exists_killDisc`.
-/

noncomputable section

open Set Metric TauCeti TopComb.UKCollar

namespace TopComb.MW.LinearFrame

namespace KillDisc

variable {N q' K : ℕ}

/-- A lower half-space of an affine functional is a convex polyhedron. -/
theorem isConvexPolyhedron_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ᴬ[ℝ] ℝ) (c : ℝ) : IsConvexPolyhedron {x | f x ≤ c} := by
  convert isConvexPolyhedron_setOf_le (f - ContinuousAffineMap.const ℝ E c) using 2
  simp

/-- An upper half-space of an affine functional is a convex polyhedron. -/
theorem isConvexPolyhedron_ge' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ᴬ[ℝ] ℝ) (c : ℝ) : IsConvexPolyhedron {x | c ≤ f x} := by
  convert isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ E c - f) using 2
  simp

/-- The annulus `A` followed by the collar `t ↦ h(x, (4/3 - 2t/3) y₁)`, `t ∈ [½, 1]`. -/
def ann (A : (Fin K → ℝ) × ℝ → Fin N → ℝ) (h : (Fin K → ℝ) × (Fin q' → ℝ) → Fin N → ℝ)
    (y₁ : Fin q' → ℝ) (p : (Fin K → ℝ) × ℝ) : Fin N → ℝ :=
  if p.2 ≤ 1 / 2 then A (p.1, 2 * p.2) else h (p.1, (4 / 3 - 2 / 3 * p.2) • y₁)

/-- The disc on the cross-polytope: the annulus and collar on the shell, the lid inside. -/
def discC (T : (Fin K → ℝ) → Fin K → ℝ) (A : (Fin K → ℝ) × ℝ → Fin N → ℝ)
    (h : (Fin K → ℝ) × (Fin q' → ℝ) → Fin N → ℝ) (y₁ : Fin q' → ℝ) (z : Fin K → ℝ) :
    Fin N → ℝ :=
  if 1 / 2 ≤ l1Norm z then ann A h y₁ (T (shellInv (1 / 2) z).1, (shellInv (1 / 2) z).2)
  else h (T ((2 : ℝ) • z), (2 / 3 : ℝ) • y₁)

/-- The point `shellInv` of a point of the inner sphere. -/
theorem shellInv_half {z : Fin K → ℝ} (hz : l1Norm z = 1 / 2) :
    shellInv (1 / 2) z = ((2 : ℝ) • z, 1) := by
  have hs : (2 : ℝ) • z ∈ crossSphere K := by
    rw [mem_crossSphere, l1Norm_smul, hz]; norm_num
  have h1 := shellInv_shellMap (ε := 1 / 2) (by norm_num) (by norm_num)
    (p := ((2 : ℝ) • z, 1)) ⟨hs, by norm_num, le_rfl⟩
  rwa [shellMap_one hs, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h1

/-- The point `shellInv` of a point of the outer sphere. -/
theorem shellInv_sphere {z : Fin K → ℝ} (hz : z ∈ crossSphere K) :
    shellInv (1 / 2) z = (z, 0) := by
  have h1 := shellInv_shellMap (ε := 1 / 2) (by norm_num) (by norm_num)
    (p := (z, 0)) ⟨hz, le_rfl, by norm_num⟩
  rwa [shellMap_zero] at h1

/-- The norm of the collar's `y`-coordinate. -/
theorem norm_collar {y₁ : Fin q' → ℝ} (hy₁ : ‖y₁‖ = 3 / 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(4 / 3 - 2 / 3 * t) • y₁‖ = (4 / 3 - 2 / 3 * t) * (3 / 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [ht.2]), hy₁]

/-- The hypotheses on the annulus and the tube. -/
structure Hyp (u : (Fin K → ℝ) → Fin N → ℝ) (h : (Fin K → ℝ) × (Fin q' → ℝ) → Fin N → ℝ)
    (A : (Fin K → ℝ) × ℝ → Fin N → ℝ) (y₁ : Fin q' → ℝ) : Prop where
  hy₁ : ‖y₁‖ = 3 / 2
  h_pl : IsPiecewiseAffineOn h (closedBall 0 1 ×ˢ closedBall 0 2)
  h_inj : InjOn h (closedBall 0 1 ×ˢ closedBall 0 2)
  A_pl : IsPiecewiseAffineOn A (sphere 0 1 ×ˢ Icc 0 1)
  A_inj : InjOn A (sphere 0 1 ×ˢ Icc 0 1)
  A0 : ∀ x ∈ sphere (0 : Fin K → ℝ) 1, A (x, 0) = u x
  A1 : ∀ x ∈ sphere (0 : Fin K → ℝ) 1, A (x, 1) = h (x, y₁)
  Ah : ∀ p ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Fin K → ℝ) 1,
    ∀ y : Fin q' → ℝ, ‖y‖ < 3 / 2 → A p ≠ h (x, y)

namespace Hyp

variable {u : (Fin K → ℝ) → Fin N → ℝ} {h : (Fin K → ℝ) × (Fin q' → ℝ) → Fin N → ℝ}
  {A : (Fin K → ℝ) × ℝ → Fin N → ℝ} {y₁ : Fin q' → ℝ}

/-- The affine reparametrization of the annulus. -/
def affA : (Fin K → ℝ) × ℝ →ᴬ[ℝ] (Fin K → ℝ) × ℝ :=
  ((ContinuousLinearMap.fst ℝ (Fin K → ℝ) ℝ).prod
    ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ)).toContinuousAffineMap

/-- The affine parametrization of the collar. -/
def affC (y₁ : Fin q' → ℝ) : (Fin K → ℝ) × ℝ →ᴬ[ℝ] (Fin K → ℝ) × (Fin q' → ℝ) :=
  ((ContinuousLinearMap.fst ℝ (Fin K → ℝ) ℝ).prod
    ((ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ).smulRight ((-2 / 3 : ℝ) • y₁))).toContinuousAffineMap
  + ContinuousAffineMap.const ℝ _ ((0 : Fin K → ℝ), (4 / 3 : ℝ) • y₁)

theorem affA_apply (p : (Fin K → ℝ) × ℝ) : affA p = (p.1, 2 * p.2) := by
  simp [affA]

theorem affC_apply (p : (Fin K → ℝ) × ℝ) : affC y₁ p = (p.1, (4 / 3 - 2 / 3 * p.2) • y₁) := by
  ext i
  · simp [affC]
  · simp [affC]
    ring

/-- The annulus-and-collar is PL. -/
theorem isPLOn_ann (H : Hyp u h A y₁) : TauCeti.IsPLOn (ann A h y₁) (sphere 0 1 ×ˢ Icc 0 1) := by
  have hA : TauCeti.IsPLOn A (sphere 0 1 ×ˢ Icc 0 1) := H.A_pl.isPLOn
  have hh : TauCeti.IsPLOn h (closedBall 0 1 ×ˢ closedBall 0 2) := H.h_pl.isPLOn
  have hsnd : ∀ c, IsConvexPolyhedron {p : (Fin K → ℝ) × ℝ | p.2 ≤ c} := fun c =>
    isConvexPolyhedron_le' (ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ).toContinuousAffineMap c
  have hsnd' : ∀ c, IsConvexPolyhedron {p : (Fin K → ℝ) × ℝ | c ≤ p.2} := fun c =>
    isConvexPolyhedron_ge' (ContinuousLinearMap.snd ℝ (Fin K → ℝ) ℝ).toContinuousAffineMap c
  refine isPLOn_of_cover (ι := Bool)
    (C := fun b => if b then {p | p.2 ≤ 1 / 2} else {p | 1 / 2 ≤ p.2})
    (fun b => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first
      | exact hsnd _ | exact hsnd' _) (fun p _ => ?_) fun b => ?_
  · rcases le_total p.2 (1 / 2) with hp | hp
    · exact mem_iUnion.2 ⟨true, by simpa using hp⟩
    · exact mem_iUnion.2 ⟨false, by simpa using hp⟩
  · cases b
    · -- the collar
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (hh.comp (isPLOn_continuousAffineMap (affC y₁) _) ?_).congr fun p hp => ?_
      · rintro p ⟨⟨hx, ht⟩, -⟩
        rw [mem_preimage, affC_apply]
        refine ⟨sphere_subset_closedBall hx, ?_⟩
        rw [mem_closedBall_zero_iff, norm_collar H.hy₁ _ ht]
        nlinarith [ht.1]
      · obtain ⟨⟨hx, ht⟩, hp2⟩ := hp
        simp only [ann, Function.comp, affC_apply]
        rcases eq_or_lt_of_le (show (1 / 2 : ℝ) ≤ p.2 from hp2) with he | hlt
        · have hle : p.2 ≤ 1 / 2 := he.symm.le
          simp only [hle, ↓reduceIte]
          rw [← he, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            show (4 / 3 - 2 / 3 * (1 / 2) : ℝ) = 1 by norm_num, one_smul]
          exact H.A1 p.1 hx
        · have hle : ¬ p.2 ≤ 1 / 2 := not_le.2 hlt
          simp only [hle, ↓reduceIte]
    · -- the annulus
      simp only [↓reduceIte]
      refine (hA.comp (isPLOn_continuousAffineMap affA _) ?_).congr fun p hp => ?_
      · rintro p ⟨⟨hx, ht⟩, hp2⟩
        rw [mem_preimage, affA_apply]
        exact ⟨hx, by linarith [ht.1], by linarith [show p.2 ≤ 1 / 2 from hp2]⟩
      · have hle : p.2 ≤ 1 / 2 := hp.2
        simp only [ann, Function.comp, affA_apply, hle, ↓reduceIte]

/-- The two pieces of the annulus-and-collar. -/
theorem ann_cases (H : Hyp u h A y₁) {p : (Fin K → ℝ) × ℝ} (hp : p ∈ sphere 0 1 ×ˢ Icc 0 1) :
    (p.2 ≤ 1 / 2 ∧ (p.1, 2 * p.2) ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ann A h y₁ p = A (p.1, 2 * p.2)) ∨
    (1 / 2 < p.2 ∧ 1 ≤ ‖(4 / 3 - 2 / 3 * p.2) • y₁‖ ∧ ‖(4 / 3 - 2 / 3 * p.2) • y₁‖ < 3 / 2 ∧
      ann A h y₁ p = h (p.1, (4 / 3 - 2 / 3 * p.2) • y₁)) := by
  obtain ⟨hx, ht⟩ := hp
  by_cases hle : p.2 ≤ 1 / 2
  · refine Or.inl ⟨hle, ⟨hx, by linarith [ht.1], by linarith⟩, ?_⟩
    simp only [ann, hle, ↓reduceIte]
  · have hlt : 1 / 2 < p.2 := not_le.1 hle
    refine Or.inr ⟨hlt, ?_, ?_, ?_⟩
    · rw [norm_collar H.hy₁ _ ht]; nlinarith [ht.2]
    · rw [norm_collar H.hy₁ _ ht]; nlinarith
    · simp only [ann, hle, ↓reduceIte]

/-- The annulus-and-collar is injective. -/
theorem injOn_ann (H : Hyp u h A y₁) : InjOn (ann A h y₁) (sphere 0 1 ×ˢ Icc 0 1) := by
  have hy0 : y₁ ≠ 0 := by
    intro h0; have := H.hy₁; rw [h0, norm_zero] at this; norm_num at this
  have hmix : ∀ p ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ p' ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.2 ≤ 1 / 2 → 1 / 2 < p'.2 →
      ann A h y₁ p ≠ ann A h y₁ p' := by
    intro p hp p' hp' h1 h2 he
    rcases H.ann_cases hp with ⟨-, hm, hA⟩ | ⟨h3, -⟩
    · rcases H.ann_cases hp' with ⟨h4, -⟩ | ⟨-, -, hn, hB⟩
      · exact absurd h4 (not_le.2 h2)
      · rw [hA, hB] at he
        exact H.Ah _ hm p'.1 (sphere_subset_closedBall hp'.1) _ hn he
    · exact absurd h1 (not_le.2 h3)
  intro p hp p' hp' he
  rcases le_or_gt p.2 (1 / 2) with h1 | h1 <;> rcases le_or_gt p'.2 (1 / 2) with h2 | h2
  · rcases H.ann_cases hp with ⟨-, hm, hA⟩ | ⟨h3, -⟩
    · rcases H.ann_cases hp' with ⟨-, hm', hA'⟩ | ⟨h4, -⟩
      · rw [hA, hA'] at he
        have := H.A_inj hm hm' he
        simp only [Prod.mk.injEq] at this
        exact Prod.ext this.1 (by linarith [this.2])
      · exact absurd h2 (not_le.2 h4)
    · exact absurd h1 (not_le.2 h3)
  · exact absurd he (hmix p hp p' hp' h1 h2)
  · exact absurd he.symm (hmix p' hp' p hp h2 h1)
  · rcases H.ann_cases hp with ⟨h3, -⟩ | ⟨-, hn1, hn2, hB⟩
    · exact absurd h3 (not_le.2 h1)
    rcases H.ann_cases hp' with ⟨h4, -⟩ | ⟨-, hn1', hn2', hB'⟩
    · exact absurd h4 (not_le.2 h2)
    rw [hB, hB'] at he
    have hm : ∀ q ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 1 / 2 < q.2 →
        (q.1, (4 / 3 - 2 / 3 * q.2) • y₁) ∈
          closedBall (0 : Fin K → ℝ) 1 ×ˢ closedBall (0 : Fin q' → ℝ) 2 := by
      intro q hq hq2
      refine ⟨sphere_subset_closedBall hq.1, ?_⟩
      rw [mem_closedBall_zero_iff, norm_collar H.hy₁ _ hq.2]
      nlinarith [hq.2.1]
    have := H.h_inj (hm p hp h1) (hm p' hp' h2) he
    simp only [Prod.mk.injEq] at this
    have hr := smul_left_injective ℝ hy0 this.2
    exact Prod.ext this.1 (by linarith [show (4 / 3 - 2 / 3 * p.2 : ℝ) = 4 / 3 - 2 / 3 * p'.2 from hr])

end Hyp

/-! ### The disc on the cross-polytope -/

/-- The facts used about the cube chart `T : crossBall ≅ [-1, 1]^K` (`exists_plCubeChart`). -/
structure ChartHyp (T T' : (Fin K → ℝ) → Fin K → ℝ) : Prop where
  pl : TauCeti.IsPLOn T (crossBall K)
  maps : MapsTo T (crossBall K) (closedBall 0 1)
  inv : LeftInvOn T' T (crossBall K)
  sph : ∀ x ∈ crossBall K, T x ∈ sphere (0 : Fin K → ℝ) 1 ↔ x ∈ crossSphere K

section Disc

variable {u : (Fin K → ℝ) → Fin N → ℝ} {h : (Fin K → ℝ) × (Fin q' → ℝ) → Fin N → ℝ}
  {A : (Fin K → ℝ) × ℝ → Fin N → ℝ} {y₁ : Fin q' → ℝ} {T T' : (Fin K → ℝ) → Fin K → ℝ}

theorem shell_mem {z : Fin K → ℝ} (hz : z ∈ crossBall K) (h2 : 1 / 2 ≤ l1Norm z) :
    shellInv (1 / 2) z ∈ crossSphere K ×ˢ Icc (0 : ℝ) 1 :=
  shellInv_mem (by norm_num) (by norm_num) ⟨h2, hz⟩

theorem outer_mem (C : ChartHyp T T') {z : Fin K → ℝ} (hz : z ∈ crossBall K)
    (h2 : 1 / 2 ≤ l1Norm z) :
    (T (shellInv (1 / 2) z).1, (shellInv (1 / 2) z).2) ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h3⟩ := shell_mem hz h2
  exact ⟨(C.sph _ (crossSphere_subset_crossBall h1)).2 h1, h3⟩

theorem two_smul_mem {z : Fin K → ℝ} (hz : l1Norm z ≤ 1 / 2) : (2 : ℝ) • z ∈ crossBall K := by
  rw [mem_crossBall, l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem inner_mem (C : ChartHyp T T') {z : Fin K → ℝ} (hz : l1Norm z < 1 / 2) :
    T ((2 : ℝ) • z) ∈ closedBall (0 : Fin K → ℝ) 1 ∧ ‖T ((2 : ℝ) • z)‖ < 1 := by
  have hb := two_smul_mem hz.le
  have hm := C.maps hb
  refine ⟨hm, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm) fun he => ?_⟩
  have := (C.sph _ hb).1 (mem_sphere_zero_iff_norm.2 he)
  rw [mem_crossSphere, l1Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  linarith

theorem norm_yhat (hy₁ : ‖y₁‖ = 3 / 2) : ‖(2 / 3 : ℝ) • y₁‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hy₁]; norm_num

theorem discC_outer {z : Fin K → ℝ} (h2 : 1 / 2 ≤ l1Norm z) :
    discC T A h y₁ z = ann A h y₁ (T (shellInv (1 / 2) z).1, (shellInv (1 / 2) z).2) := by
  simp only [discC, h2, ↓reduceIte]

theorem discC_inner {z : Fin K → ℝ} (h2 : l1Norm z ≤ 1 / 2) :
    discC T A h y₁ z = h (T ((2 : ℝ) • z), (2 / 3 : ℝ) • y₁) := by
  rcases h2.lt_or_eq with hlt | he
  · have : ¬ 1 / 2 ≤ l1Norm z := not_le.2 hlt
    simp only [discC, this, ↓reduceIte]
  · rw [discC_outer he.ge, shellInv_half he]
    have : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [ann, this, ↓reduceIte]
    norm_num

theorem yhat_mem (hy₁ : ‖y₁‖ = 3 / 2) {x : Fin K → ℝ} (hx : x ∈ closedBall (0 : Fin K → ℝ) 1) :
    (x, (2 / 3 : ℝ) • y₁) ∈ closedBall (0 : Fin K → ℝ) 1 ×ˢ closedBall (0 : Fin q' → ℝ) 2 :=
  ⟨hx, by rw [mem_closedBall_zero_iff, norm_yhat hy₁]; norm_num⟩

/-- An outer point and an inner point have different images. -/
theorem discC_outer_ne_inner (H : Hyp u h A y₁) (C : ChartHyp T T') {z z' : Fin K → ℝ}
    (hz : z ∈ crossBall K) (h2 : 1 / 2 ≤ l1Norm z) (h2' : l1Norm z' < 1 / 2) :
    discC T A h y₁ z ≠ discC T A h y₁ z' := by
  intro he
  rw [discC_outer h2, discC_inner h2'.le] at he
  obtain ⟨hx', hx'1⟩ := inner_mem C h2'
  rcases H.ann_cases (outer_mem C hz h2) with ⟨-, hm, hA⟩ | ⟨-, hn1, hn2, hB⟩
  · rw [hA] at he
    exact H.Ah _ hm _ hx' _ (by rw [norm_yhat H.hy₁]; norm_num) he
  · rw [hB] at he
    have hm : (T (shellInv (1 / 2) z).1, (4 / 3 - 2 / 3 * (shellInv (1 / 2) z).2) • y₁) ∈
        closedBall (0 : Fin K → ℝ) 1 ×ˢ closedBall (0 : Fin q' → ℝ) 2 :=
      ⟨sphere_subset_closedBall (outer_mem C hz h2).1,
        mem_closedBall_zero_iff.2 (by linarith)⟩
    have := H.h_inj hm (yhat_mem H.hy₁ hx') he
    simp only [Prod.mk.injEq] at this
    have h1 := mem_sphere_zero_iff_norm.1 (outer_mem C hz h2).1
    rw [this.1] at h1
    linarith

/-- The disc is injective on the cross-polytope. -/
theorem injOn_discC (H : Hyp u h A y₁) (C : ChartHyp T T') :
    InjOn (discC T A h y₁) (crossBall K) := by
  intro z hz z' hz' he
  by_cases h2 : 1 / 2 ≤ l1Norm z <;> by_cases h2' : 1 / 2 ≤ l1Norm z'
  · have he' := he
    rw [discC_outer h2, discC_outer h2'] at he'
    have := H.injOn_ann (outer_mem C hz h2) (outer_mem C hz' h2') he'
    simp only [Prod.mk.injEq] at this
    have hs := shell_mem hz h2
    have hs' := shell_mem hz' h2'
    have h1 : (shellInv (1 / 2) z).1 = (shellInv (1 / 2) z').1 := by
      rw [← C.inv (crossSphere_subset_crossBall hs.1),
        ← C.inv (crossSphere_subset_crossBall hs'.1), this.1]
    have h3 : shellInv (1 / 2) z = shellInv (1 / 2) z' := Prod.ext h1 this.2
    rw [← shellMap_shellInv (ε := 1 / 2) (by norm_num) (by norm_num) ⟨h2, hz⟩,
      ← shellMap_shellInv (ε := 1 / 2) (by norm_num) (by norm_num) ⟨h2', hz'⟩, h3]
  · exact absurd he (discC_outer_ne_inner H C hz h2 (not_le.1 h2'))
  · exact absurd he.symm (discC_outer_ne_inner H C hz' h2' (not_le.1 h2))
  · have h2 := (not_le.1 h2).le
    have h2' := (not_le.1 h2').le
    rw [discC_inner h2, discC_inner h2'] at he
    have := H.h_inj (yhat_mem H.hy₁ (C.maps (two_smul_mem h2)))
      (yhat_mem H.hy₁ (C.maps (two_smul_mem h2'))) he
    simp only [Prod.mk.injEq] at this
    have h4 : (2 : ℝ) • z = (2 : ℝ) • z' := by
      rw [← C.inv (two_smul_mem h2), ← C.inv (two_smul_mem h2'), this.1]
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h4

/-- The disc is PL on the cross-polytope. -/
theorem isPLOn_discC (H : Hyp u h A y₁) (C : ChartHyp T T') :
    TauCeti.IsPLOn (discC T A h y₁) (crossBall K) := by
  have hsig : ∀ (z : Fin K → ℝ) (σ : Fin K → Bool), signLinear σ z ≤ l1Norm z := fun z σ => by
    rw [l1Norm_eq_sup']
    exact Finset.le_sup' (fun σ => signLinear σ z) (Finset.mem_univ σ)
  have hle : ∀ z : Fin K → ℝ, l1Norm z ≤ 1 / 2 ↔ ∀ σ, signLinear σ z ≤ 1 / 2 := fun z => by
    rw [l1Norm_eq_sup', Finset.sup'_le_iff]
    simp
  have hge : ∀ z : Fin K → ℝ, 1 / 2 ≤ l1Norm z → ∃ σ, 1 / 2 ≤ signLinear σ z := fun z hz => by
    rw [l1Norm_eq_sup', Finset.le_sup'_iff] at hz
    obtain ⟨σ, -, hσ⟩ := hz
    exact ⟨σ, hσ⟩
  set Cn : Set (Fin K → ℝ) :=
    ⋂ σ : Fin K → Bool, {z | (signLinear σ).toContinuousAffineMap z ≤ 1 / 2} with hCndef
  have hCn : IsConvexPolyhedron Cn :=
    isConvexPolyhedron_iInter fun σ => isConvexPolyhedron_le' _ _
  have hmemCn : ∀ z, z ∈ Cn ↔ l1Norm z ≤ 1 / 2 := fun z => by
    rw [hle, hCndef, mem_iInter]
    simp
  refine isPLOn_of_cover (ι := Option (Fin K → Bool))
    (C := fun o => o.elim Cn fun σ => {z | 1 / 2 ≤ (signLinear σ).toContinuousAffineMap z})
    (fun o => by cases o <;> simp only [Option.elim] <;> first
      | exact hCn | exact isConvexPolyhedron_ge' _ _) (fun z _ => ?_) fun o => ?_
  · by_cases h2 : 1 / 2 ≤ l1Norm z
    · obtain ⟨σ, hσ⟩ := hge z h2
      exact mem_iUnion.2 ⟨some σ, by simpa using hσ⟩
    · exact mem_iUnion.2 ⟨none, (hmemCn z).2 (not_le.1 h2).le⟩
  · cases o with
    | none =>
      simp only [Option.elim]
      set L : (Fin K → ℝ) →ᴬ[ℝ] (Fin K → ℝ) :=
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin K → ℝ)).toContinuousAffineMap
      have hT2 : TauCeti.IsPLOn (fun z : Fin K → ℝ => T ((2 : ℝ) • z)) (crossBall K ∩ Cn) :=
        (C.pl.comp (isPLOn_continuousAffineMap L _)
          fun z (hz : z ∈ crossBall K ∩ Cn) => two_smul_mem ((hmemCn z).1 hz.2)).congr
            fun z _ => by simp [L]
      have hg : TauCeti.IsPLOn (fun z : Fin K → ℝ => (T ((2 : ℝ) • z), (2 / 3 : ℝ) • y₁))
          (crossBall K ∩ Cn) :=
        hT2.prodMk (isPLOn_continuousAffineMap
          (ContinuousAffineMap.const ℝ (Fin K → ℝ) ((2 / 3 : ℝ) • y₁)) _)
      exact (H.h_pl.isPLOn.comp hg fun z hz =>
        yhat_mem H.hy₁ (C.maps (two_smul_mem ((hmemCn z).1 hz.2)))).congr
          fun z hz => discC_inner ((hmemCn z).1 hz.2)
    | some σ =>
      simp only [Option.elim]
      have h2 : ∀ z ∈ crossBall K ∩ {z | 1 / 2 ≤ (signLinear σ).toContinuousAffineMap z},
          1 / 2 ≤ l1Norm z := fun z hz => by
        have : 1 / 2 ≤ signLinear σ z := by simpa using hz.2
        exact this.trans (hsig z σ)
      have hg : TauCeti.IsPLOn (fun z : Fin K → ℝ => (T (shellInv (1 / 2) z).1, (shellInv (1 / 2) z).2))
          (crossBall K ∩ {z | 1 / 2 ≤ (signLinear σ).toContinuousAffineMap z}) :=
        ((C.pl.prodMap (isPLOn_id univ)).comp (isPLOn_shellInv.mono (subset_univ _))
          fun z (hz : z ∈ crossBall K ∩ {z | 1 / 2 ≤ (signLinear σ).toContinuousAffineMap z}) =>
            ⟨crossSphere_subset_crossBall (shell_mem hz.1 (h2 z hz)).1,
            mem_univ _⟩).congr fun z _ => rfl
      exact (H.isPLOn_ann.comp hg fun z hz => outer_mem C hz.1 (h2 z hz)).congr
        fun z hz => discC_outer (h2 z hz)

end Disc

/-- **The killing disc** ((A4) of `TopComb.MW.LinearFrame.Model`). From the annulus `A` (from `u` to
`h(·, y₁)`, missing `h(I^{k+1} × {|y| < 3/2})`) and the embedded tube `h`, an embedded PL disc on
`[-1, 1]^K` bounded by `u`, made of points of the annulus and of the killing set
`{|x| = 1, |y| ≥ 1} ∪ {|y| = 1}` of the tube. -/
theorem exists_killDisc {u : (Fin K → ℝ) → Fin N → ℝ}
    {h : (Fin K → ℝ) × (Fin q' → ℝ) → Fin N → ℝ} {A : (Fin K → ℝ) × ℝ → Fin N → ℝ}
    {y₁ : Fin q' → ℝ} (H : Hyp u h A y₁) :
    ∃ D : (Fin K → ℝ) → Fin N → ℝ, IsPiecewiseAffineOn D (closedBall 0 1) ∧
      InjOn D (closedBall 0 1) ∧ EqOn D u (sphere 0 1) ∧
      ∀ x ∈ closedBall (0 : Fin K → ℝ) 1,
        (∃ p ∈ sphere (0 : Fin K → ℝ) 1 ×ˢ Icc (0 : ℝ) 1, D x = A p) ∨
        ∃ x' ∈ closedBall (0 : Fin K → ℝ) 1, ∃ y : Fin q' → ℝ, ‖y‖ ≤ 2 ∧
          ((‖x'‖ = 1 ∧ 1 ≤ ‖y‖) ∨ ‖y‖ = 1) ∧ D x = h (x', y) := by
  obtain ⟨T, T', hT, hT', hTm, hT'm, hT'T, hTT', hTs, -⟩ := exists_plCubeChart K
  have C : ChartHyp T T' := ⟨hT, hTm, hT'T, hTs⟩
  refine ⟨discC T A h y₁ ∘ T', ?_, ?_, ?_, ?_⟩
  · exact ((isPLOn_discC H C).comp hT' hT'm).isPiecewiseAffineOn_of_isCompact
      (isCompact_closedBall _ _)
  · exact (injOn_discC H C).comp hTT'.injOn hT'm
  · intro x hx
    have hxb := sphere_subset_closedBall hx
    have hz := hT'm hxb
    have hcs : T' x ∈ crossSphere K := (hTs _ hz).1 (by rw [hTT' hxb]; exact hx)
    have h2 : (1 : ℝ) / 2 ≤ l1Norm (T' x) := by rw [mem_crossSphere.1 hcs]; norm_num
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rw [Function.comp_apply, discC_outer h2, shellInv_sphere hcs]
    simp only [ann, h0, ↓reduceIte, mul_zero]
    rw [hTT' hxb, H.A0 x hx]
  · intro x hx
    have hz := hT'm hx
    rw [Function.comp_apply]
    by_cases h2 : 1 / 2 ≤ l1Norm (T' x)
    · have hm := outer_mem C hz h2
      rcases H.ann_cases hm with ⟨-, hm', hA⟩ | ⟨-, hn1, hn2, hB⟩
      · exact Or.inl ⟨_, hm', by rw [discC_outer h2, hA]⟩
      · exact Or.inr ⟨_, sphere_subset_closedBall hm.1, _, by linarith,
          Or.inl ⟨mem_sphere_zero_iff_norm.1 hm.1, hn1⟩, by rw [discC_outer h2, hB]⟩
    · have h2' := not_le.1 h2
      exact Or.inr ⟨_, (inner_mem C h2').1, (2 / 3 : ℝ) • y₁,
        by rw [norm_yhat H.hy₁]; norm_num, Or.inr (norm_yhat H.hy₁), discC_inner h2'.le⟩

end KillDisc

end TopComb.MW.LinearFrame
