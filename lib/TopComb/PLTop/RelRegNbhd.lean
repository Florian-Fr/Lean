module

public import TopComb.MW.PLB.CutDown.Discharge
public import TopComb.MW.LML.UpperCollapse
public import TopComb.PLTop.PLKit.PLOps

@[expose] public section

/-!
# Relative regular neighbourhoods: sublevel balls meeting a collared boundary piece

`TopComb.MW.L4.collapsibleSublevelBallStmt` (RS 3.27 for sublevel sets) gives PL balls around a
collapsible polyhedron in the **interior** of a PL manifold. Weber's Lemma 5 ([We67, §6]; the
ball `J`) needs the relative case: a collapsible `C` in the outer side `{g ≥ 0}` of a
hypersurface `L` (there `L = ∂N`), meeting `L` in `C ∩ L`, whose sublevel neighbourhood is a ball
that meets `L` in its boundary.

The hypersurface is given with a **two-sided product collar** (`IsTwoSidedCollar`): an injective
PL map `κ : L × [-1,1] → Q` with `κ (y, 0) = y`, a PL height `g` on `Q` with `g (κ (y, t)) = t`
and a PL inverse `ρ` of `κ` on `{-1 ≤ g ≤ 1}`. The neighbourhood function `ψ` is constant along
the collar lines, and its zero set on the outer side is `C`.

* `RelRegNbhd.eventually_relSublevel_ball`: for all small `ε > 0`, the outer sublevel set
  `J = {x ∈ Q | 0 ≤ g x ∧ ψ x ≤ ε}` is a PL `m`-ball, and its boundary is the level set
  `{x ∈ Q | 0 ≤ g x ∧ ψ x = ε}` together with `J ∩ L = {y ∈ L | ψ y ≤ ε}`.

## Route

Extend `C` into the inner side along the collar: `C⁺ = C ∪ κ((C ∩ L) × [-1/2, 0])`. It is the
zero set of `ψ⁺ = ψ + pen ∘ g`, where `pen t = min (1/2) (max 0 (-1/2 - t))`; it collapses onto
`C` (a cylinder over `C ∩ L` collapses onto its end, `collapses_prod_interval`), hence onto a
point, and it lies in the interior of `Q`. So `J⁺ = {ψ⁺ ≤ ε}` is a ball. The squeeze
`κ (y, t) ↦ κ (y, sq (ε - ψ y) t)` of the collar lines, with `sq h t = min (t + 1/2 + h) ((t+1)/2)`
(PL in `(h, t)`, mapping `[-1/2 - h, 1]` onto `[0, 1]` and fixing `1`), and the identity above
the collar, is a PL homeomorphism `J⁺ ≅ J`. It carries the level set `{ψ⁺ = ε}` onto the level
set `{ψ = ε}` of `J` together with `J ∩ L` (the bottoms of the collar lines).
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.RelRegNbhd

/-! ### The squeeze of a collar line -/

/-- The squeeze of a collar line: `[-1/2 - h, 1]` onto `[0, 1]`, increasing, PL in `(h, t)`. -/
def sq (h t : ℝ) : ℝ := min (t + 1 / 2 + h) ((t + 1) / 2)

/-- The inverse squeeze. -/
def sqInv (h u : ℝ) : ℝ := max (u - 1 / 2 - h) (2 * u - 1)

/-- The penalty below the level `-1/2`, capped at `1/2`. -/
def pen (t : ℝ) : ℝ := min (1 / 2) (max 0 (-1 / 2 - t))

theorem sqInv_sq (h t : ℝ) : sqInv h (sq h t) = t := by
  unfold sq sqInv
  rcases le_total (t + 1 / 2 + h) ((t + 1) / 2) with h1 | h1
  · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h1, max_eq_right (by linarith)]; ring

theorem sq_sqInv (h u : ℝ) : sq h (sqInv h u) = u := by
  unfold sq sqInv
  rcases le_total (2 * u - 1) (u - 1 / 2 - h) with h1 | h1
  · rw [max_eq_left h1, min_eq_left (by linarith)]; ring
  · rw [max_eq_right h1, min_eq_right (by linarith)]; ring

theorem sq_nonneg' {h t : ℝ} (hh : h ≤ 1 / 2) (ht : -1 / 2 - h ≤ t) : 0 ≤ sq h t :=
  le_min (by linarith) (by linarith)

theorem sq_le_one {h t : ℝ} (ht : t ≤ 1) : sq h t ≤ 1 :=
  min_le_of_right_le (by linarith)

theorem sq_one {h : ℝ} (hh : -1 / 2 ≤ h) : sq h 1 = 1 := by
  unfold sq; rw [min_eq_right (by linarith)]; norm_num

theorem sq_bottom {h : ℝ} (hh : h ≤ 1 / 2) : sq h (-1 / 2 - h) = 0 := by
  unfold sq; rw [min_eq_left (by linarith)]; ring

theorem le_sqInv {h u : ℝ} (hu : 0 ≤ u) : -1 / 2 - h ≤ sqInv h u :=
  le_max_of_le_left (by linarith)

theorem sqInv_le_one {h u : ℝ} (hh : 0 ≤ h) (hu : u ≤ 1) : sqInv h u ≤ 1 :=
  max_le (by linarith) (by linarith)

theorem sqInv_zero {h : ℝ} (hh : h ≤ 1 / 2) : sqInv h 0 = -1 / 2 - h := by
  unfold sqInv; rw [max_eq_left (by linarith)]; ring

theorem pen_nonneg (t : ℝ) : 0 ≤ pen t :=
  le_min (by norm_num) (le_max_left _ _)

theorem pen_eq_zero_iff {t : ℝ} : pen t = 0 ↔ -1 / 2 ≤ t := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : (0 : ℝ) < max 0 (-1 / 2 - t) := lt_max_of_lt_right (by linarith)
    have h2 : (0 : ℝ) < pen t := lt_min (by norm_num) h1
    linarith
  · intro h
    unfold pen
    rw [max_eq_left (by linarith)]
    norm_num

theorem pen_le {t h : ℝ} (hh : 0 ≤ h) (ht : -1 / 2 - h ≤ t) : pen t ≤ h :=
  min_le_of_right_le (max_le hh (by linarith))

theorem le_of_pen_le {t h : ℝ} (hh : h < 1 / 2) (ht : pen t ≤ h) : -1 / 2 - h ≤ t := by
  by_contra hlt
  push Not at hlt
  have h1 : h < max 0 (-1 / 2 - t) := lt_max_of_lt_right (by linarith)
  have h2 : h < pen t := lt_min hh h1
  linarith

theorem pen_of_ge {t : ℝ} (ht : -1 ≤ t) : pen t = max 0 (-1 / 2 - t) :=
  min_eq_right (max_le (by norm_num) (by linarith))

section PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {a b : E → ℝ}

theorem isPiecewiseAffineOn_sq (ha : TauCeti.IsPiecewiseAffineOn a S)
    (hb : TauCeti.IsPiecewiseAffineOn b S) :
    TauCeti.IsPiecewiseAffineOn (fun x => sq (a x) (b x)) S := by
  have h1 := (hb.add (TauCeti.isPiecewiseAffineOn_const (1 / 2 : ℝ) S)).add ha
  have h2 := (hb.add (TauCeti.isPiecewiseAffineOn_const (1 : ℝ) S)).clm_comp
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  refine (h1.min h2).congr fun x _ => ?_
  simp only [sq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  congr 1
  ring

theorem isPiecewiseAffineOn_pen (hb : TauCeti.IsPiecewiseAffineOn b S) :
    TauCeti.IsPiecewiseAffineOn (fun x => pen (b x)) S :=
  (TauCeti.isPiecewiseAffineOn_const (1 / 2 : ℝ) S).min
    ((TauCeti.isPiecewiseAffineOn_const (0 : ℝ) S).max
      ((TauCeti.isPiecewiseAffineOn_const (-1 / 2 : ℝ) S).sub hb))

end PL

/-! ### Two-sided collars -/

variable {s m : ℕ}

/-- A **two-sided product collar** of `L` in `Q`: an injective PL map `κ : L × [-1,1] → Q` with
`κ (y, 0) = y`, a PL height `g` on `Q` with `g (κ (y, t)) = t`, and a PL inverse `ρ` of `κ` on
the slab `{x ∈ Q | -1 ≤ g x ≤ 1}`, which is the image of `κ`. -/
structure IsTwoSidedCollar (Q L : Set (Fin s → ℝ)) (κ : (Fin s → ℝ) × ℝ → Fin s → ℝ)
    (ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ) (g : (Fin s → ℝ) → ℝ) : Prop where
  polyL : IsCompactPolyhedron L
  plκ : TauCeti.IsPiecewiseAffineOn κ (L ×ˢ Icc (-1 : ℝ) 1)
  mapsTo : MapsTo κ (L ×ˢ Icc (-1 : ℝ) 1) Q
  zero : ∀ y ∈ L, κ (y, 0) = y
  plg : TauCeti.IsPiecewiseAffineOn g Q
  gκ : ∀ p ∈ L ×ˢ Icc (-1 : ℝ) 1, g (κ p) = p.2
  plρ : TauCeti.IsPiecewiseAffineOn ρ {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1}
  ρκ : ∀ p ∈ L ×ˢ Icc (-1 : ℝ) 1, ρ (κ p) = p
  κρ : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 → ρ x ∈ L ×ˢ Icc (-1 : ℝ) 1 ∧ κ (ρ x) = x

namespace IsTwoSidedCollar

variable {Q L : Set (Fin s → ℝ)} {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ}
  {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ} {g : (Fin s → ℝ) → ℝ}

theorem subset (hc : IsTwoSidedCollar Q L κ ρ g) : L ⊆ Q := fun y hy => by
  have := hc.mapsTo (show (y, (0 : ℝ)) ∈ L ×ˢ Icc (-1 : ℝ) 1 from ⟨hy, by norm_num, by norm_num⟩)
  rwa [hc.zero y hy] at this

theorem g_eq_zero (hc : IsTwoSidedCollar Q L κ ρ g) {y : Fin s → ℝ} (hy : y ∈ L) : g y = 0 := by
  have := hc.gκ (y, 0) ⟨hy, by norm_num, by norm_num⟩
  rwa [hc.zero y hy] at this

theorem ρ_eq (hc : IsTwoSidedCollar Q L κ ρ g) {y : Fin s → ℝ} (hy : y ∈ L) : ρ y = (y, 0) := by
  have := hc.ρκ (y, 0) ⟨hy, by norm_num, by norm_num⟩
  rwa [hc.zero y hy] at this

/-- A point of the slab is `κ ((ρ x).1, g x)`. -/
theorem decomp (hc : IsTwoSidedCollar Q L κ ρ g) {x : Fin s → ℝ} (hx : x ∈ Q) (h1 : -1 ≤ g x)
    (h2 : g x ≤ 1) : (ρ x).1 ∈ L ∧ κ ((ρ x).1, g x) = x := by
  obtain ⟨hm, he⟩ := hc.κρ x hx h1 h2
  have h2' : (ρ x).2 = g x := by rw [← hc.gκ _ hm, he]
  refine ⟨hm.1, ?_⟩
  rw [← h2', Prod.mk.eta, he]

end IsTwoSidedCollar

/-! ### The squeeze map -/

section Squeeze

variable (κ : (Fin s → ℝ) × ℝ → Fin s → ℝ) (ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ)
  (g ψ : (Fin s → ℝ) → ℝ) (ε : ℝ)

/-- The squeeze of the collar lines at the level `ε`. -/
def squeeze (x : Fin s → ℝ) : Fin s → ℝ :=
  if g x ≤ 1 then κ ((ρ x).1, sq (ε - ψ x) (g x)) else x

/-- Its inverse. -/
def unsqueeze (x : Fin s → ℝ) : Fin s → ℝ :=
  if g x ≤ 1 then κ ((ρ x).1, sqInv (ε - ψ x) (g x)) else x

variable {κ ρ g ψ ε}

theorem squeeze_of_le {x : Fin s → ℝ} (h : g x ≤ 1) :
    squeeze κ ρ g ψ ε x = κ ((ρ x).1, sq (ε - ψ x) (g x)) := ite_eq_left h

theorem squeeze_of_lt {x : Fin s → ℝ} (h : 1 < g x) : squeeze κ ρ g ψ ε x = x :=
  ite_eq_right (not_le.2 h)

theorem unsqueeze_of_le {x : Fin s → ℝ} (h : g x ≤ 1) :
    unsqueeze κ ρ g ψ ε x = κ ((ρ x).1, sqInv (ε - ψ x) (g x)) := ite_eq_left h

theorem unsqueeze_of_lt {x : Fin s → ℝ} (h : 1 < g x) : unsqueeze κ ρ g ψ ε x = x :=
  ite_eq_right (not_le.2 h)

end Squeeze

/-! ### The relative sublevel ball -/

/-- **Relative sublevel balls.** Let `Q ⊆ ℝˢ` be a compact PL `m`-manifold and `L ⊆ Q` a compact
polyhedron with a two-sided product collar `(κ, ρ, g)`. Let `ψ ≥ 0` be PL on `Q`, constant along
the collar lines, with zero set `C` on the outer side `{g ≥ 0}`, where `C` is collapsible, and
suppose the zero points of `ψ` on `{g ≥ -1}` are PL interior points of `Q`. Then for all small
`ε > 0` the outer sublevel set `J = {x ∈ Q | 0 ≤ g x ∧ ψ x ≤ ε}` is a PL `m`-ball, whose boundary
is the level set `{x ∈ Q | 0 ≤ g x ∧ ψ x = ε}` together with `J ∩ L = {y ∈ L | ψ y ≤ ε}`. -/
theorem eventually_relSublevel_ball {Q L C : Set (Fin s → ℝ)}
    {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ} {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ}
    {g ψ : (Fin s → ℝ) → ℝ} (hQ : IsPLManifold m Q) (hc : IsTwoSidedCollar Q L κ ρ g)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ Q) (hψ0 : ∀ x ∈ Q, 0 ≤ ψ x)
    (hψκ : ∀ p ∈ L ×ˢ Icc (-1 : ℝ) 1, ψ (κ p) = ψ p.1)
    (hCQ : C ⊆ Q) (hCg : ∀ x ∈ C, 0 ≤ g x) (hZ : ∀ x ∈ Q, 0 ≤ g x → (ψ x = 0 ↔ x ∈ C))
    (hcol : ∃ x₀ ∈ C, Collapses C {x₀})
    (hint : ∀ x ∈ Q, ψ x = 0 → -1 ≤ g x → IsPLInteriorPoint m Q x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE m {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x ≤ ε} ∧
      plBoundary m {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x ≤ ε} =
        {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x = ε} ∪ {x | x ∈ L ∧ ψ x ≤ ε} := by
  classical
  obtain ⟨x₀, hx₀C, hx₀⟩ := hcol
  have hLQ := hc.subset
  -- points of the slab and of the collar lines
  have hdec : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 →
      (ρ x).1 ∈ L ∧ κ ((ρ x).1, g x) = x ∧ ψ x = ψ (ρ x).1 := by
    intro x hx h1 h2
    obtain ⟨hyL, he⟩ := hc.decomp hx h1 h2
    refine ⟨hyL, he, ?_⟩
    have := hψκ ((ρ x).1, g x) ⟨hyL, h1, h2⟩
    rw [he] at this
    exact this
  have hfib : ∀ y ∈ L, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∈ Q ∧ g (κ (y, t)) = t ∧
      ρ (κ (y, t)) = (y, t) ∧ ψ (κ (y, t)) = ψ y := fun y hy t ht =>
    ⟨hc.mapsTo ⟨hy, ht⟩, hc.gκ _ ⟨hy, ht⟩, hc.ρκ _ ⟨hy, ht⟩, hψκ _ ⟨hy, ht⟩⟩
  -- the extended neighbourhood function and its zero set
  set ψp : (Fin s → ℝ) → ℝ := fun x => ψ x + pen (g x) with hψp_def
  have hψp : TauCeti.IsPiecewiseAffineOn ψp Q := hψ.add (isPiecewiseAffineOn_pen hc.plg)
  have hψp0 : ∀ x ∈ Q, 0 ≤ ψp x := fun x hx => add_nonneg (hψ0 x hx) (pen_nonneg _)
  have hCp_iff : ∀ x ∈ Q, ψp x = 0 ↔ ψ x = 0 ∧ -1 / 2 ≤ g x := by
    intro x hx
    rw [← pen_eq_zero_iff]
    have h0 := hψ0 x hx
    have h1 := pen_nonneg (g x)
    constructor
    · intro h
      change ψ x + pen (g x) = 0 at h
      constructor <;> linarith
    · rintro ⟨h2, h3⟩
      change ψ x + pen (g x) = 0
      rw [h2, h3, add_zero]
  set Cp := {x | x ∈ Q ∧ ψp x = 0} with hCp_def
  set C₀ := C ∩ L with hC₀_def
  have hCpoly : IsCompactPolyhedron C := isCompactPolyhedron_of_collapses_point hx₀
  have hC₀ : IsCompactPolyhedron C₀ := hCpoly.inter hc.polyL
  set X := κ '' (C₀ ×ˢ Icc (-1 / 2 : ℝ) 0) with hX_def
  have hCpeq : Cp = X ∪ C := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨hψx, hgx⟩ := (hCp_iff x hx).1 h0
      by_cases hg0 : 0 ≤ g x
      · exact Or.inr ((hZ x hx hg0).1 hψx)
      · push Not at hg0
        obtain ⟨hyL, hκx, hψy⟩ := hdec x hx (by linarith) (by linarith)
        refine Or.inl ⟨((ρ x).1, g x), ⟨⟨?_, hyL⟩, hgx, hg0.le⟩, hκx⟩
        exact (hZ _ (hLQ hyL) (hc.g_eq_zero hyL).ge).1 (by rw [← hψy]; exact hψx)
    · rintro (⟨⟨y, t⟩, ⟨⟨hyC, hyL⟩, ht1, ht2⟩, rfl⟩ | hxC)
      · obtain ⟨hQ', hg', -, hψ'⟩ := hfib y hyL t ⟨by linarith, by linarith⟩
        refine ⟨hQ', (hCp_iff _ hQ').2 ⟨?_, by rw [hg']; exact ht1⟩⟩
        rw [hψ']
        exact (hZ y (hLQ hyL) (hc.g_eq_zero hyL).ge).2 hyC
      · exact ⟨hCQ hxC, (hCp_iff _ (hCQ hxC)).2
          ⟨(hZ x (hCQ hxC) (hCg x hxC)).2 hxC, by linarith [hCg x hxC]⟩⟩
  -- `C⁺` collapses onto `C`
  have hXcol : Collapses X C₀ := by
    have hcyl := MW.LinearFrame.LML.collapses_prod_interval hC₀
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have hGmaps : MapsTo (fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2)) (C₀ ×ˢ Icc 0 (1 / 2))
        (L ×ˢ Icc (-1 : ℝ) 1) := by
      rintro ⟨y, t⟩ ⟨hy, ht0, ht1⟩
      exact ⟨hy.2, by simp only; linarith, by simp only; linarith⟩
    have hlin : TauCeti.IsPiecewiseAffineOn (fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2))
        (C₀ ×ˢ Icc 0 (1 / 2)) :=
      (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (((ContinuousLinearMap.fst ℝ (Fin s → ℝ) ℝ).prod
          (-ContinuousLinearMap.snd ℝ (Fin s → ℝ) ℝ)).toContinuousAffineMap) _).congr
        fun p _ => by simp
    have hGpl := hc.plκ.comp hlin hGmaps
    have hGinj : InjOn (κ ∘ fun p : (Fin s → ℝ) × ℝ => (p.1, -p.2)) (C₀ ×ˢ Icc 0 (1 / 2)) := by
      rintro ⟨y, t⟩ hp ⟨y', t'⟩ hp' h
      have h1 := hc.ρκ _ (hGmaps hp)
      have h2 := hc.ρκ _ (hGmaps hp')
      have h3 := congrArg ρ h
      simp only [Function.comp_apply] at h3
      rw [h1, h2] at h3
      simp only [Prod.mk.injEq, neg_inj] at h3
      rw [h3.1, h3.2]
    have hcol' := hcyl.image_of_isPLOn (hC₀.isCompact.prod isCompact_singleton) hGpl.isPLOn
      hGinj
    convert hcol' using 1
    · ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, rfl⟩
        exact ⟨(y, -t), ⟨hy, by simp only; linarith, by simp only; linarith⟩, by simp⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, rfl⟩
        exact ⟨(y, -t), ⟨hy, by linarith, by linarith⟩, rfl⟩
    · ext x
      constructor
      · intro hx
        exact ⟨(x, 0), ⟨hx, rfl⟩, by simp [hc.zero x hx.2]⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
        rw [mem_singleton_iff] at ht
        subst ht
        simpa [hc.zero y hy.2] using hy
  have hCpcol : Collapses Cp {x₀} := by
    rw [hCpeq]
    have h1 := hXcol.union_right (W := C) hCpoly.isClosed (by
      rintro x ⟨hxC, ⟨⟨y, t⟩, ⟨hy, ht1, ht2⟩, rfl⟩⟩
      have hg := hCg _ hxC
      rw [(hfib y hy.2 t ⟨by linarith, by linarith⟩).2.1] at hg
      have ht : t = 0 := le_antisymm ht2 hg
      subst ht
      rw [hc.zero y hy.2]
      exact hy)
    have hU : C₀ ∪ C = C := union_eq_right.2 inter_subset_left
    rw [hU] at h1
    exact h1.trans hx₀
  have hCpint : ∀ x ∈ Cp, IsPLInteriorPoint m Q x := by
    rintro x ⟨hx, h0⟩
    obtain ⟨h1, h2⟩ := (hCp_iff x hx).1 h0
    exact hint x hx h1 (by linarith)
  have hx₀Cp : x₀ ∈ Cp := by rw [hCpeq]; exact Or.inr hx₀C
  have hball := MW.L4.collapsibleSublevelBallStmt s m Q Cp ψp hQ ⟨x₀, hx₀Cp, hCpcol⟩
    (fun x hx => hx.1) hCpint hψp hψp0 (fun x hx => ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩)
  filter_upwards [hball, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε hε hεI
  obtain ⟨a, hapl, hainj, haim, hasph⟩ := hε
  obtain ⟨hε0, hε1⟩ := hεI
  set Jp := {x ∈ Q | ψp x ≤ ε} with hJp_def
  set J := {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x ≤ ε} with hJ_def
  have hJp1 : ∀ x ∈ Jp, ψ x ≤ ε ∧ -1 / 2 - (ε - ψ x) ≤ g x := by
    rintro x ⟨hx, hle⟩
    change ψ x + pen (g x) ≤ ε at hle
    have hpen := pen_nonneg (g x)
    have h0 := hψ0 x hx
    exact ⟨by linarith, le_of_pen_le (by linarith) (by linarith)⟩
  -- the squeeze maps `J⁺` onto `J`
  set Φ := squeeze κ ρ g ψ ε with hΦ_def
  set Φ' := unsqueeze κ ρ g ψ ε with hΦ'_def
  have hmaps : ∀ x ∈ Jp, Φ x ∈ J ∧ Φ' (Φ x) = x := by
    intro x hxJ
    obtain ⟨hψx, hgx⟩ := hJp1 x hxJ
    have hx : x ∈ Q := hxJ.1
    have h0 := hψ0 x hx
    by_cases h1 : g x ≤ 1
    · obtain ⟨hyL, hκx, hψy⟩ := hdec x hx (by linarith) h1
      have hu0 : 0 ≤ sq (ε - ψ x) (g x) := sq_nonneg' (by linarith) hgx
      have hu1 : sq (ε - ψ x) (g x) ≤ 1 := sq_le_one h1
      obtain ⟨hQ', hg', hρ', hψ'⟩ := hfib _ hyL (sq (ε - ψ x) (g x)) ⟨by linarith, hu1⟩
      rw [hΦ_def, squeeze_of_le h1]
      refine ⟨⟨hQ', by rw [hg']; exact hu0, by rw [hψ', ← hψy]; exact hψx⟩, ?_⟩
      rw [hΦ'_def, unsqueeze_of_le (by rw [hg']; exact hu1), hρ', hg', hψ', ← hψy, sqInv_sq]
      exact hκx
    · push Not at h1
      rw [hΦ_def, squeeze_of_lt h1, hΦ'_def, unsqueeze_of_lt h1]
      exact ⟨⟨hx, by linarith, hψx⟩, rfl⟩
  have hsurj : ∀ x ∈ J, Φ' x ∈ Jp ∧ Φ (Φ' x) = x := by
    rintro x ⟨hx, hg0, hψx⟩
    have h0 := hψ0 x hx
    by_cases h1 : g x ≤ 1
    · obtain ⟨hyL, hκx, hψy⟩ := hdec x hx (by linarith) h1
      have ht0 : -1 / 2 - (ε - ψ x) ≤ sqInv (ε - ψ x) (g x) := le_sqInv hg0
      have ht1 : sqInv (ε - ψ x) (g x) ≤ 1 := sqInv_le_one (by linarith) h1
      obtain ⟨hQ', hg', hρ', hψ'⟩ := hfib _ hyL (sqInv (ε - ψ x) (g x)) ⟨by linarith, ht1⟩
      rw [hΦ'_def, unsqueeze_of_le h1]
      refine ⟨⟨hQ', ?_⟩, ?_⟩
      · change ψ _ + pen (g _) ≤ ε
        rw [hψ', hg', ← hψy]
        have := pen_le (by linarith) ht0
        linarith
      · rw [hΦ_def, squeeze_of_le (by rw [hg']; exact ht1), hρ', hg', hψ', ← hψy, sq_sqInv]
        exact hκx
    · push Not at h1
      rw [hΦ'_def, unsqueeze_of_lt h1, hΦ_def, squeeze_of_lt h1]
      refine ⟨⟨hx, ?_⟩, rfl⟩
      change ψ x + pen (g x) ≤ ε
      rw [pen_eq_zero_iff.2 (by linarith), add_zero]
      exact hψx
  have hinj : InjOn Φ Jp := fun x hx x' hx' h => by
    rw [← (hmaps x hx).2, ← (hmaps x' hx').2, h]
  have himg : Φ '' Jp = J := by
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact (hmaps x' hx').1
    · intro hx
      exact ⟨Φ' x, (hsurj x hx).1, (hsurj x hx).2⟩
  -- the squeeze is PL
  have hJpoly : IsPolyhedron Jp := hQ.1.isPolyhedron.inter_sublevel hψp ε
  have hJA : ∀ x ∈ Jp, -1 ≤ g x := fun x hx => by
    obtain ⟨h1, h2⟩ := hJp1 x hx
    linarith [hψ0 x hx.1]
  have hΦpl : TauCeti.IsPiecewiseAffineOn Φ Jp := by
    set W := Jp ∩ {x | g x - 1 ≤ 0} with hW_def
    have hWA : W ⊆ {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} := fun x hx =>
      ⟨hx.1.1, hJA x hx.1, by have := hx.2; simp only [mem_ofPred_eq] at this; linarith⟩
    have hWQ : W ⊆ Q := fun x hx => hx.1.1
    have hfst : TauCeti.IsPiecewiseAffineOn (fun x => (ρ x).1) W :=
      (hc.plρ.mono hWA).clm_comp (ContinuousLinearMap.fst ℝ (Fin s → ℝ) ℝ)
    have hsq : TauCeti.IsPiecewiseAffineOn (fun x => sq (ε - ψ x) (g x)) W :=
      isPiecewiseAffineOn_sq ((TauCeti.isPiecewiseAffineOn_const ε W).sub (hψ.mono hWQ))
        (hc.plg.mono hWQ)
    have hGm := hfst.prodMk hsq
    have hGmaps : MapsTo (fun x => ((ρ x).1, sq (ε - ψ x) (g x))) W (L ×ˢ Icc (-1 : ℝ) 1) := by
      intro x hx
      obtain ⟨hψx, hgx⟩ := hJp1 x hx.1
      have h0 := hψ0 x hx.1.1
      have hg1 : g x ≤ 1 := by have := hx.2; simp only [mem_ofPred_eq] at this; linarith
      refine ⟨(hdec x hx.1.1 (hJA x hx.1) hg1).1, ?_, sq_le_one hg1⟩
      have := sq_nonneg' (h := ε - ψ x) (by linarith) hgx
      linarith
    have hF := hc.plκ.comp hGm hGmaps
    have hid : TauCeti.IsPiecewiseAffineOn (fun x : Fin s → ℝ => x) (Jp ∩ {x | 0 ≤ g x - 1}) :=
      TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.id ℝ (Fin s → ℝ)) _
    have hglue := TauCeti.IsPiecewiseAffineOn.glue_le hJpoly
      ((hc.plg.mono (sep_subset _ _)).sub (TauCeti.isPiecewiseAffineOn_const 1 Jp)) hF hid
      (by
        intro x hx hx1
        have hg1 : g x = 1 := by linarith
        have h0 := hψ0 x hx.1
        have hψx := (hJp1 x hx).1
        obtain ⟨-, hκx, -⟩ := hdec x hx.1 (by linarith) hg1.le
        simp only [Function.comp_apply]
        rw [hg1, sq_one (by linarith), ← hg1]
        exact hκx)
    refine hglue.congr fun x _ => ?_
    dsimp only
    by_cases h1 : g x ≤ 1
    · rw [hΦ_def, squeeze_of_le h1, ite_eq_left (show g x - 1 ≤ 0 by linarith)]
      rfl
    · rw [hΦ_def, squeeze_of_lt (not_le.1 h1),
        ite_eq_right (show ¬ (g x - 1 ≤ 0) from fun h => h1 (by linarith))]
  -- the charts
  have hapl' : TauCeti.IsPLOn (fun z => a ((MW.L4.CutDown.toUnit m).symm z)) (unitCube m) :=
    (hapl.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (MW.L4.CutDown.toUnit m).symm.toContinuousAffineMap _)
      fun z hz => MW.L4.CutDown.toUnit_symm_mem hz).isPLOn
  have hainj' : InjOn (fun z => a ((MW.L4.CutDown.toUnit m).symm z)) (unitCube m) :=
    fun z hz z' hz' h => (MW.L4.CutDown.toUnit m).symm.injective
      (hainj (MW.L4.CutDown.toUnit_symm_mem hz) (MW.L4.CutDown.toUnit_symm_mem hz') h)
  have haim' : (fun z => a ((MW.L4.CutDown.toUnit m).symm z)) '' unitCube m = Jp := by
    rw [← haim, ← MW.L4.CutDown.toUnit_symm_image, image_image]
  set e₀ := PLEquiv.ofInjOn' (isCell_unitCube m).isCompactPolyhedron hapl' hainj' haim'
  have hJpc : IsCompactPolyhedron Jp :=
    e₀.isCompactPolyhedron (isCell_unitCube m).isCompactPolyhedron
  set e₁ := PLEquiv.ofInjOn' hJpc hΦpl.isPLOn hinj himg
  set e := e₀.trans e₁
  have he : ∀ z : unitCube m, (e.toHomeomorph z : Fin s → ℝ) =
      Φ (a ((MW.L4.CutDown.toUnit m).symm z)) := fun z => by
    simp [e, e₀, e₁, PLEquiv.trans]
  refine ⟨⟨e⟩, ?_⟩
  -- the boundary
  have hfr : ∀ z ∈ unitCube m,
      (z ∈ frontier (unitCube m) ↔ (MW.L4.CutDown.toUnit m).symm z ∈ sphere (0 : Fin m → ℝ) 1) := by
    intro z _
    have h1 := (MW.L4.CutDown.toUnit m).toHomeomorph.image_frontier (Cube m)
    rw [show ⇑(MW.L4.CutDown.toUnit m).toHomeomorph = ⇑(MW.L4.CutDown.toUnit m) from rfl,
      MW.L4.CutDown.toUnit_image,
      frontier_closedBall (0 : Fin m → ℝ) one_ne_zero] at h1
    rw [← h1]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [ContinuousAffineEquiv.symm_apply_apply]
    · intro h
      exact ⟨_, h, by rw [ContinuousAffineEquiv.apply_symm_apply]⟩
  have hbd : plBoundary m J = Φ '' {x | x ∈ Jp ∧ ψp x = ε} := by
    rw [e.plBoundary_eq]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [he]
      have hu := MW.L4.CutDown.toUnit_symm_mem z.2
      refine ⟨a ((MW.L4.CutDown.toUnit m).symm z), ⟨?_, ?_⟩, rfl⟩
      · rw [← haim]; exact ⟨_, hu, rfl⟩
      · exact (hasph _ hu).2 ((hfr z z.2).1 hz)
    · rintro ⟨x', ⟨hx', hx'ε⟩, rfl⟩
      rw [← haim] at hx'
      obtain ⟨u, hu, rfl⟩ := hx'
      have hz : MW.L4.CutDown.toUnit m u ∈ unitCube m := by
        rw [← MW.L4.CutDown.toUnit_image]; exact ⟨u, hu, rfl⟩
      refine ⟨⟨_, hz⟩, (hfr _ hz).2 ?_, ?_⟩
      · rw [ContinuousAffineEquiv.symm_apply_apply]; exact (hasph u hu).1 hx'ε
      · rw [he]; simp only [ContinuousAffineEquiv.symm_apply_apply]
  rw [hbd]
  ext x
  constructor
  · rintro ⟨x', ⟨hx'J, hx'ε⟩, rfl⟩
    have hJ := (hmaps x' hx'J).1
    have hx' : x' ∈ Q := hx'J.1
    have h0 := hψ0 x' hx'
    change ψ x' + pen (g x') = ε at hx'ε
    have hpen := pen_nonneg (g x')
    by_cases h1 : g x' ≤ 1
    · obtain ⟨hyL, hκx, hψy⟩ := hdec x' hx' (hJA x' hx'J) h1
      by_cases hp : pen (g x') = 0
      · left
        refine ⟨hJ.1, hJ.2.1, ?_⟩
        rw [hΦ_def, squeeze_of_le h1]
        have hu0 : 0 ≤ sq (ε - ψ x') (g x') := sq_nonneg' (by linarith) (hJp1 x' hx'J).2
        rw [(hfib _ hyL _ ⟨by linarith, sq_le_one h1⟩).2.2.2, ← hψy]
        linarith
      · right
        have hlt : g x' < -1 / 2 := by
          by_contra hge; push Not at hge; exact hp (pen_eq_zero_iff.2 hge)
        rw [pen_of_ge (hJA x' hx'J), max_eq_right (by linarith)] at hx'ε
        have ht : g x' = -1 / 2 - (ε - ψ x') := by linarith
        rw [hΦ_def, squeeze_of_le h1, ht, sq_bottom (by linarith), hc.zero _ hyL]
        exact ⟨hyL, by rw [← hψy]; linarith⟩
    · push Not at h1
      left
      rw [hΦ_def, squeeze_of_lt h1]
      rw [pen_eq_zero_iff.2 (by linarith), add_zero] at hx'ε
      exact ⟨hx', by linarith, hx'ε⟩
  · rintro (⟨hx, hg0, hψx⟩ | ⟨hxL, hψx⟩)
    · have hxJ : x ∈ J := ⟨hx, hg0, hψx.le⟩
      obtain ⟨hJp, hΦΦ'⟩ := hsurj x hxJ
      refine ⟨Φ' x, ⟨hJp, ?_⟩, hΦΦ'⟩
      change ψ _ + pen (g _) = ε
      by_cases h1 : g x ≤ 1
      · obtain ⟨hyL, hκx, hψy⟩ := hdec x hx (by linarith) h1
        have ht1 : sqInv (ε - ψ x) (g x) ≤ 1 := sqInv_le_one (by linarith) h1
        have ht0 : -1 / 2 - (ε - ψ x) ≤ sqInv (ε - ψ x) (g x) := le_sqInv hg0
        obtain ⟨-, hg', -, hψ'⟩ := hfib _ hyL (sqInv (ε - ψ x) (g x))
          ⟨by linarith [hψ0 x hx], ht1⟩
        rw [hΦ'_def, unsqueeze_of_le h1, hψ', hg', ← hψy, hψx, pen_eq_zero_iff.2 (by
          rw [hψx, sub_self] at ht0; rw [sub_self]; linarith), add_zero]
      · push Not at h1
        rw [hΦ'_def, unsqueeze_of_lt h1, hψx, pen_eq_zero_iff.2 (by linarith), add_zero]
    · have hx := hLQ hxL
      have hg0 := hc.g_eq_zero hxL
      have hxJ : x ∈ J := ⟨hx, hg0.ge, hψx⟩
      obtain ⟨hJp, hΦΦ'⟩ := hsurj x hxJ
      refine ⟨Φ' x, ⟨hJp, ?_⟩, hΦΦ'⟩
      change ψ _ + pen (g _) = ε
      have h0 := hψ0 x hx
      have hρx := hc.ρ_eq hxL
      have ht : sqInv (ε - ψ x) (g x) = -1 / 2 - (ε - ψ x) := by
        rw [hg0, sqInv_zero (by linarith)]
      obtain ⟨-, hg', -, hψ'⟩ := hfib x hxL (sqInv (ε - ψ x) (g x))
        ⟨by rw [ht]; linarith, by rw [ht]; linarith⟩
      rw [hΦ'_def, unsqueeze_of_le (by rw [hg0]; norm_num), hρx, hψ', hg', ht,
        pen_of_ge (by linarith), max_eq_right (by linarith)]
      ring

/-- **Relative sublevel ball pairs.** If the hypotheses of `eventually_relSublevel_ball` hold in
`Q` and, for the restricted data, in a compact PL `k`-manifold `V ⊆ Q` (with the collar of
`L ∩ V` in `V` and the zero set `C ∩ V`), then for all small `ε > 0` the outer sublevel set of `V`
is a proper `k`-ball in the outer sublevel set of `Q`. -/
theorem eventually_relSublevel_properPair {k : ℕ} {Q V L C : Set (Fin s → ℝ)}
    {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ} {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ}
    {g ψ : (Fin s → ℝ) → ℝ} (hQ : IsPLManifold m Q) (hV : IsPLManifold k V) (hVQ : V ⊆ Q)
    (hc : IsTwoSidedCollar Q L κ ρ g) (hcV : IsTwoSidedCollar V (L ∩ V) κ ρ g)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ Q) (hψ0 : ∀ x ∈ Q, 0 ≤ ψ x)
    (hψκ : ∀ p ∈ L ×ˢ Icc (-1 : ℝ) 1, ψ (κ p) = ψ p.1)
    (hCQ : C ⊆ Q) (hCg : ∀ x ∈ C, 0 ≤ g x) (hZ : ∀ x ∈ Q, 0 ≤ g x → (ψ x = 0 ↔ x ∈ C))
    (hcol : ∃ x₀ ∈ C, Collapses C {x₀}) (hcolV : ∃ x₀ ∈ C ∩ V, Collapses (C ∩ V) {x₀})
    (hint : ∀ x ∈ Q, ψ x = 0 → -1 ≤ g x → IsPLInteriorPoint m Q x)
    (hintV : ∀ x ∈ V, ψ x = 0 → -1 ≤ g x → IsPLInteriorPoint k V x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProperBallPair m k {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x ≤ ε}
      {x | x ∈ V ∧ 0 ≤ g x ∧ ψ x ≤ ε} := by
  have h1 := eventually_relSublevel_ball hQ hc hψ hψ0 hψκ hCQ hCg hZ hcol hint
  have h2 := eventually_relSublevel_ball (C := C ∩ V) hV hcV (hψ.mono hVQ)
    (fun x hx => hψ0 x (hVQ hx)) (fun p hp => hψκ p ⟨hp.1.1, hp.2⟩) inter_subset_right
    (fun x hx => hCg x hx.1)
    (fun x hx hg => by rw [hZ x (hVQ hx) hg]; exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩) hcolV hintV
  filter_upwards [h1, h2] with ε ⟨hJ, hJb⟩ ⟨hJV, hJVb⟩
  refine ⟨⟨hJ, hJV, fun x hx => ⟨hVQ hx.1, hx.2⟩⟩, ?_⟩
  rw [hJb, hJVb]
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hxV, hg, hle⟩, ⟨-, -, heq⟩ | ⟨hxL, -⟩⟩
    · exact Or.inl ⟨hxV, hg, heq⟩
    · exact Or.inr ⟨⟨hxL, hxV⟩, hle⟩
  · rintro (⟨hxV, hg, heq⟩ | ⟨⟨hxL, hxV⟩, hle⟩)
    · exact ⟨⟨hxV, hg, heq.le⟩, Or.inl ⟨hVQ hxV, hg, heq⟩⟩
    · exact ⟨⟨hxV, (hc.g_eq_zero hxL).ge, hle⟩, Or.inr ⟨hxL, hle⟩⟩

end TopComb.RelRegNbhd
