module

public import TopComb.HW.FKTCubeSphere
public import TopComb.HW.FKTCollar
public import TopComb.MW.LML.UpperCollapse

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 4 outside a convex body, Weber's `C₄` (W4)

In (v) of the proof of Lemma 5 ([We67, §6]) Weber applies Lemma 4 in `ℝ^m − N̊`, compactified by
a point at infinity, to `X = C₁ ∪ C₂ ∪ C₃`, and (vii) asks for general position. Here `N` is any
bounded convex set with interior points, and the trace is built without compactifying:

1. a generic point `c'` of the interior of `N` sees `X` injectively along rays;
2. the **sweep** `Sh` of `X` along the rays from `c'` out to a large cube sphere `∂B` around `c'`
   is the image of `X × [0, 1]` under `H (x, u) = c' + D⁻¹ (x - c')`,
   `D = max u (‖x - c'‖ / R + u / 2)`, which is projective on finitely many polyhedral pieces;
   its PL interpolation (`exists_pwProj_interp`) carries the collapse of the cylinder onto
   `X × 0` to a collapse `Sh ↘ E` onto the radial image `E` of `X` in `∂B`;
3. Lemma 3 in `∂B` (`exists_trace_cubeSphere`) gives a collapsible `C_top ⊇ E` in `∂B`, and
   `C = Sh ∪ C_top`.

The rays from an interior point leave the convex set for good, so `C` meets `N` only in `X`; a
generic `c'` lies on no line through `X` and a given set `Zⱼ`, so `C` meets `Zⱼ` only in `X`.

* `exists_trace_exterior`: **Weber's Lemma 4 in `ℝ^m − N̊`, with general position**;
  `exists_trace_exterior_bdd`: the same with a bound on `C`.
-/

noncomputable section

open Set Finset Module Metric

namespace TopComb.HW

variable {d : ℕ}

/-- A non-strict inequality between affine functions on a finite-dimensional space cuts out a
convex polyhedron. -/
theorem isConvexPolyhedron_affine_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f g : V →ᵃ[ℝ] ℝ) : TauCeti.IsConvexPolyhedron {x | f x ≤ g x} := by
  let h : V →ᴬ[ℝ] ℝ := ⟨f - g, (f - g).continuous_of_finiteDimensional⟩
  convert TauCeti.isConvexPolyhedron_setOf_le h using 2 with x
  simp [h]

/-! ### The sweep along the rays from a centre -/

section Sweep

/-- The denominator `D (x, u) = max u (‖x - c‖ / R + u / 2)` of the sweep. -/
def sweepDen (c : Fin d → ℝ) (R : ℝ) (q : (Fin d → ℝ) × ℝ) : ℝ :=
  max q.2 (‖q.1 - c‖ / R + q.2 / 2)

/-- The sweep `H (x, u) = c + D⁻¹ (x - c)`: `H (x, 1) = x` and `H (x, 0)` is the radial image of
`x` in the cube sphere `sphere c R`, for `‖x - c‖ ≤ R / 2`. -/
def sweepMap (c : Fin d → ℝ) (R : ℝ) (q : (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  c + (sweepDen c R q)⁻¹ • (q.1 - c)

/-- The affine denominator on a piece: `u`, or `ℓ x + u / 2` on a sector. -/
def sweepEll (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b β : Bool) :
    ((Fin d → ℝ) × ℝ) →ᵃ[ℝ] ℝ :=
  if β then AffineMap.snd else
    (sectorEll c R i b).comp AffineMap.fst + (1 / 2 : ℝ) • AffineMap.snd

/-- The affine numerator `q ↦ ℓ q • c + (q.1 - c)` on a piece. -/
def sweepNum (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b β : Bool) :
    ((Fin d → ℝ) × ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  (AffineMap.lineMap (0 : Fin d → ℝ) c).comp (sweepEll c R i b β) +
    (AffineMap.fst - AffineMap.const ℝ ((Fin d → ℝ) × ℝ) c)

theorem sweepNum_apply (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b β : Bool)
    (q : (Fin d → ℝ) × ℝ) : sweepNum c R i b β q = sweepEll c R i b β q • c + (q.1 - c) := by
  simp [sweepNum, AffineMap.lineMap_apply_module]

theorem sweepEll_true (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b : Bool) (q : (Fin d → ℝ) × ℝ) :
    sweepEll c R i b true q = q.2 := by
  simp [sweepEll]

theorem sweepEll_false (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b : Bool) (q : (Fin d → ℝ) × ℝ) :
    sweepEll c R i b false q = sectorEll c R i b q.1 + q.2 / 2 := by
  simp [sweepEll, div_eq_inv_mul]

/-- The piece `(i, b, β)`: the sector `(i, b)` and the branch `β` of the maximum. -/
def sweepPiece (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b β : Bool) : Set ((Fin d → ℝ) × ℝ) :=
  {q | q.1 ∈ cubeSector c i b} ∩
    (if β then {q | sweepEll c R i b false q ≤ q.2} else {q | q.2 ≤ sweepEll c R i b false q})

theorem isConvexPolyhedron_sweepPiece (c : Fin d → ℝ) (R : ℝ) (i : Fin d) (b β : Bool) :
    TauCeti.IsConvexPolyhedron (sweepPiece c R i b β) := by
  refine TauCeti.IsConvexPolyhedron.inter ?_ ?_
  · let F : ((Fin d → ℝ) × ℝ) →ᵃ[ℝ] (Fin d → ℝ) := AffineMap.fst
    exact (isConvexPolyhedron_cubeSector c i b).preimage ⟨F, F.continuous_of_finiteDimensional⟩
  · cases β
    · exact isConvexPolyhedron_affine_le AffineMap.snd (sweepEll c R i b false)
    · exact isConvexPolyhedron_affine_le (sweepEll c R i b false) AffineMap.snd

variable {c : Fin d → ℝ} {R : ℝ}

theorem sweepDen_eq {q : (Fin d → ℝ) × ℝ} {i : Fin d} {b β : Bool}
    (hq : q ∈ sweepPiece c R i b β) : sweepDen c R q = sweepEll c R i b β q := by
  have hn := norm_eq_of_mem_cubeSector hq.1
  have hell : ‖q.1 - c‖ / R = sectorEll c R i b q.1 := by
    rw [sectorEll_apply, hn]; ring
  rw [sweepDen, hell, ← sweepEll_false]
  cases β
  · exact max_eq_right hq.2
  · rw [sweepEll_true]; exact max_eq_left hq.2

theorem sweepDen_pos (hR : 0 < R) {q : (Fin d → ℝ) × ℝ} (hq1 : q.1 ≠ c) (hu : 0 ≤ q.2) :
    0 < sweepDen c R q := by
  have : 0 < ‖q.1 - c‖ / R := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hq1)) hR
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem sweepMap_eq_projMap (hR : 0 < R) {q : (Fin d → ℝ) × ℝ} {i : Fin d} {b β : Bool}
    (hq : q ∈ sweepPiece c R i b β) (hq1 : q.1 ≠ c) (hu : 0 ≤ q.2) :
    0 < sweepEll c R i b β q ∧
      sweepMap c R q = projMap (sweepNum c R i b β) (sweepEll c R i b β) q := by
  have hD := sweepDen_eq hq
  have hpos : 0 < sweepEll c R i b β q := hD ▸ sweepDen_pos hR hq1 hu
  refine ⟨hpos, ?_⟩
  rw [projMap, sweepNum_apply, smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
    sweepMap, hD]

theorem sweepDen_one (hR : 0 < R) {x : Fin d → ℝ} (hx : ‖x - c‖ ≤ R / 2) :
    sweepDen c R (x, 1) = 1 := by
  have : ‖x - c‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
  exact max_eq_left (by simp only; linarith)

theorem sweepMap_one (hR : 0 < R) {x : Fin d → ℝ} (hx : ‖x - c‖ ≤ R / 2) :
    sweepMap c R (x, 1) = x := by
  rw [sweepMap, sweepDen_one hR hx, inv_one, one_smul, add_sub_cancel]

theorem sweepMap_zero (hR : 0 < R) {x : Fin d → ℝ} (hxc : x ≠ c) :
    sweepMap c R (x, 0) = cubeRad c R x := by
  have hpos : 0 < ‖x - c‖ / R := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hxc)) hR
  rw [sweepMap, sweepDen, cubeRad]
  simp only [zero_div, add_zero]
  rw [max_eq_right hpos.le, inv_div]

/-- `D (x, ·)` is strictly increasing. -/
theorem sweepDen_strictMono (x : Fin d → ℝ) : StrictMono fun u => sweepDen c R (x, u) := by
  intro u v huv
  simp only [sweepDen]
  exact max_lt (lt_of_lt_of_le huv (le_max_left _ _))
    (lt_of_lt_of_le (by linarith) (le_max_right _ _))

/-- On the sweep, `‖H (x, u) - c‖ = R` only for `u = 0`. -/
theorem eq_zero_of_norm_sweepMap (hR : 0 < R) {x : Fin d → ℝ} (hxc : x ≠ c) {u : ℝ}
    (hu : 0 ≤ u) (h : ‖sweepMap c R (x, u) - c‖ = R) : u = 0 := by
  have hD := sweepDen_pos hR (q := (x, u)) hxc hu
  have hn : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  rw [sweepMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD,
    inv_mul_eq_div, div_eq_iff hD.ne'] at h
  have hle : ‖x - c‖ / R + u / 2 ≤ sweepDen c R (x, u) := le_max_right _ _
  have : ‖x - c‖ / R = sweepDen c R (x, u) := by
    rw [div_eq_iff hR.ne', h, mul_comm]
  linarith

end Sweep

/-! ### Lemma 4 outside a convex body -/

/-- **Weber's Lemma 4 in `ℝ^m − N̊`, with general position** ([We67, §6], (v) and (vii) of the
proof of Lemma 5). Let `N` be a bounded convex set with interior points, and `X` a nonempty
compact polyhedron of dimension `≤ k`, `2k + 3 ≤ d`, missing the interior of `N`. Then `X` lies in
a collapsible compact polyhedron `C` of dimension `≤ k + 1` that meets `N` only in `X`, and meets
each of finitely many sets `Zⱼ` of dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ d`, only in `X`. If `X`, `N`
and the `Zⱼ` lie in the ball of radius `r₁` about `0`, then `C` lies in the ball of radius
`5 |r₁| + 2`. -/
theorem exists_trace_exterior_bdd {N' : Set (Fin d → ℝ)} (hNc : Convex ℝ N')
    (hNi : (interior N').Nonempty) {k : ℤ}
    {X : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 3 ≤ d) (hXN : X ∩ interior N' = ∅) {r : ℕ} (Z : Fin r → Set (Fin d → ℝ))
    (m : Fin r → ℤ) (hZ : ∀ j, DimLE (Z j) (m j)) (hZk : ∀ j, k + m j + 2 ≤ d) {r₁ : ℝ}
    (hr₁ : X ∪ N' ∪ ⋃ j, Z j ⊆ closedBall 0 r₁) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ C ∩ N' ⊆ X ∧ (∀ j, C ∩ Z j ⊆ X) ∧
      C ⊆ closedBall 0 (5 * |r₁| + 2) := by
  classical
  have hXk' := hXk
  obtain ⟨n, P, hXP, hP⟩ := hXk
  choose nZ Q hZQ hQ using hZ
  have hfin : finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  obtain ⟨x₀, hx₀⟩ := hXne
  have hk0 : 0 ≤ k := by
    obtain ⟨i, -⟩ := mem_iUnion.1 (hXP hx₀)
    have := hP i; omega
  have hd : 0 < d := by omega
  -- the generic centre
  have h1 : ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ i j, a ∉ P i ⊔ P j := by
    refine eventually_forall_not_mem_sup P P fun i j => ?_
    have := hP i; have := hP j
    rw [hfin]; omega
  have h2 : ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ l, ∀ i j, a ∉ P i ⊔ Q l j := by
    simp only [Filter.eventually_all]
    intro l
    have h := eventually_forall_not_mem_sup P (Q l) fun i j => by
      have := hP i; have := hQ l j; have := hZk l
      rw [hfin]; omega
    simpa only [Filter.eventually_all] using h
  obtain ⟨c, hcN, hc1, hc2⟩ := genericFilter.exists_mem isOpen_interior hNi (h1.and h2)
  have hcX : c ∉ X := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hXP h)
    exact hc1 i i ((le_sup_left : P i ≤ _) hi)
  have hne : ∀ x ∈ X, x ≠ c := fun x hx h => hcX (h ▸ hx)
  -- the radius
  have hcr : ‖c‖ ≤ |r₁| := (mem_closedBall_zero_iff.1 (hr₁ (Or.inl (Or.inr
    (interior_subset hcN))))).trans (le_abs_self r₁)
  set r₀ := 2 * |r₁| with hr₀_def
  have hr₀ : X ∪ N' ∪ ⋃ j, Z j ⊆ closedBall c r₀ := fun y hy => by
    have hy' := (mem_closedBall_zero_iff.1 (hr₁ hy)).trans (le_abs_self r₁)
    rw [mem_closedBall_iff_norm, hr₀_def]
    linarith [norm_sub_le y c]
  set R := 2 * (|r₀| + 1) with hR_def
  have hR : 0 < R := by positivity
  have hSR : ∀ y ∈ X ∪ N' ∪ ⋃ j, Z j, ‖y - c‖ < R / 2 := fun y hy => by
    have h1 := mem_closedBall_iff_norm.1 (hr₀ hy)
    have h2 := le_abs_self r₀
    rw [hR_def]; linarith
  have hXR : ∀ x ∈ X, ‖x - c‖ ≤ R / 2 := fun x hx => (hSR x (Or.inl (Or.inl hx))).le
  -- `X` is seen injectively along the rays from `c`
  have hrayX : ∀ x ∈ X, ∀ x' ∈ X, ∀ t : ℝ, x' - c = t • (x - c) → x' = x := by
    intro x hx x' hx' t ht
    by_contra hxx
    have ht1 : t ≠ 1 := by
      rintro rfl; rw [one_smul, sub_left_inj] at ht; exact hxx ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hXP hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hXP hx')
    have h1t : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
    have hc' : c = AffineMap.lineMap x x' (1 / (1 - t)) := by
      rw [AffineMap.lineMap_apply_module']
      have : x' - x = (1 - t) • (c - x) := by
        rw [show x' = c + t • (x - c) by rw [← ht]; abel]; module
      rw [this, smul_smul, one_div, inv_mul_cancel₀ h1t, one_smul]; abel
    exact hc1 i j (hc' ▸ lineMap_mem_sup hi hj _)
  -- the sweep
  set H := sweepMap c R with hH
  set W := X ×ˢ Icc (0 : ℝ) 1 with hW_def
  have hW : IsCompactPolyhedron W :=
    UKCollar.isCompactPolyhedron_prod hXp (UKCollar.isCompactPolyhedron_Icc 0 1)
  have hW0 : IsCompactPolyhedron (X ×ˢ ({0} : Set ℝ)) := by
    have := UKCollar.isCompactPolyhedron_prod hXp (UKCollar.isCompactPolyhedron_Icc (0 : ℝ) 0)
    rwa [Set.Icc_self] at this
  have hW0W : X ×ˢ ({0} : Set ℝ) ⊆ W :=
    prod_mono subset_rfl (by simp)
  have hHinj : InjOn H W := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩ ⟨x', u'⟩ ⟨hx', hu'⟩ hHH
    simp only [hH, sweepMap] at hHH
    have hD := sweepDen_pos hR (q := (x, u)) (hne x hx) hu.1
    have hD' := sweepDen_pos hR (q := (x', u')) (hne x' hx') hu'.1
    have e := add_left_cancel hHH
    have hxx : x' = x := hrayX x hx x' hx' (sweepDen c R (x', u') / sweepDen c R (x, u)) (by
      rw [div_eq_mul_inv, ← smul_smul, e, smul_smul, mul_inv_cancel₀ hD'.ne', one_smul])
    subst hxx
    have hv : x' - c ≠ 0 := sub_ne_zero.2 (hne x' hx')
    have hDD := inv_injective (smul_left_injective ℝ hv e)
    rw [(sweepDen_strictMono x').injective hDD]
  obtain ⟨κ, hκpl, hκinj, hκW, hκY⟩ := exists_pwProj_interp hW (J := Fin d × Bool × Bool)
    (P := fun p => W ∩ sweepPiece c R p.1 p.2.1 p.2.2)
    (fun p => hW.inter_isConvexPolyhedron (isConvexPolyhedron_sweepPiece c R _ _ _))
    (fun p => inter_subset_left)
    (fun q hq => by
      obtain ⟨i, b, hib⟩ := exists_mem_cubeSector hd c q.1
      by_cases hβ : sweepEll c R i b false q ≤ q.2
      · exact mem_iUnion.2 ⟨(i, b, true), hq, hib, by simpa using hβ⟩
      · exact mem_iUnion.2 ⟨(i, b, false), hq, hib, by simpa using (not_le.1 hβ).le⟩)
    (fun p => sweepNum c R p.1 p.2.1 p.2.2) (fun p => sweepEll c R p.1 p.2.1 p.2.2)
    (fun p q hq => (sweepMap_eq_projMap hR hq.2 (hne _ hq.1.1) hq.1.2.1).1)
    (fun p q hq => (sweepMap_eq_projMap hR hq.2 (hne _ hq.1.1) hq.1.2.1).2) hHinj
    (ι := Unit) (fun _ => hW0) (fun _ => hW0W)
  -- the radial image `E` of `X` in the cube sphere
  set E := H '' (X ×ˢ ({0} : Set ℝ)) with hE_def
  have hEκ : κ '' (X ×ˢ ({0} : Set ℝ)) = E := hκY ()
  have hES : E ⊆ sphere c R := by
    rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    rw [mem_singleton_iff] at hu
    subst hu
    rw [mem_sphere_iff_norm, hH, sweepMap_zero hR (hne x hx)]
    exact norm_cubeRad hR (hne x hx)
  have hEp : IsCompactPolyhedron E := by
    rw [← hEκ]; exact hW0.image (hκpl.mono hW0W).isPLOn
  have hX0 : X ×ˢ ({0} : Set ℝ) =
      (LinearMap.inl ℝ (Fin d → ℝ) ℝ).toAffineMap '' X := by
    ext ⟨x, u⟩
    constructor
    · rintro ⟨hx, hu⟩
      rw [mem_singleton_iff] at hu; subst hu
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      simp only [LinearMap.coe_toAffineMap, LinearMap.inl_apply, Prod.mk.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      exact ⟨hy, rfl⟩
  have hEk : DimLE E k := by
    rw [← hEκ]
    exact DimLE.image_of_isPiecewiseAffineOn hκpl (hX0 ▸ hXk'.image _) hW0W
  have hEne : E.Nonempty := ⟨_, ⟨(x₀, 0), ⟨hx₀, rfl⟩, rfl⟩⟩
  -- Lemma 3 in the cube sphere
  obtain ⟨Ct, ⟨z, hcolt⟩, hCtp, hCtk, hECt, hCtS, -⟩ := exists_trace_cubeSphere hR hEp hEne hEk
    hk hES (r := 0) Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
  have hCtfar : ∀ y ∈ Ct, ∀ y' ∈ X ∪ N' ∪ ⋃ j, Z j, y ≠ y' := by
    rintro y hy _ hy' rfl
    have h1 := mem_sphere_iff_norm.1 (hCtS hy)
    have h2 := hSR y hy'
    linarith
  -- points of the sweep
  have hsweep : ∀ q ∈ W, sweepDen c R q ≤ 1 ∧ 0 < sweepDen c R q ∧
      q.1 = sweepDen c R q • H q + (1 - sweepDen c R q) • c := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    have hD := sweepDen_pos hR (q := (x, u)) (hne x hx) hu.1
    refine ⟨?_, hD, ?_⟩
    · have : ‖x - c‖ / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith [hXR x hx]
      exact max_le hu.2 (by simp only; linarith [hu.2])
    · simp only [hH, sweepMap]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
      module
  have hsweep1 : ∀ q ∈ W, sweepDen c R q = 1 → H q = q.1 := by
    intro q hq h1
    simp only [hH, sweepMap, h1, inv_one, one_smul, add_sub_cancel]
  have hCR : ∀ y ∈ κ '' W ∪ Ct, ‖y - c‖ ≤ R := by
    rintro y (hy | hy)
    · rw [hκW] at hy
      obtain ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ := hy
      have hD := sweepDen_pos hR (q := (x, u)) (hne x hx) hu.1
      have hDge : ‖x - c‖ / R ≤ sweepDen c R (x, u) :=
        le_trans (by linarith [hu.1]) (le_max_right _ _)
      simp only [sweepMap, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hD.le]
      rw [inv_mul_le_iff₀ hD]
      rwa [div_le_iff₀ hR] at hDge
    · exact (mem_sphere_iff_norm.1 (hCtS hy)).le
  refine ⟨κ '' W ∪ Ct, ⟨z, ?_⟩, (hW.image hκpl.isPLOn).union hCtp, ?_, ?_, ?_, fun j => ?_,
    fun y hy => ?_⟩
  · -- the collapse
    have hcolW : Collapses W (X ×ˢ ({0} : Set ℝ)) :=
      MW.LinearFrame.LML.collapses_prod_interval hXp zero_lt_one
    have hcolSh := hcolW.image (hXp.isCompact.prod isCompact_singleton) hκpl hκinj
    rw [hEκ] at hcolSh
    have hint : Ct ∩ κ '' W ⊆ E := by
      rintro y ⟨hyC, hyW⟩
      rw [hκW] at hyW
      obtain ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ := hyW
      have hu0 := eq_zero_of_norm_sweepMap hR (hne x hx) hu.1
        (mem_sphere_iff_norm.1 (hCtS hyC))
      subst hu0
      exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
    have h := hcolSh.union_right hCtp.isClosed hint
    rw [union_eq_right.2 hECt] at h
    exact h.trans hcolt
  · -- dimension
    refine DimLE.union ?_ hCtk
    refine ⟨n, fun i => affineSpan ℝ (insert c (P i : Set (Fin d → ℝ))), ?_, fun i => ?_⟩
    · rw [hκW]
      rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hXP hx)
      refine mem_iUnion.2 ⟨i, ?_⟩
      have := mem_of_combo (A := affineSpan ℝ (insert c (P i : Set (Fin d → ℝ))))
        (subset_affineSpan ℝ _ (mem_insert _ _)) (subset_affineSpan ℝ _ (mem_insert_of_mem _ hi))
        (subset_affineSpan ℝ _ (mem_insert _ _)) (sweepDen c R (x, u))⁻¹ 0
      rw [sub_self, smul_zero, add_zero] at this
      exact this
    · have h1 : (finrank ℝ (affineSpan ℝ (insert c (P i : Set (Fin d → ℝ)))).direction : ℤ) ≤
          finrank ℝ (P i).direction + 1 := by
        exact_mod_cast finrank_direction_affineSpan_insert_le c (P i)
      have := hP i
      show (finrank ℝ (affineSpan ℝ (insert c (P i : Set (Fin d → ℝ)))).direction : ℤ) ≤ k + 1
      omega
  · -- `X ⊆ C`
    intro x hx
    refine Or.inl ?_
    rw [hκW]
    refine ⟨(x, 1), ⟨hx, by simp⟩, ?_⟩
    exact sweepMap_one hR (hXR x hx)
  · -- `C ∩ N ⊆ X`
    rintro y ⟨hyC | hyC, hyN⟩
    · rw [hκW] at hyC
      obtain ⟨q, hq, rfl⟩ := hyC
      obtain ⟨hle, hpos, heq⟩ := hsweep q hq
      rcases eq_or_lt_of_le hle with h1 | h1
      · show H q ∈ X
        rw [hsweep1 q hq h1]; exact hq.1
      · exfalso
        have hint : (1 - sweepDen c R q) • c + sweepDen c R q • H q ∈ interior N' :=
          hNc.combo_interior_self_mem_interior hcN hyN (by linarith) hpos.le (by ring)
        rw [add_comm, ← heq] at hint
        exact (Set.eq_empty_iff_forall_notMem.1 hXN) q.1 ⟨hq.1, hint⟩
    · exact absurd rfl (hCtfar y hyC y (Or.inl (Or.inr hyN)))
  · -- `C ∩ Zⱼ ⊆ X`
    rintro y ⟨hyC | hyC, hyZ⟩
    · rw [hκW] at hyC
      obtain ⟨q, hq, rfl⟩ := hyC
      obtain ⟨hle, hpos, heq⟩ := hsweep q hq
      rcases eq_or_lt_of_le hle with h1 | h1
      · show H q ∈ X
        rw [hsweep1 q hq h1]; exact hq.1
      · exfalso
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hXP hq.1)
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hZQ j hyZ)
        have h1D : 1 - sweepDen c R q ≠ 0 := by linarith
        have hc' : c = AffineMap.lineMap (H q) q.1 (1 / (1 - sweepDen c R q)) := by
          rw [AffineMap.lineMap_apply_module', heq,
            show sweepDen c R q • H q + (1 - sweepDen c R q) • c - H q =
              (1 - sweepDen c R q) • (c - H q) by module, smul_smul, one_div,
            inv_mul_cancel₀ h1D, one_smul, sub_add_cancel]
        exact hc2 j i l (sup_comm (P i) (Q j l) ▸ (hc' ▸ lineMap_mem_sup hl hi _))
    · exact absurd rfl (hCtfar y hyC y (Or.inr (mem_iUnion.2 ⟨j, hyZ⟩)))

  · -- the bound
    have h1 := hCR y hy
    rw [mem_closedBall_zero_iff]
    have h2 : |r₀| = 2 * |r₁| := by rw [hr₀_def, abs_mul, abs_two, abs_abs]
    have h3 : R = 4 * |r₁| + 2 := by rw [hR_def, h2]; ring
    calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 5 * |r₁| + 2 := by linarith

/-- **Weber's Lemma 4 in `ℝ^m − N̊`, with general position** ([We67, §6], (v) and (vii) of the
proof of Lemma 5). Let `N` be a bounded convex set with interior points, and `X` a nonempty
compact polyhedron of dimension `≤ k`, `2k + 3 ≤ d`, missing the interior of `N`. Then `X` lies in
a collapsible compact polyhedron `C` of dimension `≤ k + 1` that meets `N` only in `X`, and meets
each of finitely many bounded sets `Zⱼ` of dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ d`, only in `X`. -/
theorem exists_trace_exterior {N' : Set (Fin d → ℝ)} (hNc : Convex ℝ N')
    (hNb : Bornology.IsBounded N') (hNi : (interior N').Nonempty) {k : ℤ}
    {X : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 3 ≤ d) (hXN : X ∩ interior N' = ∅) {r : ℕ} (Z : Fin r → Set (Fin d → ℝ))
    (m : Fin r → ℤ) (hZ : ∀ j, DimLE (Z j) (m j)) (hZb : ∀ j, Bornology.IsBounded (Z j))
    (hZk : ∀ j, k + m j + 2 ≤ d) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ C ∩ N' ⊆ X ∧ ∀ j, C ∩ Z j ⊆ X := by
  have hS : Bornology.IsBounded (X ∪ N' ∪ ⋃ j, Z j) :=
    (hXp.isCompact.isBounded.union hNb).union (Bornology.isBounded_iUnion.2 hZb)
  obtain ⟨r₁, hr₁⟩ := hS.subset_closedBall 0
  obtain ⟨C, h1, h2, h3, h4, h5, h6, -⟩ :=
    exists_trace_exterior_bdd hNc hNi hXp hXne hXk hk hXN Z m hZ hZk hr₁
  exact ⟨C, h1, h2, h3, h4, h5, h6⟩

end TopComb.HW
