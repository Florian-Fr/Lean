module

public import TopComb.HW.FKTProduct
public import TopComb.PLTop.RelRegNbhd
public import TopComb.Unknot.ExpansionInv
public import TopComb.Unknot.CubeForms
public import TopComb.PLMfd.Ball

@[expose] public section

/-!
# Step B of Weber's theorem: the neighbourhood function along the collar of `∂N` (W4)

`RelRegNbhd.eventually_relSublevel_ball` (the relative sublevel ball, for Weber's `J`) needs a
neighbourhood function `ψ` of the zero set `C` that is constant along the lines of a two-sided
collar, and a PL manifold `Q` in which the zero points of `ψ` down to the bottom of the collar are
interior points. The derived neighbourhood function
(`exists_isNbhdFn`) is not constant along the lines. Here, for a zero set `C` that is a product
along the collar on `[0,1]` (as the traces of `HW/FKTProduct.lean` are):

* `RelRegNbhd.IsTwoSidedCollar.half`: the half `κ (y, t / 2)` of a two-sided collar is again one.
* `collarFn`: `ψ = ψ₁ (κ ((ρ x).1, 1/2))` on the half collar `{|g| ≤ 1/2}` (pulled back along the
  lines from the level `1/2`), `ψ₁` above it, and a PL ramp up to the constant `M > max ψ₁` below
  it, reaching `M` at the bottom `g = -1` of the full collar, so that `ψ` extends by `M` to all of
  `Q` (no line structure is needed below the collar).
* `isNbhdFn_collarFn`: `ψ` is PL, nonnegative, constant along the lines of the half collar, has
  zero set `C` on the outer side, and its other zero points down to the bottom of the half collar
  lie on the lines over `C ∩ L`.
* `isPLInteriorPoint_of_mem_interior`, `isPLManifold_closedBall`: the region `Q` can be any
  compact PL `m`-manifold in `ℝ^m` whose interior contains the zero points down to the bottom of
  the half collar, for instance a large cube (`closedBall 0 R`, sup norm), which reaches below the
  collar.
* `eventually_relSublevel_ball_of_product`: **the relative sublevel ball for a product zero set**:
  for all small `ε`, `{x ∈ Q | g x ≥ 0, ψ x ≤ ε}` is a PL ball, with boundary the level set
  together with its trace `{y ∈ L | ψ y ≤ ε}` on `L`.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.HW

variable {s : ℕ}

/-! ### Interior points of regions of `ℝ^m` -/

/-- A cube `closedBall c r` (sup norm) is a convex cell. -/
theorem isConvexCell_closedBall (c : Fin s → ℝ) (r : ℝ) : IsConvexCell (closedBall c r) := by
  have h0 := isCell_closedBall_zero (q := s) r
  have heq : closedBall c r = (fun x => x - c) ⁻¹' closedBall (0 : Fin s → ℝ) r := by
    ext x; simp [mem_closedBall, dist_eq_norm]
  rw [heq]
  refine ⟨h0.1.preimage ((ContinuousAffineMap.id ℝ (Fin s → ℝ)) -
    ContinuousAffineMap.const ℝ (Fin s → ℝ) c), ?_⟩
  rw [← heq]; exact isCompact_closedBall c r

/-- A cube `closedBall c r`, `r > 0`, is a PL `m`-ball. -/
theorem isPLBallE_closedBall (c : Fin s → ℝ) {r : ℝ} (hr : 0 < r) :
    IsPLBallE s (closedBall c r) := by
  obtain ⟨φ, hφ, hinj, him, -⟩ := isPLBall_of_mem_interior (isConvexCell_closedBall c r)
    (c := c) (ball_subset_interior_closedBall (mem_ball_self hr))
  exact isPLBall_iff_isPLBallIn.2 ⟨φ, hφ, hinj, him⟩

/-- The cube `closedBall 0 R`, `R > 0`, is a PL `m`-manifold. -/
theorem isPLManifold_closedBall {R : ℝ} (hR : 0 < R) :
    IsPLManifold s (closedBall (0 : Fin s → ℝ) R) :=
  (isPLBallE_closedBall 0 hR).isPLManifold

/-- **Points of the topological interior of a region of `ℝ^m` are PL interior points.** -/
theorem isPLInteriorPoint_of_mem_interior {Q : Set (Fin s → ℝ)} {x : Fin s → ℝ}
    (hx : x ∈ interior Q) : IsPLInteriorPoint s Q x := by
  obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hr2 : 0 < r / 2 := half_pos hr
  have hBQ : closedBall x (r / 2) ⊆ Q :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrQ
  have hB := isPLBallE_closedBall x hr2
  refine ⟨closedBall x (r / 2), hBQ, hB, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr2),
    ?_⟩
  rw [plBoundary_eq_frontier hB isClosed_closedBall, frontier, isClosed_closedBall.closure_eq]
  intro h
  exact h.2 (ball_subset_interior_closedBall (mem_ball_self hr2))

/-! ### The lower half of a two-sided collar -/

section Half

variable {Q L : Set (Fin s → ℝ)} {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ}
  {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ} {g : (Fin s → ℝ) → ℝ}

/-- **The half collar**: `κ (y, t / 2)`, `t ∈ [-1,1]`, with height `2 g` and inverse
`((ρ x).1, 2 (ρ x).2)`, is again a two-sided product collar of `L` in `Q`. -/
theorem _root_.TopComb.RelRegNbhd.IsTwoSidedCollar.half
    (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) :
    RelRegNbhd.IsTwoSidedCollar Q L (fun p => κ (p.1, p.2 / 2))
      (fun x => ((ρ x).1, 2 * (ρ x).2)) (fun x => 2 * g x) := by
  have hmaps : MapsTo (fun p : (Fin s → ℝ) × ℝ => (p.1, p.2 / 2)) (L ×ˢ Icc (-1 : ℝ) 1)
      (L ×ˢ Icc (-1 : ℝ) 1) := fun p hp =>
    ⟨hp.1, by simp only; linarith [hp.2.1], by simp only; linarith [hp.2.2]⟩
  have hlin : TauCeti.IsPiecewiseAffineOn (fun p : (Fin s → ℝ) × ℝ => (p.1, p.2 / 2))
      (L ×ˢ Icc (-1 : ℝ) 1) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (((ContinuousLinearMap.fst ℝ (Fin s → ℝ) ℝ).prod
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin s → ℝ) ℝ)).toContinuousAffineMap) _).congr
      fun p _ => by simp [div_eq_inv_mul]
  have hslab : {x | x ∈ Q ∧ -1 ≤ 2 * g x ∧ 2 * g x ≤ 1} ⊆ {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} :=
    fun x hx => ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hρ2 : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 → (ρ x).2 = g x := fun x hx h1 h2 => by
    obtain ⟨hm, he⟩ := hc.κρ x hx h1 h2
    rw [← hc.gκ _ hm, he]
  refine ⟨hc.polyL, hc.plκ.comp hlin hmaps, fun p hp => hc.mapsTo (hmaps hp), fun y hy => ?_,
    (hc.plg.add hc.plg).congr fun x _ => by simp only; ring, fun p hp => ?_, ?_, fun p hp => ?_,
    fun x hx h1 h2 => ?_⟩
  · show κ (y, 0 / 2) = y
    rw [zero_div]; exact hc.zero y hy
  · show 2 * g (κ (p.1, p.2 / 2)) = p.2
    rw [hc.gκ _ (hmaps hp)]; ring
  · refine ((hc.plρ.mono hslab).clm_comp ((ContinuousLinearMap.fst ℝ (Fin s → ℝ) ℝ).prod
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin s → ℝ) ℝ))).congr fun x _ => ?_
    simp
  · show ((ρ (κ (p.1, p.2 / 2))).1, 2 * (ρ (κ (p.1, p.2 / 2))).2) = p
    rw [hc.ρκ _ (hmaps hp)]
    ext <;> simp only; ring
  · have h1' : -1 ≤ g x := by linarith
    have h2' : g x ≤ 1 := by linarith
    obtain ⟨hm, he⟩ := hc.κρ x hx h1' h2'
    have hρx := hρ2 x hx h1' h2'
    refine ⟨⟨hm.1, by show -1 ≤ 2 * (ρ x).2; rw [hρx]; linarith,
      by show 2 * (ρ x).2 ≤ 1; rw [hρx]; linarith⟩, ?_⟩
    show κ ((ρ x).1, 2 * (ρ x).2 / 2) = x
    rw [show 2 * (ρ x).2 / 2 = (ρ x).2 by ring, Prod.mk.eta, he]

end Half

/-! ### The neighbourhood function along the collar -/

/-- **The neighbourhood function along the collar**: `M` below the collar (`g ≤ -1`), a ramp from
the line value up to `M` on `[-1, -1/2]`, the line value `ψ₁ (κ ((ρ x).1, 1/2))` on the half
collar, and `ψ₁` above `g = 1/2`. -/
def collarFn (κ : (Fin s → ℝ) × ℝ → Fin s → ℝ) (ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ)
    (g ψ₁ : (Fin s → ℝ) → ℝ) (M : ℝ) (x : Fin s → ℝ) : ℝ :=
  if g x + 1 ≤ 0 then M else
    if g x - 1 / 2 ≤ 0 then
      min M (ψ₁ (κ ((ρ x).1, 1 / 2)) + 2 * M * max 0 (-1 / 2 - g x))
    else ψ₁ x

variable {Q L C : Set (Fin s → ℝ)} {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ}
  {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ} {g ψ₁ : (Fin s → ℝ) → ℝ} {M : ℝ}

theorem collarFn_of_slab (hψ₁ : ∀ x ∈ Q, ψ₁ x < M) (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    {x : Fin s → ℝ} (hx : x ∈ Q) (h1 : -1 / 2 ≤ g x) (h2 : g x ≤ 1 / 2) :
    collarFn κ ρ g ψ₁ M x = ψ₁ (κ ((ρ x).1, 1 / 2)) := by
  obtain ⟨hm, -⟩ := hc.κρ x hx (by linarith) (by linarith)
  have hQ' : κ ((ρ x).1, 1 / 2) ∈ Q := hc.mapsTo ⟨hm.1, by norm_num, by norm_num⟩
  unfold collarFn
  split_ifs with h₁ h₂
  · exact absurd h₁ (by linarith)
  · rw [max_eq_left (by linarith), mul_zero, add_zero, min_eq_right (hψ₁ _ hQ').le]
  · exact absurd (by linarith : g x - 1 / 2 ≤ 0) h₂

theorem collarFn_of_top {x : Fin s → ℝ} (h : 1 / 2 < g x) : collarFn κ ρ g ψ₁ M x = ψ₁ x := by
  unfold collarFn
  split_ifs with h₁ h₂
  · exact absurd h₁ (by linarith)
  · exact absurd h₂ (by linarith)
  · rfl

/-- **The neighbourhood function along the collar.** Let `(κ, ρ, g)` be a two-sided collar of `L`
in a compact polyhedron `Q`, `C ⊆ Q` a set that is a product along the collar lines on `[0,1]`
(`κ (y, t) ∈ C ↔ y ∈ C` for `y ∈ L`, `0 ≤ t ≤ 1`), and `ψ₁` a neighbourhood function of `C` in
`Q`, with `ψ₁ < M` on `Q`, `M ≥ 0`. Then `collarFn` is PL and nonnegative on `Q`, constant along
the lines of the half collar `κ (y, t / 2)`, has zero set `C` on `{g ≥ 0}`, and its zero points
with `g ≥ -1/2` lie in `C ∪ κ ((C ∩ L) × [-1/2, 0])`. -/
theorem isNbhdFn_collarFn (hQ : IsCompactPolyhedron Q) (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    (hψ₁ : IsNbhdFn Q C ψ₁) (hM : ∀ x ∈ Q, ψ₁ x < M) (hM0 : 0 ≤ M)
    (hprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ C)) :
    TauCeti.IsPiecewiseAffineOn (collarFn κ ρ g ψ₁ M) Q ∧
      (∀ x ∈ Q, 0 ≤ collarFn κ ρ g ψ₁ M x) ∧
      (∀ p ∈ L ×ˢ Icc (-1 : ℝ) 1,
        collarFn κ ρ g ψ₁ M (κ (p.1, p.2 / 2)) = collarFn κ ρ g ψ₁ M p.1) ∧
      (∀ x ∈ Q, 0 ≤ g x → (collarFn κ ρ g ψ₁ M x = 0 ↔ x ∈ C)) ∧
      ∀ x ∈ Q, collarFn κ ρ g ψ₁ M x = 0 → -1 / 2 ≤ g x →
        x ∈ C ∪ κ '' ((C ∩ L) ×ˢ Icc (-1 / 2 : ℝ) 0) := by
  obtain ⟨hψpl, hψ0, hψZ⟩ := hψ₁
  have hψpa : TauCeti.IsPiecewiseAffineOn ψ₁ Q :=
    hψpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hQ.isCompact
  have hQpoly := hQ.isPolyhedron
  have hdec : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 → (ρ x).1 ∈ L ∧ κ ((ρ x).1, g x) = x :=
    fun x hx h1 h2 => hc.decomp hx h1 h2
  have hline : ∀ x ∈ Q, -1 ≤ g x → g x ≤ 1 → κ ((ρ x).1, 1 / 2) ∈ Q := fun x hx h1 h2 =>
    hc.mapsTo ⟨(hdec x hx h1 h2).1, by norm_num, by norm_num⟩
  -- zero points in the slab
  have hzero_slab : ∀ x ∈ Q, -1 / 2 ≤ g x → g x ≤ 1 / 2 →
      (collarFn κ ρ g ψ₁ M x = 0 ↔ (ρ x).1 ∈ C) := by
    intro x hx h1 h2
    obtain ⟨hyL, -⟩ := hdec x hx (by linarith) (by linarith)
    rw [collarFn_of_slab hM hc hx h1 h2, hψZ _ (hline x hx (by linarith) (by linarith)),
      hprod _ hyL _ ⟨by norm_num, by norm_num⟩]
  refine ⟨?_, fun x hx => ?_, fun p hp => ?_, fun x hx h0 => ?_, fun x hx hz h1 => ?_⟩
  · -- PL: glue the three regions
    have hg1pl : TauCeti.IsPiecewiseAffineOn (fun x => g x + 1) Q :=
      hc.plg.add (TauCeti.isPiecewiseAffineOn_const 1 Q)
    have hS₁ := hQpoly.inter_superlevel hg1pl 0
    have hg2pl : TauCeti.IsPiecewiseAffineOn (fun x => g x - 1 / 2) (Q ∩ {x | 0 ≤ g x + 1}) :=
      (hc.plg.sub (TauCeti.isPiecewiseAffineOn_const (1 / 2) Q)).mono inter_subset_left
    have hMid : Q ∩ {x | 0 ≤ g x + 1} ∩ {x | g x - 1 / 2 ≤ 0} ⊆
        {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} := fun x hx =>
      ⟨hx.1.1, by linarith [show 0 ≤ g x + 1 from hx.1.2],
        by linarith [show g x - 1 / 2 ≤ 0 from hx.2]⟩
    have hφA : TauCeti.IsPiecewiseAffineOn (fun x => ((ρ x).1, (1 / 2 : ℝ)))
        {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} := by
      have := (TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (((ContinuousLinearMap.fst ℝ (Fin s → ℝ) ℝ).prod
          (0 : (Fin s → ℝ) × ℝ →L[ℝ] ℝ)).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ ((Fin s → ℝ) × ℝ) ((0 : Fin s → ℝ), (1 / 2 : ℝ))) univ).comp
        hc.plρ (mapsTo_univ _ _)
      exact this.congr fun x _ => by simp
    have hκl : TauCeti.IsPiecewiseAffineOn (fun x => κ ((ρ x).1, 1 / 2))
        {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} :=
      hc.plκ.comp hφA fun x hx => ⟨(hdec x hx.1 hx.2.1 hx.2.2).1, by norm_num, by norm_num⟩
    have hlv : TauCeti.IsPiecewiseAffineOn (fun x => ψ₁ (κ ((ρ x).1, 1 / 2)))
        {x | x ∈ Q ∧ -1 ≤ g x ∧ g x ≤ 1} :=
      hψpa.comp hκl fun x hx => hline x hx.1 hx.2.1 hx.2.2
    have hramp : TauCeti.IsPiecewiseAffineOn (fun x => 2 * M * max 0 (-1 / 2 - g x)) Q :=
      (((TauCeti.isPiecewiseAffineOn_const 0 Q).max
        ((TauCeti.isPiecewiseAffineOn_const (-1 / 2) Q).sub hc.plg)).clm_comp
          ((2 * M) • ContinuousLinearMap.id ℝ ℝ)).congr fun x _ => by simp
    have hmid : TauCeti.IsPiecewiseAffineOn
        (fun x => min M (ψ₁ (κ ((ρ x).1, 1 / 2)) + 2 * M * max 0 (-1 / 2 - g x)))
        (Q ∩ {x | 0 ≤ g x + 1} ∩ {x | g x - 1 / 2 ≤ 0}) :=
      (TauCeti.isPiecewiseAffineOn_const M _).min
        ((hlv.mono hMid).add (hramp.mono fun x hx => hx.1.1))
    have hin := TauCeti.IsPiecewiseAffineOn.glue_le hS₁ hg2pl hmid
      (hψpa.mono fun x hx => hx.1.1) (fun x hx h0 => by
        have hgx : g x = 1 / 2 := by linarith
        obtain ⟨-, he⟩ := hdec x hx.1 (by linarith) (by linarith)
        rw [hgx] at he
        rw [he, hgx, max_eq_left (by norm_num), mul_zero, add_zero,
          min_eq_right (hM x hx.1).le])
    refine (TauCeti.IsPiecewiseAffineOn.glue_le hQpoly hg1pl
      (TauCeti.isPiecewiseAffineOn_const M _) hin (fun x hx h0 => ?_)).congr fun x _ => rfl
    beta_reduce at h0 ⊢
    have hgx : g x = -1 := by linarith
    have hl0 := hψ0 _ (hline x hx (by linarith) (by linarith))
    have hle : g x - 1 / 2 ≤ 0 := by rw [hgx]; norm_num
    simp only [hle, ite_true]
    rw [hgx, max_eq_right (by norm_num)]
    exact (min_eq_left (by linarith)).symm
  · -- nonnegative
    unfold collarFn
    split_ifs with h1 h2
    · exact hM0
    · exact le_min hM0 (add_nonneg (hψ0 _ (hline x hx (by linarith) (by linarith)))
        (mul_nonneg (by linarith) (le_max_left _ _)))
    · exact hψ0 x hx
  · -- constant along the half lines
    obtain ⟨y, t⟩ := p
    obtain ⟨hy, ht1, ht2⟩ := hp
    have hyt : (y, t / 2) ∈ L ×ˢ Icc (-1 : ℝ) 1 := ⟨hy, by linarith, by linarith⟩
    have hQ1 := hc.mapsTo hyt
    have hg1 := hc.gκ _ hyt
    simp only at hg1 ⊢
    rw [collarFn_of_slab hM hc hQ1 (by rw [hg1]; linarith) (by rw [hg1]; linarith),
      collarFn_of_slab hM hc (hc.subset hy) (by rw [hc.g_eq_zero hy]; norm_num)
        (by rw [hc.g_eq_zero hy]; norm_num), hc.ρκ _ hyt, hc.ρ_eq hy]
  · -- zero set on the outer side
    by_cases h2 : g x ≤ 1 / 2
    · obtain ⟨hyL, he⟩ := hdec x hx (by linarith) (by linarith)
      rw [hzero_slab x hx (by linarith) h2, ← hprod _ hyL (g x) ⟨h0, by linarith⟩, he]
    · rw [collarFn_of_top (not_le.1 h2)]
      exact hψZ x hx
  · -- zero points down to the bottom of the half collar
    by_cases h0 : 0 ≤ g x
    · by_cases h2 : g x ≤ 1 / 2
      · obtain ⟨hyL, he⟩ := hdec x hx (by linarith) (by linarith)
        have hyC := (hzero_slab x hx h1 h2).1 hz
        refine Or.inl ?_
        rw [← he]
        exact (hprod _ hyL (g x) ⟨h0, by linarith⟩).2 hyC
      · rw [collarFn_of_top (not_le.1 h2)] at hz
        exact Or.inl ((hψZ x hx).1 hz)
    · push Not at h0
      obtain ⟨hyL, he⟩ := hdec x hx (by linarith) (by linarith)
      have hyC := (hzero_slab x hx h1 (by linarith)).1 hz
      exact Or.inr ⟨((ρ x).1, g x), ⟨⟨hyC, hyL⟩, h1, h0.le⟩, he⟩

/-! ### The relative sublevel ball for a product zero set -/

/-- **The relative sublevel ball for a zero set that is a product along the collar.** Let `Q` be a
compact PL `m`-manifold in `ℝ^m` (for instance a large cube, `isPLManifold_closedBall`), `(κ, ρ, g)`
a two-sided collar of `L` in `Q`, and `C ⊆ Q ∩ {g ≥ 0}` a collapsible compact polyhedron that is
a product along the collar lines on `[0,1]`, such that `C` and the lines `κ ((C ∩ L) × [-1/2, 0])`
below it lie in the interior of `Q`. Then some PL function `ψ ≥ 0` on `Q` with zero set `C` on
`{g ≥ 0}`, constant along the lines of the half collar, has, for all small `ε > 0`, the outer
sublevel set `J = {x ∈ Q | g x ≥ 0, ψ x ≤ ε}` a PL `m`-ball, whose boundary is the level set
`{x ∈ Q | g x ≥ 0, ψ x = ε}` together with `J ∩ L = {y ∈ L | ψ y ≤ ε}`; the other zero points of
`ψ` down to the bottom of the half collar lie on the lines over `C ∩ L`. -/
theorem eventually_relSublevel_ball_of_product {Q L C : Set (Fin s → ℝ)}
    {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ} {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ}
    {g : (Fin s → ℝ) → ℝ} (hQm : IsPLManifold s Q)
    (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) (hCp : IsCompactPolyhedron C) (hCQ : C ⊆ Q)
    (hCg : ∀ x ∈ C, 0 ≤ g x) (hprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ C))
    (hcol : ∃ x₀ ∈ C, Collapses C {x₀})
    (hint : C ∪ κ '' ((C ∩ L) ×ˢ Icc (-1 / 2 : ℝ) 0) ⊆ interior Q) :
    ∃ ψ : (Fin s → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ψ Q ∧ (∀ x ∈ Q, 0 ≤ ψ x) ∧
      (∀ x ∈ Q, 0 ≤ g x → (ψ x = 0 ↔ x ∈ C)) ∧
      (∀ y ∈ L, ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ψ (κ (y, t)) = ψ y) ∧
      (∀ x ∈ Q, ψ x = 0 → -1 / 2 ≤ g x → x ∈ C ∪ κ '' ((C ∩ L) ×ˢ Icc (-1 / 2 : ℝ) 0)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE s {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x ≤ ε} ∧
        plBoundary s {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x ≤ ε} =
          {x | x ∈ Q ∧ 0 ≤ g x ∧ ψ x = ε} ∪ {x | x ∈ L ∧ ψ x ≤ ε} := by
  have hQ := hQm.1
  obtain ⟨ψ₁, hψ₁⟩ := exists_isNbhdFn hQ hCp hCQ
  have hψpa : TauCeti.IsPiecewiseAffineOn ψ₁ Q :=
    hψ₁.1.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hQ.isCompact
  obtain ⟨M₀, hM₀⟩ := (hQ.isCompact.image_of_continuousOn hψpa.continuousOn).isBounded.bddAbove
  set M := max M₀ 0 + 1 with hM_def
  have hM : ∀ x ∈ Q, ψ₁ x < M := fun x hx => by
    have := hM₀ ⟨x, hx, rfl⟩
    have := le_max_left M₀ 0
    linarith
  have hM0 : 0 ≤ M := by have := le_max_right M₀ 0; linarith
  obtain ⟨hpl, hnn, hconst, hzero, hlow⟩ := isNbhdFn_collarFn hQ hc hψ₁ hM hM0 hprod
  refine ⟨collarFn κ ρ g ψ₁ M, hpl, hnn, hzero, fun y hy t ht => ?_, hlow, ?_⟩
  · have h := hconst (y, 2 * t) ⟨hy, by linarith [ht.1], by linarith [ht.2]⟩
    simp only at h
    rwa [show 2 * t / 2 = t by ring] at h
  have h := RelRegNbhd.eventually_relSublevel_ball hQm hc.half hpl hnn hconst hCQ
    (fun x hx => by show 0 ≤ 2 * g x; linarith [hCg x hx])
    (fun x hx h0 => hzero x hx (by linarith)) hcol
    (fun x hx hz h1 => isPLInteriorPoint_of_mem_interior
      (hint (hlow x hx hz (by linarith))))
  have e : ∀ x, (0 ≤ 2 * g x ↔ 0 ≤ g x) := fun x => by
    constructor <;> intro h <;> linarith
  filter_upwards [h] with ε hε
  simpa only [e] using hε

end TopComb.HW
