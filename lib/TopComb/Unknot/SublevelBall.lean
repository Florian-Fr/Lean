module

public import TopComb.Unknot.SublevelStep
public import TopComb.PLMfd.NbhdCompareFix
public import TopComb.PLMfd.CellFrontier
public import TopComb.Unknot.CollapseToPoint
public import TopComb.Unknot.CollapsePoly
public import TopComb.Unknot.SublevelBoundary
public import TopComb.PLTop.PLKit.Polygon

@[expose] public section

/-!
# Collapsible sets have ball sublevel neighbourhoods

`collapsibleSublevelBall`: let `M ⊆ ℝˢ` be a compact PL `m`-manifold, `X ⊆ M` a nonempty
polyhedrally collapsible set of PL interior points, and `ψ ≥ 0` PL on `M` with zero set `X`.
Then for all small `ε > 0`, `{x ∈ M | ψ x ≤ ε}` is a PL `m`-ball through an injective PL chart of
`[-1,1]^m` sending the boundary sphere exactly onto the level set `{ψ = ε}` (`IsSublevelBall`).

Hypotheses: supported codimension-0 expansion invariance (`SupportedC2Stmt`) and the bridge from
`PolyCollapsible` to a polyhedral collapse onto a point (`CollapseToPointStmt`).

Route. Cover `X` by chart pieces (S2) and refine `X ↘ {x₀}` into located prism steps (S3).
Backwards along the chain, each step carries a ball sublevel neighbourhood of the smaller set to
one of the larger set (S4, `IsSublevelBall.of_plEquiv`), starting from a cube around `x₀` in a
chart (`exists_point_sublevelBall`). Finally C1 with level sets (S1) passes to the given `ψ`.
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb

/-- **The bridge**: a polyhedrally collapsible set collapses (by prism collapses) onto one of
its points. -/
def CollapseToPointStmt : Prop :=
  ∀ (s : ℕ) (X : Set (Fin s → ℝ)), PolyCollapsible X → ∃ x₀ ∈ X, Collapses X {x₀}

/-- The bridge holds (`collapses_of_polyCollapsible`). -/
theorem collapseToPointStmt : CollapseToPointStmt := fun _ _ hX => collapses_of_polyCollapsible hX

variable {s m : ℕ}

/-- `{x ∈ M | ψ x ≤ ε}` is a PL `m`-ball, with the level set as boundary sphere. -/
def IsSublevelBall (m : ℕ) (M : Set (Fin s → ℝ)) (ψ : (Fin s → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∃ a : (Fin m → ℝ) → Fin s → ℝ, TauCeti.IsPiecewiseAffineOn a (Cube m) ∧ InjOn a (Cube m) ∧
    a '' Cube m = {x ∈ M | ψ x ≤ ε} ∧ ∀ u ∈ Cube m, (ψ (a u) = ε ↔ u ∈ sphere 0 1)

/-- Ball sublevel sets transfer along PL homeomorphisms matching the open sublevel sets. -/
theorem IsSublevelBall.of_plEquiv {M : Set (Fin s → ℝ)} {ψ ψ' : (Fin s → ℝ) → ℝ} {ε : ℝ}
    (Φ : PLEquiv {x ∈ M | ψ x ≤ ε} {x ∈ M | ψ' x ≤ ε})
    (hlev : ∀ y : {x ∈ M | ψ x ≤ ε}, ψ y < ε ↔ ψ' (Φ.toHomeomorph y) < ε)
    (h : IsSublevelBall m M ψ' ε) : IsSublevelBall m M ψ ε := by
  obtain ⟨a, ha, hinj, him, hlv⟩ := h
  obtain ⟨F, G, hF, hG, hFe, hGe⟩ := Φ.exists_maps
  have haS : ∀ u ∈ Cube m, a u ∈ {x ∈ M | ψ' x ≤ ε} := fun u hu => him ▸ mem_image_of_mem a hu
  have hGa : ∀ u (hu : u ∈ Cube m), G (a u) = (Φ.toHomeomorph.symm ⟨a u, haS u hu⟩ : Fin s → ℝ) :=
    fun u hu => hGe ⟨a u, haS u hu⟩
  refine ⟨G ∘ a, ?_, fun u hu v hv h => hinj hu hv ?_, ?_, fun u hu => ?_⟩
  · exact (hG.comp ha.isPLOn fun u hu => haS u hu).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall _ _)
  · simp only [Function.comp_apply, hGa u hu, hGa v hv] at h
    have := Φ.toHomeomorph.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Function.comp_apply, hGa u hu]
      exact (Φ.toHomeomorph.symm _).2
    · intro hy
      have hFy : F y ∈ {x ∈ M | ψ' x ≤ ε} := by
        rw [hFe ⟨y, hy⟩]; exact (Φ.toHomeomorph ⟨y, hy⟩).2
      rw [← him] at hFy
      obtain ⟨u, hu, hu'⟩ := hFy
      refine ⟨u, hu, ?_⟩
      rw [Function.comp_apply, hGa u hu]
      have : (⟨a u, haS u hu⟩ : {x ∈ M | ψ' x ≤ ε}) = Φ.toHomeomorph ⟨y, hy⟩ :=
        Subtype.ext (hu'.trans (hFe ⟨y, hy⟩))
      rw [this, Homeomorph.symm_apply_apply]
  · rw [← hlv u hu, Function.comp_apply, hGa u hu]
    set w := Φ.toHomeomorph.symm ⟨a u, haS u hu⟩
    have hw := hlev w
    rw [Homeomorph.apply_symm_apply] at hw
    have h1 : ψ w ≤ ε := w.2.2
    have h2 : ψ' (a u) ≤ ε := (haS u hu).2
    constructor
    · intro h
      exact le_antisymm h2 (not_lt.1 fun h' => ne_of_lt (hw.2 h') h)
    · intro h
      exact le_antisymm h1 (not_lt.1 fun h' => ne_of_lt (hw.1 h') h)

/-- `{x ∈ M | ψ x ≤ ε}` is the image of `[-1,1]^m` by an injective PL map. -/
def IsSublevelChart (m : ℕ) (M : Set (Fin s → ℝ)) (ψ : (Fin s → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∃ a : (Fin m → ℝ) → Fin s → ℝ, TauCeti.IsPiecewiseAffineOn a (Cube m) ∧ InjOn a (Cube m) ∧
    a '' Cube m = {x ∈ M | ψ x ≤ ε}

theorem IsSublevelBall.chart {M : Set (Fin s → ℝ)} {ψ : (Fin s → ℝ) → ℝ} {ε : ℝ}
    (h : IsSublevelBall m M ψ ε) : IsSublevelChart m M ψ ε :=
  let ⟨a, ha, hinj, him, _⟩ := h
  ⟨a, ha, hinj, him⟩

/-- Sublevel charts transfer along PL homeomorphisms of sublevel sets. -/
theorem IsSublevelChart.of_plEquiv {M : Set (Fin s → ℝ)} {ψ ψ' : (Fin s → ℝ) → ℝ} {ε : ℝ}
    (Φ : PLEquiv {x ∈ M | ψ x ≤ ε} {x ∈ M | ψ' x ≤ ε}) (h : IsSublevelChart m M ψ' ε) :
    IsSublevelChart m M ψ ε := by
  obtain ⟨a, ha, hinj, him⟩ := h
  obtain ⟨F, G, hF, hG, hFe, hGe⟩ := Φ.exists_maps
  have haS : ∀ u ∈ Cube m, a u ∈ {x ∈ M | ψ' x ≤ ε} := fun u hu => him ▸ mem_image_of_mem a hu
  have hGa : ∀ u (hu : u ∈ Cube m), G (a u) =
      (Φ.toHomeomorph.symm ⟨a u, haS u hu⟩ : Fin s → ℝ) := fun u hu => hGe ⟨a u, haS u hu⟩
  refine ⟨G ∘ a, ?_, fun u hu v hv h => hinj hu hv ?_, ?_⟩
  · exact (hG.comp ha.isPLOn fun u hu => haS u hu).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall _ _)
  · simp only [Function.comp_apply, hGa u hu, hGa v hv] at h
    have := Φ.toHomeomorph.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Function.comp_apply, hGa u hu]
      exact (Φ.toHomeomorph.symm _).2
    · intro hy
      have hFy : F y ∈ {x ∈ M | ψ' x ≤ ε} := by
        rw [hFe ⟨y, hy⟩]; exact (Φ.toHomeomorph ⟨y, hy⟩).2
      rw [← him] at hFy
      obtain ⟨u, hu, hu'⟩ := hFy
      refine ⟨u, hu, ?_⟩
      rw [Function.comp_apply, hGa u hu]
      have : (⟨a u, haS u hu⟩ : {x ∈ M | ψ' x ≤ ε}) = Φ.toHomeomorph ⟨y, hy⟩ :=
        Subtype.ext (hu'.trans (hFe ⟨y, hy⟩))
      rw [this, Homeomorph.symm_apply_apply]

/-- **The boundary sphere is the level set**: a sublevel chart inside the chart balls, at a level
without plateaus, is a sublevel ball. -/
theorem IsSublevelChart.isSublevelBall {M : Set (Fin s → ℝ)} {J : Type*}
    (PP : J → ChartPiece s m M) {ψ : (Fin s → ℝ) → ℝ} {ε : ℝ} (hψc : ContinuousOn ψ M)
    (hsub : {x ∈ M | ψ x ≤ ε} ⊆ ⋃ j, ball (PP j).x (PP j).r)
    (hnp : ∀ x ∈ M, ψ x = ε → ∀ U ∈ 𝓝 x, ∃ y ∈ M ∩ U, ε < ψ y)
    (h : IsSublevelChart m M ψ ε) : IsSublevelBall m M ψ ε := by
  obtain ⟨a, ha, hinj, him⟩ := h
  refine ⟨a, ha, hinj, him, fun u hu => ?_⟩
  have hxN : a u ∈ {x ∈ M | ψ x ≤ ε} := him ▸ mem_image_of_mem a hu
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hxN)
  have haM : a '' Cube m ⊆ M := by rw [him]; exact fun x hx => hx.1
  have hiff := image_mem_nhdsWithin_iff (PP j) ha.isPLOn hinj haM hu hj
  rw [him] at hiff
  rw [mem_sphere_zero_iff_norm]
  have hn : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
  constructor
  · intro hε
    by_contra hne
    obtain ⟨U, hU, hUN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hiff.2 (lt_of_le_of_ne hn hne))
    obtain ⟨y, ⟨hyM, hyU⟩, hy⟩ := hnp _ hxN.1 hε U hU
    exact absurd (hUN ⟨hyU, hyM⟩).2 (not_le.2 hy)
  · intro h1
    by_contra hne
    have hlt : ψ (a u) < ε := lt_of_le_of_ne hxN.2 hne
    have hN : {x ∈ M | ψ x ≤ ε} ∈ 𝓝[M] (a u) := by
      have := (hψc _ hxN.1).preimage_mem_nhdsWithin (Iio_mem_nhds hlt)
      filter_upwards [this, self_mem_nhdsWithin] with y hy hyM
      exact ⟨hyM, le_of_lt hy⟩
    exact (ne_of_lt (hiff.1 hN)) h1

/-- **A point has cube sublevel neighbourhoods**: a PL interior point `x₀` of a compact `M` has a
neighbourhood function (a chart sup-distance, capped) whose small sublevel sets are balls. -/
theorem exists_point_sublevelBall {M : Set (Fin s → ℝ)} (hMc : IsCompact M) {x₀ : Fin s → ℝ}
    (hx₀M : x₀ ∈ M) (hint : IsPLInteriorPoint m M x₀) :
    ∃ ψ₀ : (Fin s → ℝ) → ℝ, IsNbhdFn M {x₀} ψ₀ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSublevelBall m M ψ₀ ε := by
  classical
  obtain ⟨J, _, PP, hcov⟩ := exists_chartPieces (M := M) (X := {x₀}) isCompact_singleton
    (by simpa using hx₀M) (by simpa using hint)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov rfl)
  set P := PP j
  have hr := P.r_pos
  set ρ := P.r / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hball : closedBall x₀ ρ ⊆ closedBall P.x P.r := fun y hy => by
    have h1 := P.Δ_sub hj
    rw [mem_closedBall] at hy h1 ⊢
    linarith [dist_triangle y x₀ P.x]
  have hR : ∀ y ∈ closedBall x₀ ρ ∩ M, y ∈ P.B := fun y hy => P.ball_sub ⟨hball hy.1, hy.2⟩
  have hgh : ∀ y ∈ closedBall x₀ ρ ∩ M, P.g (P.h y) = y := fun y hy => P.gh (hR y hy)
  set Q := unitCube m
  set z₀ := P.h x₀
  have hx₀R : x₀ ∈ closedBall x₀ ρ ∩ M := ⟨mem_closedBall_self hρpos.le, hx₀M⟩
  have hz₀ : z₀ ∈ interior Q := P.h_int ⟨hball hx₀R.1, hx₀M⟩
  have hgz₀ : P.g z₀ = x₀ := hgh x₀ hx₀R
  -- a ball around `z₀` inside the open cube
  obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  -- continuity of `g` at `z₀`
  have hgc : ContinuousWithinAt P.g Q z₀ := P.g_pl.continuousOn z₀ (interior_subset hz₀)
  obtain ⟨δ', hδ', hδ'g⟩ := Metric.continuousWithinAt_iff.1 hgc (ρ / 2) (by positivity)
  -- a lower bound of `‖h y - z₀‖` on the shell
  set K₁ := M ∩ (closedBall x₀ ρ ∩ (ball x₀ (ρ / 2))ᶜ)
  have hK₁c : IsCompact K₁ :=
    hMc.inter_right (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
  obtain ⟨c₁, hc₁, hc₁K⟩ : ∃ c₁ > 0, ∀ y ∈ K₁, c₁ ≤ ‖P.h y - z₀‖ := by
    rcases K₁.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
    have hcont : ContinuousOn (fun y => ‖P.h y - z₀‖) K₁ :=
      ((P.h_pl.continuousOn.mono fun y (hy : y ∈ K₁) => hR y ⟨hy.2.1, hy.1⟩).sub
        continuousOn_const).norm
    obtain ⟨y₁, hy₁, hmin⟩ := hK₁c.exists_isMinOn hne hcont
    refine ⟨‖P.h y₁ - z₀‖, norm_pos_iff.2 fun h0 => ?_, fun y hy => hmin hy⟩
    have hhy : P.h y₁ = z₀ := sub_eq_zero.1 h0
    have := hgh y₁ ⟨hy₁.2.1, hy₁.1⟩
    rw [hhy, hgz₀] at this
    have h2 := hy₁.2.2
    rw [← this] at h2
    exact h2 (mem_ball_self (by positivity))
  set c := min c₁ (min (δ₀ / 2) (δ' / 2))
  have hc : 0 < c := lt_min hc₁ (lt_min (by positivity) (by positivity))
  let ψ₀ : (Fin s → ℝ) → ℝ := fun y =>
    if y ∈ closedBall x₀ ρ then min ‖P.h y - z₀‖ c else c
  have hψin : ∀ y ∈ closedBall x₀ ρ, ψ₀ y = min ‖P.h y - z₀‖ c := fun y hy => by
    simp only [ψ₀, hy, ↓reduceIte]
  have hψout : ∀ y ∉ closedBall x₀ ρ, ψ₀ y = c := fun y hy => by
    simp only [ψ₀, hy, ↓reduceIte]
  -- PL pieces
  have hRc : IsCompact (closedBall x₀ ρ ∩ M) := (isCompact_closedBall _ _).inter_right hMc.isClosed
  have hhPA : TauCeti.IsPiecewiseAffineOn P.h (M ∩ closedBall x₀ ρ) :=
    (P.h_pl.mono fun y (hy : y ∈ M ∩ closedBall x₀ ρ) => hR y ⟨hy.2, hy.1⟩).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (by rw [inter_comm]; exact hRc)
  have htr : TauCeti.IsPiecewiseAffineOn (fun v : Fin m → ℝ => v - z₀) univ :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousAffineMap.id ℝ (Fin m → ℝ)) - ContinuousAffineMap.const ℝ (Fin m → ℝ) z₀)
      univ).congr fun v _ => by simp
  have hf₁ : TauCeti.IsPiecewiseAffineOn (fun y => min ‖P.h y - z₀‖ c) (M ∩ closedBall x₀ ρ) :=
    (((isPL_norm m).comp htr (mapsTo_univ _ _)).comp hhPA (mapsTo_univ _ _)).min
      (TauCeti.isPiecewiseAffineOn_const c _)
  refine ⟨ψ₀, ⟨isPLOn_ite_closedBall (by linarith : ρ / 2 < ρ) hf₁.isPLOn
      (TauCeti.isPiecewiseAffineOn_const c _).isPLOn fun y hyM hy hyb => ?_,
      fun y _ => ?_, fun y hyM => ?_⟩, ?_⟩
  · exact min_eq_right (hc₁K y ⟨hyM, hy, hyb⟩ |>.trans' (min_le_left _ _))
  · by_cases hy : y ∈ closedBall x₀ ρ
    · rw [hψin y hy]; exact le_min (norm_nonneg _) hc.le
    · rw [hψout y hy]; exact hc.le
  · by_cases hy : y ∈ closedBall x₀ ρ
    · rw [hψin y hy, mem_singleton_iff]
      constructor
      · intro h0
        have : ‖P.h y - z₀‖ = 0 := by
          rcases min_eq_iff.1 h0 with ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · exact absurd h hc.ne'
        have hhy : P.h y = z₀ := sub_eq_zero.1 (norm_eq_zero.1 this)
        rw [← hgh y ⟨hy, hyM⟩, hhy, hgz₀]
      · rintro rfl
        simp [z₀, hc.le]
    · rw [hψout y hy, mem_singleton_iff]
      exact ⟨fun h => absurd h hc.ne', fun h => absurd (h ▸ mem_closedBall_self hρpos.le) hy⟩
  -- the cube sublevel sets
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
  have hε0 := hε.1
  have hz : ∀ u ∈ Cube m, z₀ + ε • u ∈ closedBall z₀ ε := fun u hu => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε0]
    exact mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.1 hu)
  have hεδ₀ : ε < δ₀ := by
    have := hε.2; have := min_le_right c₁ (min (δ₀ / 2) (δ' / 2))
    have := min_le_left (δ₀ / 2) (δ' / 2); linarith
  have hεδ' : ε < δ' := by
    have := hε.2; have := min_le_right c₁ (min (δ₀ / 2) (δ' / 2))
    have := min_le_right (δ₀ / 2) (δ' / 2); linarith
  have hzQ : ∀ z ∈ closedBall z₀ ε, z ∈ Q := fun z hz =>
    interior_subset (hδ₀sub (closedBall_subset_ball hεδ₀ hz))
  have hgb : ∀ z ∈ closedBall z₀ ε, P.g z ∈ ball x₀ (ρ / 2) := fun z hz => by
    rw [← hgz₀]
    exact hδ'g (hzQ z hz) (lt_of_le_of_lt (mem_closedBall.1 hz) hεδ')
  have hgR : ∀ z ∈ closedBall z₀ ε, P.g z ∈ closedBall x₀ ρ ∩ M := fun z hz =>
    ⟨ball_subset_closedBall (ball_subset_ball (by linarith) (hgb z hz)),
      P.B_sub (P.g_maps (hzQ z hz))⟩
  have hψg : ∀ z ∈ closedBall z₀ ε, ψ₀ (P.g z) = ‖z - z₀‖ := fun z hz => by
    rw [hψin _ (hgR z hz).1, P.hg (hzQ z hz)]
    exact min_eq_left ((mem_closedBall.1 hz).trans (by linarith [hε.2]))
  have hlin : TauCeti.IsPiecewiseAffineOn (fun u : Fin m → ℝ => z₀ + ε • u) (Cube m) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ (Fin m → ℝ) z₀ +
        (ε • ContinuousLinearMap.id ℝ (Fin m → ℝ)).toContinuousAffineMap) _).congr
      fun u _ => by simp
  refine ⟨fun u => P.g (z₀ + ε • u), ?_, fun u hu v hv h => ?_, ?_, fun u hu => ?_⟩
  · exact (P.g_pl.comp hlin.isPLOn fun u hu => hzQ _ (hz u hu)).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (isCompact_closedBall _ _)
  · have := congrArg P.h h
    simp only at this
    rw [P.hg (hzQ _ (hz u hu)), P.hg (hzQ _ (hz v hv))] at this
    exact smul_right_injective _ hε0.ne' (add_left_cancel this)
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(hgR _ (hz u hu)).2, ?_⟩
      rw [hψg _ (hz u hu)]
      exact mem_closedBall.1 (hz u hu)
    · rintro ⟨hyM, hyε⟩
      have hy : y ∈ closedBall x₀ ρ := by
        by_contra hy
        rw [hψout y hy] at hyε
        linarith [hε.2]
      rw [hψin y hy] at hyε
      have hle : ‖P.h y - z₀‖ ≤ ε := by
        rcases min_le_iff.1 hyε with h | h
        · exact h
        · linarith [hε.2]
      refine ⟨ε⁻¹ • (P.h y - z₀), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
        exact (inv_mul_le_one₀ hε0).2 hle
      · simp only
        rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul, add_sub_cancel, hgh y ⟨hy, hyM⟩]
  · simp only
    rw [hψg _ (hz u hu), add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0,
      mem_sphere_zero_iff_norm]
    constructor
    · intro h; nlinarith
    · intro h; rw [h, mul_one]

/-- **Backwards along a located chain**: every set collapsing onto `{x₀}` by steps along affine
prism cells inside chart pieces has a neighbourhood function with ball sublevel sets. -/
theorem exists_sublevelBall_of_collapsesIn (hS0 : SupportedC2Stmt) {M : Set (Fin s → ℝ)}
    (hMc : IsCompact M) {J : Type*} (PP : J → ChartPiece s m M) {x₀ : Fin s → ℝ}
    (hx₀M : x₀ ∈ M) (hx₀ : IsPLInteriorPoint m M x₀) {Z : Set (Fin s → ℝ)}
    (hZ : CollapsesIn (CornerIn fun j => (PP j).Δ) Z {x₀}) (hZM : Z ⊆ M) :
    ∃ ψ : (Fin s → ℝ) → ℝ, IsNbhdFn M Z ψ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSublevelChart m M ψ ε := by
  induction hZ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨ψ₀, h₀, hev₀⟩ := exists_point_sublevelBall hMc hx₀M hx₀
    exact ⟨ψ₀, h₀, hev₀.mono fun _ h => h.chart⟩
  | head hstep _ ih =>
    obtain ⟨C, K, -, hY, hCY, rfl, ⟨j, hCj⟩, hcell⟩ := hstep
    obtain ⟨ψ₁, hψ₁, hev₁⟩ := ih (subset_union_left.trans hZM)
    obtain ⟨ψ, hψ, hev⟩ := exists_step hS0 (PP j) hcell hCj (subset_union_right.trans hZM) hY
      hCY hψ₁
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hev, hev₁] with ε ⟨Φ⟩ hball
    exact hball.of_plEquiv Φ

/-- **Collapsible sets in the interior of a PL manifold have ball sublevel neighbourhoods**
(relative RS 3.27 for sublevel sets), for a set collapsing onto a point, from `SupportedC2Stmt`. -/
theorem collapsibleSublevelBall (hS0 : SupportedC2Stmt)
    {M X : Set (Fin s → ℝ)} {ψ : (Fin s → ℝ) → ℝ} (hM : IsPLManifold m M)
    (hX : ∃ x₀ ∈ X, Collapses X {x₀}) (hXM : X ⊆ M) (hint : ∀ x ∈ X, IsPLInteriorPoint m M x)
    (hψ : TauCeti.IsPiecewiseAffineOn ψ M) (hψ0 : ∀ x ∈ M, 0 ≤ ψ x)
    (hψX : ∀ x ∈ M, ψ x = 0 ↔ x ∈ X) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSublevelBall m M ψ ε := by
  classical
  obtain ⟨x₀, hx₀X, hcol⟩ := hX
  have hXp : IsCompactPolyhedron X := isCompactPolyhedron_of_collapses_point hcol
  have hMc : IsCompact M := hM.1.isCompact
  obtain ⟨J, _, PP, hcov⟩ := exists_chartPieces hXp.isCompact hXM hint
  have hloc := (hcol.collapsesIn (fun j => (PP j).Δ) (fun j => (PP j).convex) hcov).corner
  obtain ⟨ψX, hψX', hev⟩ := exists_sublevelBall_of_collapsesIn hS0 hMc PP (hXM hx₀X)
    (hint x₀ hx₀X) hloc hXM
  have hC1 := eventually_exists_sublevel_plEquiv_fix hM.1 hψ.isPLOn hψX'.1 hψ0 hψX'.2.1
    (fun x hx => by rw [hψX x hx, hψX'.2.2 x hx]) (V := fun i : Empty => i.elim)
    (fun i => i.elim) (fun i => i.elim) hXp hXM fun x hx => by
      rw [(hψX x (hXM hx)).2 hx, (hψX'.2.2 x (hXM hx)).2 hx]
  have hU : ∀ x ∈ M, ψ x = 0 → x ∈ ⋃ j, ball (PP j).x (PP j).r := fun x hx h0 => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ((hψX x hx).1 h0))
    exact mem_iUnion.2 ⟨j, closedBall_subset_ball (by linarith [(PP j).r_pos])
      ((PP j).Δ_sub hj)⟩
  filter_upwards [hC1, hev, eventually_noPlateau hM.1 hψ.isPLOn hψ0,
    eventually_sublevel_subset hMc hψ.continuousOn hψ0 (isOpen_iUnion fun _ => isOpen_ball) hU]
    with ε hΦ hchart hnp hsub
  obtain ⟨Φ, -, -, -⟩ := hΦ
  exact (hchart.of_plEquiv Φ).isSublevelBall PP hψ.continuousOn hsub hnp

end TopComb
