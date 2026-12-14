module

public import TopComb.PLMfd.SphereNotBall
public import TopComb.PLMfd.BallBoundary
public import TopComb.Unknot.AmbientStar
public import TopComb.Unknot.LinkPair
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

/-!
# Links at boundary and interior points of a codimension-0 ball (pair form)

For a PL `(n+1)`-ball `B` in a PL `(n+1)`-manifold `M`, a point `x ∈ ∂B` that is interior to `M`
has arbitrarily small cone neighbourhoods `x * L` in `M` with `L` a PL `n`-sphere, `x * L` meeting
`B` in the subcone `x * (L ∩ B)`, and `L ∩ B` a PL `n`-ball.

## Main results

* `TopComb.IsPLManifold.exists_isConeNbhd_of_mem_plBoundary`: the pair statement at `x ∈ ∂B`.
* `TopComb.IsPLManifold.exists_isConeNbhd_of_notMem_plBoundary`: at points interior to `B`.
* `TopComb.IsPLBallE.isPLSphere_iff_isPLBall_of_isConeNbhd`: in a PL ball, cone neighbourhood bases
  are spheres off `plBoundary` and balls on it.
* `TopComb.mem_interior_of_isConeNbhd_of_isPLSphere`,
  `TopComb.isPLSphere_of_isConeNbhd_of_mem_interior`: in `ℝ^(n+1)`, a cone neighbourhood has a
  spherical base exactly at interior points.
* `TopComb.IsConeNbhd.shrink`, `TopComb.IsConeNbhd.map`: shrinking and transporting cone
  neighbourhoods.
-/

noncomputable section

open Set Topology Geometry TauCeti TopComb

namespace TopComb

/-! ### The cube as a cone on its frontier -/

theorem norm_sub_cubeCentre_of_mem_frontier {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ frontier (unitCube m)) : ‖x - cubeCentre m‖ = 1 / 2 := by
  rw [frontier_unitCube] at hx
  obtain ⟨⟨h0, h1⟩, i, hi⟩ := hx
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) ?_
  · simp only [Pi.sub_apply, Real.norm_eq_abs, cubeCentre]
    have := h0 j
    have := h1 j
    simp only [Pi.zero_apply, Pi.one_apply] at *
    rw [abs_le]
    constructor <;> linarith
  · have := norm_le_pi_norm (x - cubeCentre m) i
    simp only [Pi.sub_apply, Real.norm_eq_abs, cubeCentre] at this
    rcases hi with hi | hi <;> rw [hi] at this <;> norm_num at this <;> linarith

theorem norm_sub_cubeCentre_le {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ unitCube m) :
    ‖x - cubeCentre m‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, cubeCentre]
  have h0 := hx.1 j
  have h1 := hx.2 j
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rw [abs_le]
  constructor <;> linarith

theorem mem_unitCube_of_norm_sub_cubeCentre_le {m : ℕ} {x : Fin m → ℝ}
    (hx : ‖x - cubeCentre m‖ ≤ 1 / 2) : x ∈ unitCube m := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have := (abs_le.1 (by simpa [cubeCentre] using
      (norm_le_pi_norm (x - cubeCentre m) j).trans hx))
    simp only [Pi.zero_apply, Pi.one_apply]
    linarith [this.1, this.2]

theorem cubeCentre_mem_interior (m : ℕ) : cubeCentre m ∈ interior (unitCube m) :=
  interior_maximal (fun x hx => mem_unitCube_of_norm_sub_cubeCentre_le
    (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).le)) Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num))

theorem isConeInjective_cubeCentre_frontier (m : ℕ) :
    IsConeInjective (cubeCentre m) (frontier (unitCube m)) := by
  intro y hy y' hy' t ht t' ht' heq
  have hn : ∀ s : ℝ, ∀ z ∈ frontier (unitCube m), 0 ≤ s →
      ‖s • z + (1 - s) • cubeCentre m - cubeCentre m‖ = s / 2 := fun s z hz hs => by
    rw [show s • z + (1 - s) • cubeCentre m - cubeCentre m = s • (z - cubeCentre m) by module,
      norm_smul, norm_sub_cubeCentre_of_mem_frontier hz, Real.norm_of_nonneg hs]
    ring
  have htt : t = t' := by
    have := congrArg (fun p => ‖p - cubeCentre m‖) heq
    rw [hn t y hy ht.1, hn t' y' hy' ht'.1] at this
    linarith
  subst htt
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨rfl, ?_⟩
    have : t • y = t • y' := by linear_combination (norm := module) heq
    exact smul_right_injective _ ht0.ne' this

theorem coneSet_cubeCentre_frontier (n : ℕ) :
    coneSet (cubeCentre (n + 1)) (frontier (unitCube (n + 1))) = unitCube (n + 1) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    exact (convex_Icc (0 : Fin (n + 1) → ℝ) 1)
      ((isCompact_unitCube (n + 1)).isClosed.frontier_subset hy)
      (interior_subset (cubeCentre_mem_interior _)) ht0 (sub_nonneg.2 ht1) (by ring)
  · intro x hx
    by_cases hxc : x = cubeCentre (n + 1)
    · obtain ⟨y, hy⟩ : (frontier (unitCube (n + 1))).Nonempty :=
        ⟨0, by rw [frontier_unitCube]; exact ⟨⟨le_rfl, fun _ => zero_le_one⟩, 0, .inl rfl⟩⟩
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hxc]⟩
    · have hN : 0 < ‖x - cubeCentre (n + 1)‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      refine ⟨cubeRadial x, cubeRadial_mem_frontier hxc, 2 * ‖x - cubeCentre (n + 1)‖,
        ⟨by positivity, by linarith [norm_sub_cubeCentre_le hx]⟩, ?_⟩
      simp only [cubeRadial]
      rw [smul_add, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      module

/-! ### Spherical bases and interior points in `ℝ^(n+1)` -/

/-- **A cone neighbourhood on a PL sphere sits at an interior point** (invariance of domain). -/
theorem mem_interior_of_isConeNbhd_of_isPLSphere {n : ℕ} {X L : Set (Fin (n + 1) → ℝ)}
    {z : Fin (n + 1) → ℝ} (h : IsConeNbhd X z L) (hS : IsPLSphere n L) : z ∈ interior X := by
  obtain ⟨-, -, hi, hX, -⟩ := h
  obtain ⟨φ⟩ := hS
  obtain ⟨Φ, hΦ⟩ := φ.exists_coneExtension ⟨PLEquiv.refl _⟩
    (isConeInjective_cubeCentre_frontier (n + 1)) hi
  have hc : cubeCentre (n + 1) ∈ coneSet (cubeCentre (n + 1)) (frontier (unitCube (n + 1))) := by
    rw [coneSet_cubeCentre_frontier]; exact interior_subset (cubeCentre_mem_interior _)
  have hcI : cubeCentre (n + 1) ∈
      interior (coneSet (cubeCentre (n + 1)) (frontier (unitCube (n + 1)))) := by
    rw [coneSet_cubeCentre_frontier]; exact cubeCentre_mem_interior _
  have h1 := mem_interior_of_homeomorph Φ.toHomeomorph (x := ⟨_, hc⟩) hcI
  obtain ⟨y, hy⟩ : (frontier (unitCube (n + 1))).Nonempty :=
    ⟨0, by rw [frontier_unitCube]; exact ⟨⟨le_rfl, fun _ => zero_le_one⟩, 0, .inl rfl⟩⟩
  have hc' : (0 : ℝ) • y + ((1 : ℝ) - 0) • cubeCentre (n + 1) ∈
      coneSet (cubeCentre (n + 1)) (frontier (unitCube (n + 1))) := by simpa using hc
  have h2 := hΦ y hy 0 ⟨le_rfl, zero_le_one⟩ hc'
  have hsub : (⟨cubeCentre (n + 1), hc⟩ : coneSet (cubeCentre (n + 1))
      (frontier (unitCube (n + 1)))) = ⟨_, hc'⟩ := Subtype.ext (by simp)
  have h3 : (Φ.toHomeomorph ⟨_, hc⟩ : Fin (n + 1) → ℝ) = z := by
    rw [hsub, h2]
    simp
  rw [h3] at h1
  exact interior_mono hX h1

/-- **At an interior point of `X ⊆ ℝ^(n+1)`, every cone neighbourhood has a PL sphere as base.** -/
theorem isPLSphere_of_isConeNbhd_of_mem_interior {n : ℕ} {X L : Set (Fin (n + 1) → ℝ)}
    {z : Fin (n + 1) → ℝ} (h : IsConeNbhd X z L) (hz : z ∈ interior X) : IsPLSphere n L := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  set r := r₀ / 2 with hr_def
  have hr : 0 < r := by positivity
  set c := cubeCentre (n + 1)
  let A : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
    (2 * r) • (ContinuousLinearMap.id ℝ _).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ (z - (2 * r) • c)
  have hA : ∀ y, A y = z + (2 * r) • (y - c) := fun y => by
    change (2 * r) • y + (z - (2 * r) • c) = _
    module
  have hAc : A c = z := by rw [hA]; simp
  have hAinj : Function.Injective A := fun y y' hyy => by
    rw [hA, hA] at hyy
    have : (2 * r) • (y - c) = (2 * r) • (y' - c) := add_left_cancel hyy
    have := smul_right_injective _ (by positivity : (2 * r) ≠ 0) this
    simpa using this
  have hcomb : ∀ (s : ℝ) (y : Fin (n + 1) → ℝ), A (s • y + (1 - s) • c) = s • A y + (1 - s) • z :=
    fun s y => by rw [hA, hA]; module
  set S' := A '' frontier (unitCube (n + 1))
  have hcone : coneSet z S' = A '' unitCube (n + 1) := by
    rw [← coneSet_cubeCentre_frontier]
    ext p
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
      exact ⟨_, ⟨y, hy, t, ht, rfl⟩, hcomb t y⟩
    · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      exact ⟨A y, ⟨y, hy, rfl⟩, t, ht, hcomb t y⟩
  have hN : IsConeNbhd X z S' := by
    refine ⟨(isCompactPolyhedron_frontier_unitCube _).image (isPLOn_continuousAffineMap A _),
      ?_, ?_, ?_, ?_⟩
    · rintro ⟨y, hy, hyz⟩
      rw [← hAc] at hyz
      have := norm_sub_cubeCentre_of_mem_frontier (hAinj hyz ▸ hy)
      simp only [c, sub_self, norm_zero] at this
      norm_num at this
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' heq
      rw [← hcomb, ← hcomb] at heq
      rcases isConeInjective_cubeCentre_frontier (n + 1) y hy y' hy' t ht t' ht' (hAinj heq)
        with h0 | ⟨htt, hyy⟩
      · exact .inl h0
      · exact .inr ⟨htt, by rw [hyy]⟩
    · rw [hcone]
      rintro _ ⟨y, hy, rfl⟩
      refine hball (Metric.mem_ball.2 ?_)
      rw [dist_eq_norm, hA, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have := norm_sub_cubeCentre_le hy
      nlinarith
    · rw [hcone]
      refine mem_nhdsWithin_of_mem_nhds (Metric.mem_nhds_iff.2 ⟨r, hr, fun p hp => ?_⟩)
      refine ⟨c + (2 * r)⁻¹ • (p - z), mem_unitCube_of_norm_sub_cubeCentre_le ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith [(Metric.mem_ball.1 hp).le]
      · rw [hA, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        abel
  obtain ⟨e⟩ := hN.nonempty_plEquiv h
  exact ⟨(PLEquiv.ofInjOn' (isCompactPolyhedron_frontier_unitCube _)
    (isPLOn_continuousAffineMap A _) hAinj.injOn rfl).trans e.symm⟩

/-! ### Shrinking and transporting cone neighbourhoods -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Transport of cone neighbourhoods** along a PL homeomorphism radially affine on the cone. -/
theorem IsConeNbhd.map {X L : Set E} {X' : Set F} {x : E} (h : IsConeNbhd X x L) (hxX : x ∈ X)
    (e : PLEquiv X X') {g : E → F} (hge : ∀ p : X, g p = e.toHomeomorph p)
    (hlin : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, g (t • y + (1 - t) • x) = t • g y + (1 - t) • g x) :
    IsConeNbhd X' (g x) (g '' L) ∧ Nonempty (PLEquiv L (g '' L)) := by
  obtain ⟨hL, hxL, hi, hX, hN⟩ := h
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  have hgPL : TauCeti.IsPLOn g X := hf.congr fun p hp => by rw [hfe ⟨p, hp⟩, hge ⟨p, hp⟩]
  have hginj : InjOn g X := fun p hp q hq hpq => by
    rw [hge ⟨p, hp⟩, hge ⟨q, hq⟩] at hpq
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext hpq))
  have hLX : L ⊆ X := fun y hy => hX ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have himg : g '' coneSet x L = coneSet (g x) (g '' L) := by
    ext p
    constructor
    · rintro ⟨_, ⟨y, hy, t, ht, rfl⟩, rfl⟩
      exact ⟨g y, ⟨y, hy, rfl⟩, t, ht, hlin y hy t ht⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
      exact ⟨_, ⟨y, hy, t, ht, rfl⟩, hlin y hy t ht⟩
  refine ⟨⟨hL.image (hgPL.mono hLX), fun ⟨y, hy, hyx⟩ => hxL (hginj (hLX hy) hxX hyx ▸ hy),
    ?_, ?_, ?_⟩, ⟨PLEquiv.ofInjOn' hL (hgPL.mono hLX) (hginj.mono hLX) rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' heq
    rw [← hlin y hy t ht, ← hlin y' hy' t' ht'] at heq
    rcases hi y hy y' hy' t ht t' ht' (hginj (hX ⟨y, hy, t, ht, rfl⟩)
      (hX ⟨y', hy', t', ht', rfl⟩) heq) with h0 | ⟨htt, hyy⟩
    · exact .inl h0
    · exact .inr ⟨htt, by rw [hyy]⟩
  · rw [← himg]
    rintro _ ⟨p, hp, rfl⟩
    rw [hge ⟨p, hX hp⟩]
    exact Subtype.coe_prop _
  · rw [← himg]
    exact e.image_mem_nhdsWithin hge hX hxX hN

end General

section General2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial shrinking of cone neighbourhoods.** -/
theorem IsConeNbhd.shrink {X L : Set E} {x : E} (h : IsConeNbhd X x L) {lam : ℝ}
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    IsConeNbhd X x ((fun y => lam • y + (1 - lam) • x) '' L) := by
  obtain ⟨hL, hxL, hi, hX, hN⟩ := h
  let H : E →ᴬ[ℝ] E := lam • (ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E ((1 - lam) • x)
  have hH : ∀ y, H y = lam • y + (1 - lam) • x := fun y => rfl
  have hHinj : Function.Injective H := fun y y' h => by
    rw [hH, hH] at h
    exact smul_right_injective E hl0.ne' (add_right_cancel h)
  have himg : (fun y => lam • y + (1 - lam) • x) '' L = H '' L := rfl
  rw [himg]
  have hcomb : ∀ y t, t • H y + (1 - t) • x = (t * lam) • y + (1 - t * lam) • x := fun y t => by
    rw [hH]; module
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t * lam ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨mul_nonneg ht.1 hl0.le, by nlinarith [ht.1, ht.2]⟩
  refine ⟨hL.image (isPLOn_continuousAffineMap H _), fun ⟨y, hy, hyx⟩ => hxL ?_, ?_, ?_, ?_⟩
  · have : lam • (y - x) = 0 := by rw [hH] at hyx; rw [← sub_eq_zero] at hyx; rw [← hyx]; module
    rw [← sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hl0.ne')]
    exact hy
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht t' ht' heq
    rw [hcomb, hcomb] at heq
    rcases hi y hy y' hy' _ (hI ht) _ (hI ht') heq with ⟨h0, h0'⟩ | ⟨htt, rfl⟩
    · exact .inl ⟨(mul_eq_zero.1 h0).resolve_right hl0.ne',
        (mul_eq_zero.1 h0').resolve_right hl0.ne'⟩
    · exact .inr ⟨mul_right_cancel₀ hl0.ne' htt, rfl⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    rw [hcomb]
    exact hX ⟨y, hy, _, hI ht, rfl⟩
  · obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 hL.isClosed.isOpen_compl x hxL
    have hd : ∀ y ∈ L, ε ≤ dist y x := fun y hy => by
      by_contra hlt
      exact hεL (Metric.mem_ball.2 (not_le.1 hlt)) hy
    refine Filter.mem_of_superset (Filter.inter_mem hN (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x (mul_pos hl0 hε)))) ?_
    rintro _ ⟨⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩, hball⟩
    have hdist : dist (t • y + (1 - t) • x) x = t * dist y x := by
      rw [dist_eq_norm, dist_eq_norm, show t • y + (1 - t) • x - x = t • (y - x) by module,
        norm_smul, Real.norm_of_nonneg ht0]
    rw [Metric.mem_ball, hdist] at hball
    have hyx := hd y hy
    have htl : t < lam := by nlinarith
    refine ⟨H y, ⟨y, hy, rfl⟩, t / lam, ⟨div_nonneg ht0 hl0.le, (div_le_one hl0).2 htl.le⟩, ?_⟩
    rw [hcomb, div_mul_cancel₀ _ hl0.ne']

omit [FiniteDimensional ℝ E] in
theorem coneSet_shrink_subset_closedBall {L : Set E} {x : E} {R lam : ℝ}
    (hl0 : 0 ≤ lam) (hLR : ∀ y ∈ L, dist y x ≤ R) :
    coneSet x ((fun y => lam • y + (1 - lam) • x) '' L) ⊆ Metric.closedBall x (lam * R) := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, t, ⟨ht0, ht1⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm,
    show t • (lam • y + (1 - lam) • x) + (1 - t) • x - x = (t * lam) • (y - x) by module,
    norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 hl0), ← dist_eq_norm]
  have := hLR y hy
  have h2 : t * lam * dist y x ≤ lam * dist y x :=
    mul_le_mul_of_nonneg_right (by nlinarith) dist_nonneg
  have h3 : lam * dist y x ≤ lam * R := mul_le_mul_of_nonneg_left this hl0
  linarith

end General2

/-! ### Links in PL balls -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Links in a PL ball.** At a point `x` of a PL `(n+1)`-ball `B`, every cone neighbourhood of
`x` in `B` has a PL `n`-sphere as base exactly when `x ∉ ∂B`, and a PL `n`-ball otherwise. -/
theorem IsPLBallE.isPLSphere_iff_isPLBall_of_isConeNbhd {n : ℕ} {B L : Set E}
    (hB : IsPLBallE (n + 1) B) {x : E} (hxB : x ∈ B) (h : IsConeNbhd B x L) :
    (IsPLSphere n L ↔ x ∉ plBoundary (n + 1) B) ∧ (IsPLBallE n L ↔ x ∈ plBoundary (n + 1) B) := by
  classical
  have hM := hB.isPLManifold
  obtain ⟨e⟩ := hB
  obtain ⟨-, g, -, hg, -, hge⟩ := e.exists_maps
  have hBpoly : IsCompactPolyhedron B :=
    e.isCompactPolyhedron (isCell_unitCube _).isCompactPolyhedron
  have hxpoly : IsCompactPolyhedron ({x} : Set E) := by
    simpa using isCompactPolyhedron_convexHull_finset ({x} : Finset E)
  obtain ⟨K, hK, hKx, haff⟩ := hBpoly.exists_triangulation (ι := Unit) (Y := fun _ => {x})
    (fun _ => hxpoly) (fun _ => singleton_subset_iff.2 hxB) (M := Unit) (f := fun _ => g)
    (fun _ => hg)
  -- `x` is a vertex
  have hv : x ∈ K.vertices := by
    have hx' : x ∈ (subcomplexIn K {x}).space := by rw [(hKx ()).2]; rfl
    obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx'
    obtain ⟨hρK, hρx⟩ := mem_subcomplexIn_faces.1 hρ
    have hρeq : ρ = {x} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun v hv => hρx (subset_convexHull ℝ _ hv)⟩
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hρK
      have := hρx (subset_convexHull ℝ _ hv)
      rw [mem_singleton_iff] at this
      exact this ▸ hv
    rw [SimplicialComplex.mem_vertices, ← hρeq]
    exact hρK
  set L₀ := (TopComb.faceLink K {x}).space
  have hN₀ := hM.isConeNbhd_vertexLink hK hv
  have hdich := hM.vertexLink hK hv
  -- `g` is affine on each cone cell
  have hlin : ∀ y ∈ L₀, ∀ t ∈ Icc (0 : ℝ) 1,
      g (t • y + (1 - t) • x) = t • g y + (1 - t) • g x := by
    intro y hy t ht
    obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hy
    have hσx : σ ∪ {x} ∈ K.faces := hσ.2.2
    obtain ⟨A, hA⟩ := haff _ hσx ()
    have hyC : y ∈ convexHull ℝ ((σ ∪ {x} : Finset E) : Set E) :=
      convexHull_mono (by simp) hyσ
    have hxC : x ∈ convexHull ℝ ((σ ∪ {x} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hpC := convex_convexHull ℝ _ hyC hxC ht.1 (sub_nonneg.2 ht.2) (by ring)
    rw [hA hpC, hA hyC, hA hxC]
    have := A.toAffineMap.apply_lineMap x y t
    simp only [AffineMap.lineMap_apply_module, ContinuousAffineMap.coe_toAffineMap] at this
    rw [show t • y + (1 - t) • x = (1 - t) • x + t • y from add_comm _ _, this]
    exact add_comm _ _
  obtain ⟨hNc, ⟨φ⟩⟩ := hN₀.map hxB e.symm (g := g) (fun p => hge p) hlin
  -- the boundary in cube coordinates
  have hzI : g x ∈ unitCube (n + 1) := by rw [hge ⟨x, hxB⟩]; exact Subtype.coe_prop _
  have hbd : x ∈ plBoundary (n + 1) B ↔ g x ∈ frontier (unitCube (n + 1)) := by
    rw [e.plBoundary_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hge, Homeomorph.symm_apply_apply]
      exact hz
    · intro hz
      refine ⟨⟨g x, hzI⟩, hz, ?_⟩
      have : (⟨g x, hzI⟩ : unitCube (n + 1)) = e.toHomeomorph.symm ⟨x, hxB⟩ :=
        Subtype.ext (hge ⟨x, hxB⟩)
      rw [this, Homeomorph.apply_symm_apply]
  have hfr : g x ∈ frontier (unitCube (n + 1)) ↔ g x ∉ interior (unitCube (n + 1)) := by
    rw [(isCompact_unitCube (n + 1)).isClosed.frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨hzI, h⟩⟩
  have hsph₀ : IsPLSphere n L₀ ↔ x ∉ plBoundary (n + 1) B := by
    rw [hbd, hfr, not_not]
    constructor
    · intro hS
      exact mem_interior_of_isConeNbhd_of_isPLSphere hNc (hS.of_plEquiv φ)
    · intro hI
      exact (isPLSphere_of_isConeNbhd_of_mem_interior hNc hI).of_plEquiv φ.symm
  obtain ⟨ψ⟩ := hN₀.nonempty_plEquiv h
  have hsph : IsPLSphere n L ↔ x ∉ plBoundary (n + 1) B :=
    ⟨fun hS => hsph₀.1 (hS.of_plEquiv ψ), fun hx => (hsph₀.2 hx).of_plEquiv ψ.symm⟩
  refine ⟨hsph, ⟨fun hb => ?_, fun hx => ?_⟩⟩
  · by_contra hx
    exact (hsph.2 hx).not_isPLBall hb
  · rcases hdich with hS | hb
    · exact absurd hx (hsph₀.1 hS)
    · exact hb.of_plEquiv ψ.symm

end Ball

/-! ### Cone neighbourhoods at points of a codimension-0 ball -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A cone neighbourhood in `M` lying in `B ⊆ M` is a cone neighbourhood in `B`. -/
theorem IsConeNbhd.mono_space {M B L : Set E} {x : E} (h : IsConeNbhd M x L) (hBM : B ⊆ M)
    (hLB : coneSet x L ⊆ B) : IsConeNbhd B x L :=
  ⟨h.1, h.2.1, h.2.2.1, hLB, nhdsWithin_mono x hBM h.2.2.2.2⟩

theorem IsConeNbhd.exists_shrink_subset {X L : Set E} {x : E} (h : IsConeNbhd X x L)
    {W : Set E} (hW : W ∈ 𝓝 x) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 / 2 ∧
      coneSet x ((fun y => lam • y + (1 - lam) • x) '' L) ⊆ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨R, hR⟩ := h.1.isCompact.isBounded.subset_closedBall x
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  set lam := min (1 / 2 : ℝ) (r / (2 * R'))
  have hl0 : 0 < lam := lt_min (by norm_num) (by positivity)
  refine ⟨lam, hl0, min_le_left _ _, fun p hp => hrW ?_⟩
  have := coneSet_shrink_subset_closedBall hl0.le (R := R') (fun y hy =>
    (Metric.mem_closedBall.1 (hR hy)).trans (by simp only [R']; linarith [le_max_left R 0])) hp
  rw [Metric.mem_closedBall] at this
  rw [Metric.mem_ball]
  have h1 : lam * R' ≤ r / 2 := by
    calc lam * R' ≤ r / (2 * R') * R' := mul_le_mul_of_nonneg_right (min_le_right _ _) hR'.le
      _ = r / 2 := by field_simp
  linarith

/-- The shrunk base is PL homeomorphic to the base. -/
theorem nonempty_plEquiv_shrink {L : Set E} (hL : IsCompactPolyhedron L) (x : E) {lam : ℝ}
    (hl0 : 0 < lam) : Nonempty (PLEquiv L ((fun y => lam • y + (1 - lam) • x) '' L)) := by
  let H : E →ᴬ[ℝ] E := lam • (ContinuousLinearMap.id ℝ E).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ E ((1 - lam) • x)
  have hHinj : Function.Injective H := fun y y' h => by
    change lam • y + (1 - lam) • x = lam • y' + (1 - lam) • x at h
    exact smul_right_injective E hl0.ne' (add_right_cancel h)
  exact ⟨PLEquiv.ofInjOn' hL (isPLOn_continuousAffineMap H _) hHinj.injOn rfl⟩

/-- At a point of `M` interior to `M`, every cone neighbourhood has a PL sphere as base. -/
theorem IsPLInteriorPoint.isPLSphere_of_isConeNbhd {n : ℕ} {M L : Set E} {x : E}
    (hxi : IsPLInteriorPoint (n + 1) M x) (hxM : x ∈ M) (h : IsConeNbhd M x L) :
    IsPLSphere n L := by
  obtain ⟨B', hB'M, hB', hB'x, hxB'⟩ := hxi
  obtain ⟨V, hVo, hxV, hVB⟩ := mem_nhdsWithin.1 hB'x
  obtain ⟨lam, hl0, hl1, hsub⟩ := h.exists_shrink_subset (hVo.mem_nhds hxV)
  have h₁ := h.shrink hl0 (hl1.trans (by norm_num))
  have h₁' := h₁.mono_space hB'M fun p hp => hVB ⟨hsub hp, h₁.2.2.2.1 hp⟩
  have hS := ((hB'.isPLSphere_iff_isPLBall_of_isConeNbhd (mem_of_mem_nhdsWithin hxM hB'x)
    h₁').1).2 hxB'
  obtain ⟨φ⟩ := nonempty_plEquiv_shrink h.1 x hl0
  exact hS.of_plEquiv φ.symm

/-- **Links in PL manifolds, pair form, at a boundary point of a codimension-0 ball.** Let `B` be a
PL `(n+1)`-ball in a PL `(n+1)`-manifold `M`, and `x ∈ ∂B` a point interior to `M`. Then `x` has
arbitrarily small cone neighbourhoods `x * L` in `M` with `L` a PL `n`-sphere, `(x * L) ∩ B` the
subcone `x * (L ∩ B)`, and `L ∩ B` a PL `n`-ball (the base of a cone neighbourhood of `x` in `B`).
-/
theorem IsPLManifold.exists_isConeNbhd_of_mem_plBoundary {n : ℕ} {M B : Set E}
    (hM : IsPLManifold (n + 1) M) (hB : IsPLBallE (n + 1) B) (hBM : B ⊆ M) {x : E}
    (hx : x ∈ plBoundary (n + 1) B) (hxi : IsPLInteriorPoint (n + 1) M x) {U : Set E}
    (hU : U ∈ 𝓝 x) :
    ∃ L, IsConeNbhd M x L ∧ coneSet x L ⊆ U ∧ IsPLSphere n L ∧
      coneSet x L ∩ B = coneSet x (L ∩ B) ∧ IsPLBallE n (L ∩ B) ∧ IsConeNbhd B x (L ∩ B) := by
  classical
  have hxB : x ∈ B := plBoundary_subset _ _ hx
  obtain ⟨Lk, hN, hcone, hNB, -⟩ := exists_linkPair hM hB.isPLManifold hBM hxB
  have hS := hxi.isPLSphere_of_isConeNbhd (hBM hxB) hN
  have hball := ((hB.isPLSphere_iff_isPLBall_of_isConeNbhd hxB hNB).2).2 hx
  obtain ⟨lam, hl0, hl1, hsub⟩ := hN.exists_shrink_subset hU
  have hl1' : lam ≤ 1 := hl1.trans (by norm_num)
  set H : E → E := fun y => lam • y + (1 - lam) • x with hH
  have hLk := hN.2.2.1
  -- the trace of the shrunk base on `B`
  have htrace : H '' Lk ∩ B = H '' (Lk ∩ B) := by
    ext p
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hpB⟩
      have : H y ∈ coneSet x (Lk ∩ B) := hcone ▸ ⟨⟨y, hy, lam, ⟨hl0.le, hl1'⟩, rfl⟩, hpB⟩
      obtain ⟨y', hy', s, hs, hys⟩ := this
      rcases hLk y hy y' hy'.1 lam ⟨hl0.le, hl1'⟩ s hs hys with ⟨h0, -⟩ | ⟨-, rfl⟩
      · exact absurd h0 hl0.ne'
      · exact ⟨y, hy', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
      have : H y ∈ coneSet x Lk ∩ B := hcone ▸ ⟨y, hy, lam, ⟨hl0.le, hl1'⟩, rfl⟩
      exact this.2
  have hcomb : ∀ y (s : ℝ), s • H y + (1 - s) • x = (s * lam) • y + (1 - s * lam) • x :=
    fun y s => by simp only [hH]; module
  have hI : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s * lam ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨mul_nonneg hs.1 hl0.le, by nlinarith [hs.1, hs.2]⟩
  obtain ⟨y₀, hy₀⟩ : (Lk ∩ B).Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_of_mem_nhdsWithin hxB hNB.2.2.2.2
    exact ⟨y, hy⟩
  obtain ⟨φ⟩ := nonempty_plEquiv_shrink hN.1 x hl0
  obtain ⟨ψ⟩ := nonempty_plEquiv_shrink hNB.1 x hl0
  refine ⟨H '' Lk, hN.shrink hl0 hl1', hsub, hS.of_plEquiv φ, ?_, ?_, ?_⟩
  · rw [htrace]
    ext p
    constructor
    · rintro ⟨⟨_, ⟨y, hy, rfl⟩, s, hs, rfl⟩, hpB⟩
      rw [hcomb] at hpB ⊢
      have : (s * lam) • y + (1 - s * lam) • x ∈ coneSet x (Lk ∩ B) :=
        hcone ▸ ⟨⟨y, hy, _, hI hs, rfl⟩, hpB⟩
      obtain ⟨y', hy', s', hs', hys⟩ := this
      rcases hLk y hy y' hy'.1 _ (hI hs) s' hs' hys with ⟨h0, -⟩ | ⟨-, rfl⟩
      · rw [h0, zero_smul, sub_zero, one_smul, zero_add]
        exact ⟨H y₀, ⟨y₀, hy₀, rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · exact ⟨H y, ⟨y, hy', rfl⟩, s, hs, (hcomb y s).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, s, hs, rfl⟩
      refine ⟨⟨H y, ⟨y, hy.1, rfl⟩, s, hs, rfl⟩, ?_⟩
      rw [hcomb]
      have : (s * lam) • y + (1 - s * lam) • x ∈ coneSet x Lk ∩ B :=
        hcone ▸ ⟨y, hy, _, hI hs, rfl⟩
      exact this.2
  · rw [htrace]; exact hball.of_plEquiv ψ
  · rw [htrace]; exact hNB.shrink hl0 hl1'

/-- **Links in PL manifolds at an interior point of a codimension-0 ball.** If `B` is a
neighbourhood of `x ∈ B` in `M` and `x ∉ ∂B`, then `x` has arbitrarily small cone neighbourhoods
`x * L` in `M` with `L` a PL `n`-sphere inside `B`. -/
theorem IsPLManifold.exists_isConeNbhd_of_notMem_plBoundary {n : ℕ} {M B : Set E}
    (hM : IsPLManifold (n + 1) M) (hB : IsPLBallE (n + 1) B) (hBM : B ⊆ M) {x : E} (hxB : x ∈ B)
    (hBx : B ∈ 𝓝[M] x) (hx : x ∉ plBoundary (n + 1) B) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ L, IsConeNbhd M x L ∧ coneSet x L ⊆ U ∧ IsPLSphere n L ∧ L ⊆ B := by
  classical
  obtain ⟨Lk, hN, -⟩ := exists_linkPair hM hM le_rfl (hBM hxB)
  obtain ⟨V, hVo, hxV, hVB⟩ := mem_nhdsWithin.1 hBx
  obtain ⟨lam, hl0, hl1, hsub⟩ := hN.exists_shrink_subset (Filter.inter_mem hU (hVo.mem_nhds hxV))
  have h₁ := hN.shrink hl0 (hl1.trans (by norm_num))
  have hconeB : coneSet x ((fun y => lam • y + (1 - lam) • x) '' Lk) ⊆ B := fun p hp =>
    hVB ⟨(hsub hp).2, h₁.2.2.2.1 hp⟩
  have hS := ((hB.isPLSphere_iff_isPLBall_of_isConeNbhd hxB (h₁.mono_space hBM hconeB)).1).2 hx
  refine ⟨_, h₁, fun p hp => (hsub hp).1, hS, fun y hy => hconeB ⟨y, hy, 1, ⟨zero_le_one, le_rfl⟩,
    by simp⟩⟩

end Main

end TopComb
