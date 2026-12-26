module

public import TopComb.FlatStrips.NegativeCurvature
public import TopComb.HadamardSpaces.DistanceFunctions
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Axes of isometries of CAT(0) spaces

An **axis** of a map `g` with translation length `l` is a line `γ`, that is, an isometric embedding
of `ℝ`, with `g (γ t) = γ (t + l)` for all `t` (`IsAxis g l γ`).

* `IsAxis.abs_le_dist`: the points of an axis have the smallest displacement, `|l| ≤ d(y, g y)` for
  all `y`. The translation length is determined by `g` up to the sign.
* `IsAxis.exists_dist_le`: two axes with the same translation length `l ≠ 0` are parallel. In a
  CAT(0) space they bound a flat strip (`IsAxis.exists_flatStrip`).
* `IsAxis.comp_of_commute`: an isometry that commutes with `g` takes axes of `g` to axes of `g`. In
  a CAT(0) space an axis and its image bound a flat strip
  (`IsAxis.exists_flatStrip_of_commute`). If the curvature is at most `κ < 0`, then the image is the
  same line, and the isometry is a translation of the axis (`IsAxis.exists_translation_of_commute`).
* `exists_isAxis_of_isMinOn`: if the displacement of an isometry `g` of a CAT(0) space onto itself
  has a positive minimum at `x`, then `x` is on an axis of `g`.
* `axesSet g l`: the union of the axes with translation length `l`. For `l > 0` it is the set of the
  points with minimal displacement (`IsAxis.axesSet_eq`), and it is convex and closed.

The proof of the existence of an axis uses only midpoints: for the midpoint `m` of `y` and `g y` the
CAT(0) inequality gives `2 d(m, g m) ≤ d(y, g (g y))`. By induction the displacement at `x` of the
power of `g` with the exponent `2 ^ k` is `2 ^ k` times that of `g`.

Compare M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Theorem II.6.8.
-/

@[expose] public section

open Set TauCeti Function TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.FlatStrips

namespace TopComb.FlatQuadrangles

section Metric

variable {X : Type*} [MetricSpace X] {g h : X → X} {l l' : ℝ} {γ σ : ℝ → X}

/-- The line `γ` is an **axis** of the map `g` with the translation length `l`: it is an isometric
embedding of `ℝ`, and `g (γ t) = γ (t + l)` for all `t`. The number `l` can be negative, or zero if
`g` fixes all points of `γ`. -/
structure IsAxis (g : X → X) (l : ℝ) (γ : ℝ → X) : Prop where
  /-- An axis is a line. -/
  isometry : Isometry γ
  /-- The map is a translation of the line. -/
  apply_eq (t : ℝ) : g (γ t) = γ (t + l)

/-- The union of the axes of `g` with the translation length `l`. -/
def axesSet (g : X → X) (l : ℝ) : Set X := {x | ∃ γ, IsAxis g l γ ∧ x ∈ range γ}

theorem IsAxis.apply_mem (hγ : IsAxis g l γ) (t : ℝ) : γ t ∈ axesSet g l := ⟨γ, hγ, t, rfl⟩

/-- The parameter of an axis can be shifted. -/
theorem IsAxis.comp_add (hγ : IsAxis g l γ) (a : ℝ) : IsAxis g l fun t => γ (t + a) :=
  ⟨hγ.isometry.comp (IsometryEquiv.addRight a).isometry, fun t => by
    rw [hγ.apply_eq, add_right_comm]⟩

/-- An axis with the opposite orientation. -/
theorem IsAxis.comp_neg (hγ : IsAxis g l γ) : IsAxis g (-l) fun t => γ (-t) :=
  ⟨hγ.isometry.comp (IsometryEquiv.neg ℝ).isometry, fun t => by
    rw [hγ.apply_eq, neg_add, neg_neg]⟩

theorem IsAxis.iterate (hγ : IsAxis g l γ) (n : ℕ) : IsAxis (g^[n]) (n * l) γ := by
  refine ⟨hγ.isometry, fun t => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, hγ.apply_eq]
    push_cast
    ring_nf

theorem IsAxis.dist_apply (hγ : IsAxis g l γ) (t : ℝ) : dist (γ t) (g (γ t)) = |l| := by
  rw [hγ.apply_eq, hγ.isometry.dist_eq, Real.dist_eq, abs_sub_comm, add_sub_cancel_left]

/-- An isometry moves a point by at most `n` times the displacement if it is applied `n` times. -/
theorem dist_iterate_le (hg : Isometry g) (y : X) (n : ℕ) :
    dist y (g^[n] y) ≤ n * dist y (g y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := dist_triangle y (g^[n] y) (g^[n + 1] y)
    rw [iterate_succ_apply, (hg.iterate n).dist_eq] at h1
    rw [iterate_succ_apply]
    push_cast
    linarith

/-- **The points of an axis have the smallest displacement.** -/
theorem IsAxis.abs_le_dist (hg : Isometry g) (hγ : IsAxis g l γ) (y : X) : |l| ≤ dist y (g y) := by
  have key (n : ℕ) : (n : ℝ) * (|l| - dist y (g y)) ≤ 2 * dist (γ 0) y := by
    have h1 := (hγ.iterate n).dist_apply 0
    have h2 := dist_triangle4 (γ 0) y (g^[n] y) (g^[n] (γ 0))
    rw [(hg.iterate n).dist_eq, h1, abs_mul, Nat.abs_cast, dist_comm y (γ 0)] at h2
    linarith [dist_iterate_le hg y n]
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist (γ 0) y / (|l| - dist y (g y)))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
  linarith [key n]

/-- The translation length of an axis is determined by the isometry up to the sign. -/
theorem IsAxis.abs_eq_abs (hg : Isometry g) (hγ : IsAxis g l γ) (hσ : IsAxis g l' σ) :
    |l| = |l'| :=
  le_antisymm ((hγ.abs_le_dist hg (σ 0)).trans_eq (hσ.dist_apply 0))
    ((hσ.abs_le_dist hg (γ 0)).trans_eq (hγ.dist_apply 0))

/-- The points of an axis are points of minimal displacement. -/
theorem IsAxis.isMinOn (hg : Isometry g) (hγ : IsAxis g l γ) (t : ℝ) :
    IsMinOn (fun x => dist x (g x)) univ (γ t) := fun y _ =>
  (hγ.dist_apply t).trans_le (hγ.abs_le_dist hg y)

/-- **Two axes of an isometry are parallel**: if `γ` and `σ` are axes with the same translation
length `l ≠ 0`, then the distance of `γ t` and `σ t` is bounded. -/
theorem IsAxis.exists_dist_le (hg : Isometry g) (hl : l ≠ 0) (hγ : IsAxis g l γ)
    (hσ : IsAxis g l σ) : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C := by
  have hp : Periodic (fun t => dist (γ t) (σ t)) l := fun t => by
    change dist (γ (t + l)) (σ (t + l)) = dist (γ t) (σ t)
    rw [← hγ.apply_eq, ← hσ.apply_eq, hg.dist_eq]
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hl
    (hγ.isometry.continuous.dist hσ.isometry.continuous)).bddAbove
  exact ⟨C, fun t => hC ⟨t, rfl⟩⟩

/-- **An isometry that commutes with `g` takes axes of `g` to axes of `g`.** -/
theorem IsAxis.comp_of_commute (hγ : IsAxis g l γ) (hh : Isometry h) (hc : ∀ x, h (g x) = g (h x)) :
    IsAxis g l fun t => h (γ t) :=
  ⟨hh.comp hγ.isometry, fun t => by rw [← hc, hγ.apply_eq]⟩

/-- An isometry that commutes with `g` maps the union of the axes of `g` to itself. -/
theorem apply_mem_axesSet (hh : Isometry h) (hc : ∀ x, h (g x) = g (h x)) {x : X}
    (hx : x ∈ axesSet g l) : h x ∈ axesSet g l := by
  obtain ⟨γ, hγ, t, rfl⟩ := hx
  exact (hγ.comp_of_commute hh hc).apply_mem t

end Metric

section CATZero

variable {X : Type*} [MetricSpace X] [IsCATZeroSpace X] {g h : X → X} {l : ℝ} {γ σ : ℝ → X}

/-- **Two axes of an isometry of a CAT(0) space bound a flat strip.** -/
theorem IsAxis.exists_flatStrip (hg : Isometry g) (hl : l ≠ 0) (hγ : IsAxis g l γ)
    (hσ : IsAxis g l σ) : ∃ (w : ℝ) (hw : 0 ≤ w) (a : ℝ) (Φ : WithLp 2 (ℝ × Icc 0 w) → X),
      Isometry Φ ∧ IsGeodConvex (range Φ) ∧
      (∀ t, Φ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw⟩)) = γ t) ∧
      ∀ t, Φ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw⟩)) = σ (t + a) :=
  TopComb.FlatStrips.exists_flatStrip hγ.isometry hσ.isometry (hγ.exists_dist_le hg hl hσ)

/-- **Commuting isometries and flat strips.** If `γ` is an axis of the isometry `g` with translation
length `l ≠ 0`, and the isometry `h` commutes with `g`, then the lines `γ` and `h ∘ γ` bound a flat
strip. -/
theorem IsAxis.exists_flatStrip_of_commute (hg : Isometry g) (hl : l ≠ 0) (hγ : IsAxis g l γ)
    (hh : Isometry h) (hc : ∀ x, h (g x) = g (h x)) :
    ∃ (w : ℝ) (hw : 0 ≤ w) (a : ℝ) (Φ : WithLp 2 (ℝ × Icc 0 w) → X),
      Isometry Φ ∧ IsGeodConvex (range Φ) ∧
      (∀ t, Φ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw⟩)) = γ t) ∧
      ∀ t, Φ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw⟩)) = h (γ (t + a)) :=
  hγ.exists_flatStrip hg hl (hγ.comp_of_commute hh hc)

/-- **Axes in negative curvature are unique**: in a CAT(0) space of curvature at most `κ < 0` two
axes of an isometry with the same translation length `l ≠ 0` differ by a shift of the parameter. -/
theorem IsAxis.exists_eq_comp_add {κ : ℝ} (hκ : κ < 0) [CurvatureLE κ X] (hg : Isometry g)
    (hl : l ≠ 0) (hγ : IsAxis g l γ) (hσ : IsAxis g l σ) : ∃ a, ∀ t, γ t = σ (t + a) :=
  exists_eq_of_bounded hκ hγ.isometry hσ.isometry (hγ.exists_dist_le hg hl hσ)

/-- **Commuting isometries in negative curvature.** Let `γ` be an axis of an isometry `g` with
translation length `l ≠ 0` in a CAT(0) space of curvature at most `κ < 0`. Then every isometry that
commutes with `g` is a translation of `γ`, so that `γ` is an axis of it, or it fixes all points of
`γ`. -/
theorem IsAxis.exists_translation_of_commute {κ : ℝ} (hκ : κ < 0) [CurvatureLE κ X]
    (hg : Isometry g) (hl : l ≠ 0) (hγ : IsAxis g l γ) (hh : Isometry h)
    (hc : ∀ x, h (g x) = g (h x)) : ∃ c, IsAxis h c γ := by
  obtain ⟨a, ha⟩ := (hγ.comp_of_commute hh hc).exists_eq_comp_add hκ hg hl hγ
  exact ⟨a, hγ.isometry, ha⟩

/-- For the midpoint `m` of `y` and `g y` twice the displacement is at most `d(y, g (g y))`. -/
theorem exists_two_mul_dist_le (hg : Isometry g) (y : X) :
    ∃ m, 2 * dist m (g m) ≤ dist y (g (g y)) := by
  obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment y (g y)
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 := dist_apply_apply_le hτ.reverse (hτ.comp_isometry hg) ht
  rw [dist_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
  change dist (τ (1 / 2)) (g (τ (1 / 2))) ≤ _ at h1
  exact ⟨τ (1 / 2), by linarith⟩

variable {g : X ≃ᵢ X} {x : X}

/-- The displacement of the powers of an isometry at a point with minimal displacement. -/
theorem dist_pow_apply_of_isMinOn (hx : IsMinOn (fun x => dist x (g x)) univ x) (n : ℕ) :
    dist x ((g ^ n) x) = n * dist x (g x) := by
  have hpow (n : ℕ) (y : X) : (g ^ n) y = g^[n] y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => rw [pow_succ, IsometryEquiv.mul_apply, ih, iterate_succ_apply]
  -- the powers with exponents `2 ^ k`
  have h2 (k : ℕ) : ∀ y, 2 ^ k * dist x (g x) ≤ dist y ((g ^ 2 ^ k) y) := by
    induction k with
    | zero => exact fun y => by simpa using hx (mem_univ y)
    | succ k ih =>
      intro y
      obtain ⟨m, hm⟩ := exists_two_mul_dist_le (g ^ 2 ^ k).isometry y
      have h3 := ih m
      rw [pow_succ (2 : ℝ), pow_succ 2 k, mul_two ((2 : ℕ) ^ k), pow_add g, IsometryEquiv.mul_apply]
      linarith
  refine le_antisymm ?_ ?_
  · rw [hpow]
    exact dist_iterate_le g.isometry x n
  · have h3 := h2 n x
    have h4 := dist_triangle x ((g ^ n) x) ((g ^ 2 ^ n) x)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := n)).le
    rw [hk, pow_add, IsometryEquiv.mul_apply, (g ^ n).isometry.dist_eq,
      ← IsometryEquiv.mul_apply, ← pow_add, ← hk, hpow k] at h4
    have h5 := dist_iterate_le g.isometry x k
    have h6 : (2 : ℝ) ^ n = n + k := by exact_mod_cast hk
    rw [h6] at h3
    linarith

/-- **Existence of an axis.** Let `g` be an isometry of a CAT(0) space onto itself. If the
displacement `d(x, g x)` is minimal at `x` and positive, then there is an axis of `g` through `x`
with the translation length `d(x, g x)`. The space need not be complete. -/
theorem exists_isAxis_of_isMinOn (hx : IsMinOn (fun x => dist x (g x)) univ x)
    (h0 : 0 < dist x (g x)) : ∃ γ, IsAxis g (dist x (g x)) γ ∧ γ 0 = x := by
  set l := dist x (g x)
  -- the distances in the orbit of `x`
  have horbit {m n : ℤ} (hmn : m ≤ n) : dist ((g ^ m) x) ((g ^ n) x) = (n - m) * l := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn)
    obtain rfl : n = m + k := by omega
    rw [zpow_add, IsometryEquiv.mul_apply, (g ^ m).isometry.dist_eq, zpow_natCast,
      dist_pow_apply_of_isMinOn hx]
    push_cast
    ring
  obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x (g x)
  have hfr (u : ℝ) : Int.fract u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  -- the broken line through the orbit, with the parameter `u = t / l`
  let c (u : ℝ) : X := (g ^ ⌊u⌋) (τ (Int.fract u))
  have h1 (u : ℝ) : dist ((g ^ ⌊u⌋) x) (c u) = Int.fract u * l := by
    rw [(g ^ ⌊u⌋).isometry.dist_eq, hτ.dist_source_apply (hfr u)]
  have h2 (u : ℝ) : dist (c u) ((g ^ (⌊u⌋ + 1)) x) = (1 - Int.fract u) * l := by
    rw [zpow_add, zpow_one, IsometryEquiv.mul_apply, (g ^ ⌊u⌋).isometry.dist_eq,
      hτ.dist_apply_target (hfr u)]
  have hc {u v : ℝ} (huv : u ≤ v) : dist (c u) (c v) = (v - u) * l := by
    have hfl := Int.floor_le_floor huv
    have eu := Int.floor_add_fract u
    have ev := Int.floor_add_fract v
    refine le_antisymm ?_ ?_
    · rcases hfl.eq_or_lt with h | h
      · have h3 : Int.fract u ≤ Int.fract v := by
          have : (⌊u⌋ : ℝ) = ⌊v⌋ := by rw [h]
          linarith
        change dist ((g ^ ⌊u⌋) _) ((g ^ ⌊v⌋) _) ≤ _
        rw [h, (g ^ ⌊v⌋).isometry.dist_eq, hτ.dist_eq _ (hfr u) _ (hfr v), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h3)]
        refine le_of_eq (congrArg (· * l) ?_)
        have : (⌊u⌋ : ℝ) = ⌊v⌋ := by rw [h]
        linarith
      · have h3 := dist_triangle4 (c u) ((g ^ (⌊u⌋ + 1)) x) ((g ^ ⌊v⌋) x) (c v)
        rw [h2, horbit (Int.add_one_le_iff.2 h), h1] at h3
        refine h3.trans_eq ?_
        push_cast
        linear_combination l * (ev - eu)
    · have h3 := dist_triangle4 ((g ^ ⌊u⌋) x) (c u) (c v) ((g ^ (⌊v⌋ + 1)) x)
      rw [horbit (by omega), h1, h2] at h3
      push_cast at h3
      have h4 : (v - u) * l = (⌊v⌋ + 1 - ⌊u⌋) * l - Int.fract u * l - (1 - Int.fract v) * l := by
        linear_combination l * (eu - ev)
      linarith
  refine ⟨fun t => c (t / l), ⟨Isometry.of_dist_eq fun s t => ?_, fun t => ?_⟩, ?_⟩
  · wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s]
      exact this t s (le_of_not_ge hst)
    · rw [hc (div_le_div_of_nonneg_right hst h0.le), Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hst), ← sub_div, div_mul_cancel₀ _ h0.ne']
  · change g ((g ^ ⌊t / l⌋) (τ (Int.fract (t / l)))) =
      (g ^ ⌊(t + l) / l⌋) (τ (Int.fract ((t + l) / l)))
    rw [add_div, div_self h0.ne', Int.floor_add_one, Int.fract_add_one, add_comm, zpow_add,
      zpow_one]
    rfl
  · change (g ^ ⌊0 / l⌋) (τ (Int.fract (0 / l))) = x
    rw [zero_div, Int.floor_zero, Int.fract_zero, zpow_zero, hτ.source]
    rfl

/-- **The union of the axes is the set of minimal displacement.** If an isometry `g` of a CAT(0)
space onto itself has an axis with translation length `l > 0`, then the union of the axes with this
translation length is the set of the points with minimal displacement. -/
theorem IsAxis.axesSet_eq (hl : 0 < l) (hγ : IsAxis g l γ) :
    axesSet g l = {x | IsMinOn (fun x => dist x (g x)) univ x} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨σ, hσ, t, rfl⟩
    exact hσ.isMinOn g.isometry t
  · have h1 : dist x (g x) = l := by
      refine le_antisymm ?_ ((le_abs_self l).trans (hγ.abs_le_dist g.isometry x))
      have : dist x (g x) ≤ dist (γ 0) (g (γ 0)) := hx (mem_univ (γ 0))
      rwa [hγ.dist_apply, abs_of_pos hl] at this
    obtain ⟨σ, hσ, h2⟩ := exists_isAxis_of_isMinOn hx (h1 ▸ hl)
    exact ⟨σ, h1 ▸ hσ, 0, h2⟩

/-- The union of the axes with a positive translation length is convex. -/
theorem isGeodConvex_axesSet (hl : 0 < l) : IsGeodConvex (axesSet g l) := by
  rcases (axesSet g l).eq_empty_or_nonempty with h | ⟨x, γ, hγ, -⟩
  · rw [h]
    exact fun _ hx => hx.elim
  · rw [hγ.axesSet_eq hl]
    exact isGeodConvex_isMinOn_displacement g.isometry

/-- The union of the axes with a positive translation length is closed. -/
theorem isClosed_axesSet (hl : 0 < l) : IsClosed (axesSet g l) := by
  rcases (axesSet g l).eq_empty_or_nonempty with h | ⟨x, γ, hγ, -⟩
  · rw [h]
    exact isClosed_empty
  · rw [hγ.axesSet_eq hl]
    exact isClosed_isMinOn_displacement g.isometry

end CATZero

end TopComb.FlatQuadrangles
