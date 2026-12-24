module

public import TopComb.Manifold.TopologicalSurface.PlaneArcs

/-!
# The brick tiling of the plane

For `δ > 0` the plane is tiled by the rectangles `Tile δ (k, j)` with lower left corner
`δ (2 k + j, j)`, width `2 δ` and height `δ`. Consecutive rows are shifted by half the width, so
that at most three tiles meet in a point: two different tiles with a common point meet in one of
the six sides of each. The six neighbours of a tile, in the cyclic order of the sides, are
`tileNbr i p`, and `exists_tileMap` parametrizes the tile by the closed disc so that the `i`-th of
the six arcs of length `1 / 6` of the circle is carried onto the side shared with `tileNbr i p`.

## Main definitions and results

* `TopComb.Surface.Tile`, `TopComb.Surface.tileInt`, `TopComb.Surface.tileEdges`: the tiles, their
  interiors and the union of the sides of the tiles.
* `TopComb.Surface.exists_mem_tile`, `TopComb.Surface.eventually_mem_tile`,
  `TopComb.Surface.exists_tileNbr`: the tiles cover the plane, are locally finite and meet in sides.
* `TopComb.Surface.exists_tileMap`: the parametrization of a tile.
* `TopComb.Surface.exists_edgePath`: along a path in the plane two points on sides of the tiles met
  by the path are joined by an arc in the sides of these tiles.
-/

@[expose] public section

open Set Topology Function

noncomputable section

namespace TopComb.Surface

/-- The rectangle `[δ m, δ (m + 2)] × [δ j, δ (j + 1)]` with `m = 2 k + j`, for `p = (k, j)`. -/
def Tile (δ : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  {z | ((2 * p.1 + p.2 : ℤ) : ℝ) ≤ z.re / δ ∧ z.re / δ ≤ ((2 * p.1 + p.2 + 2 : ℤ) : ℝ) ∧
    (p.2 : ℝ) ≤ z.im / δ ∧ z.im / δ ≤ ((p.2 + 1 : ℤ) : ℝ)}

/-- The open rectangle `(δ m, δ (m + 2)) × (δ j, δ (j + 1))` with `m = 2 k + j`. -/
def tileInt (δ : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  {z | ((2 * p.1 + p.2 : ℤ) : ℝ) < z.re / δ ∧ z.re / δ < ((2 * p.1 + p.2 + 2 : ℤ) : ℝ) ∧
    (p.2 : ℝ) < z.im / δ ∧ z.im / δ < ((p.2 + 1 : ℤ) : ℝ)}

/-- The union of the sides of the tiles: the points that lie in two different tiles. -/
def tileEdges (δ : ℝ) : Set ℂ := {z | ∃ p q, p ≠ q ∧ z ∈ Tile δ p ∧ z ∈ Tile δ q}

/-- The neighbour of a tile across its `i`-th side; the sides are the right side, the right and the
left half of the top, the left side, the left and the right half of the bottom. -/
def tileNbr (i : Fin 6) (p : ℤ × ℤ) : ℤ × ℤ :=
  match i with
  | 0 => (p.1 + 1, p.2)
  | 1 => (p.1, p.2 + 1)
  | 2 => (p.1 - 1, p.2 + 1)
  | 3 => (p.1 - 1, p.2)
  | 4 => (p.1, p.2 - 1)
  | 5 => (p.1 + 1, p.2 - 1)

theorem tileNbr_ne (i : Fin 6) (p : ℤ × ℤ) : tileNbr i p ≠ p := by
  obtain ⟨k, j⟩ := p
  fin_cases i <;> simp [tileNbr]

variable {δ : ℝ}

theorem isOpen_tileInt (δ : ℝ) (p : ℤ × ℤ) : IsOpen (tileInt δ p) := by
  have h1 : Continuous fun z : ℂ => z.re / δ := Complex.continuous_re.div_const δ
  have h2 : Continuous fun z : ℂ => z.im / δ := Complex.continuous_im.div_const δ
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))

theorem tileInt_subset (δ : ℝ) (p : ℤ × ℤ) : tileInt δ p ⊆ Tile δ p :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

theorem convex_tileInt (δ : ℝ) (p : ℤ × ℤ) : Convex ℝ (tileInt δ p) := by
  intro z hz w hw s t hs ht hst
  obtain ⟨a, b, c, d⟩ := hz
  obtain ⟨a', b', c', d'⟩ := hw
  have e1 : (s • z + t • w).re / δ = s • (z.re / δ) + t • (w.re / δ) := by simp; ring
  have e2 : (s • z + t • w).im / δ = s • (z.im / δ) + t • (w.im / δ) := by simp; ring
  have h1 := convex_Ioo _ _ ⟨a, b⟩ ⟨a', b'⟩ hs ht hst
  have h2 := convex_Ioo _ _ ⟨c, d⟩ ⟨c', d'⟩ hs ht hst
  rw [← e1] at h1
  rw [← e2] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- The tiles cover the plane. -/
theorem exists_mem_tile (δ : ℝ) (z : ℂ) : ∃ p, z ∈ Tile δ p := by
  set j := ⌊z.im / δ⌋ with hj
  set k := ⌊(z.re / δ - j) / 2⌋ with hk
  have h1 := Int.floor_le (z.im / δ)
  have h2 := (Int.lt_floor_add_one (z.im / δ)).le
  have h3 := Int.floor_le ((z.re / δ - j) / 2)
  have h4 := (Int.lt_floor_add_one ((z.re / δ - j) / 2)).le
  rw [← hj] at h1 h2
  rw [← hk] at h3 h4
  refine ⟨(k, j), ?_, ?_, h1, ?_⟩ <;> push_cast <;> linarith

/-- The tiles are closed and locally finite: a point near `z` lies only in tiles that contain
`z`. -/
theorem eventually_mem_tile (δ : ℝ) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, ∀ p, w ∈ Tile δ p → z ∈ Tile δ p := by
  have h1 : Continuous fun z : ℂ => z.re / δ := Complex.continuous_re.div_const δ
  have h2 : Continuous fun z : ℂ => z.im / δ := Complex.continuous_im.div_const δ
  have up : ∀ {f : ℂ → ℝ}, Continuous f → ∀ᶠ w in 𝓝 z, ∀ n : ℤ, (n : ℝ) ≤ f w → n ≤ f z := by
    intro f hf
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const
      (Int.lt_floor_add_one (f z))] with w hw n hn
    have : (n : ℝ) < ⌊f z⌋ + 1 := lt_of_le_of_lt hn hw
    have h3 : n < ⌊f z⌋ + 1 := by exact_mod_cast this
    exact (Int.cast_le.2 (Int.lt_add_one_iff.1 h3)).trans (Int.floor_le _)
  have dn : ∀ {f : ℂ → ℝ}, Continuous f → ∀ᶠ w in 𝓝 z, ∀ n : ℤ, f w ≤ (n : ℝ) → f z ≤ n := by
    intro f hf
    filter_upwards [up (f := fun w => -f w) hf.neg] with w hw n hn
    have := hw (-n) (by push_cast; linarith)
    push_cast at this; linarith
  filter_upwards [up h1, dn h1, up h2, dn h2] with w a b c d p hp
  exact ⟨a _ hp.1, b _ hp.2.1, c _ hp.2.2.1, d _ hp.2.2.2⟩

theorem isClosed_tile (δ : ℝ) (p : ℤ × ℤ) : IsClosed (Tile δ p) := by
  have h1 : Continuous fun z : ℂ => z.re / δ := Complex.continuous_re.div_const δ
  have h2 : Continuous fun z : ℂ => z.im / δ := Complex.continuous_im.div_const δ
  exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
    ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const)))

/-- Two different tiles with a common point are neighbours. -/
theorem exists_tileNbr {p q : ℤ × ℤ} (hpq : q ≠ p) {z : ℂ} (hp : z ∈ Tile δ p) (hq : z ∈ Tile δ q) :
    ∃ i, q = tileNbr i p := by
  obtain ⟨k, j⟩ := p
  obtain ⟨k', j'⟩ := q
  obtain ⟨a, b, c, d⟩ := hp
  obtain ⟨a', b', c', d'⟩ := hq
  have h1 : 2 * k + j ≤ 2 * k' + j' + 2 := by exact_mod_cast a.trans b'
  have h2 : 2 * k' + j' ≤ 2 * k + j + 2 := by exact_mod_cast a'.trans b
  have h3 : j ≤ j' + 1 := by exact_mod_cast c.trans d'
  have h4 : j' ≤ j + 1 := by exact_mod_cast c'.trans d
  have h5 : ¬ (k' = k ∧ j' = j) := fun h => hpq (Prod.ext h.1 h.2)
  have : (k' = k + 1 ∧ j' = j) ∨ (k' = k ∧ j' = j + 1) ∨ (k' = k - 1 ∧ j' = j + 1) ∨
      (k' = k - 1 ∧ j' = j) ∨ (k' = k ∧ j' = j - 1) ∨ (k' = k + 1 ∧ j' = j - 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

theorem eq_of_mem_tileInt {p q : ℤ × ℤ} {z : ℂ} (hp : z ∈ tileInt δ p) (hq : z ∈ Tile δ q) :
    q = p := by
  by_contra hne
  obtain ⟨k, j⟩ := p
  obtain ⟨k', j'⟩ := q
  obtain ⟨a, b, c, d⟩ := hp
  obtain ⟨a', b', c', d'⟩ := hq
  have h1 : 2 * k + j < 2 * k' + j' + 2 := by exact_mod_cast a.trans_le b'
  have h2 : 2 * k' + j' < 2 * k + j + 2 := by exact_mod_cast a'.trans_lt b
  have h3 : j < j' + 1 := by exact_mod_cast c.trans_le d'
  have h4 : j' < j + 1 := by exact_mod_cast c'.trans_lt d
  exact hne (Prod.ext (by change k' = k; omega) (by change j' = j; omega))

/-- A point of a tile that is not in its interior lies in a neighbour. -/
theorem exists_mem_tileNbr {p : ℤ × ℤ} {z : ℂ} (hp : z ∈ Tile δ p) (h : z ∉ tileInt δ p) :
    ∃ i, z ∈ Tile δ (tileNbr i p) := by
  by_contra hne
  push Not at hne
  have h0 : ∀ q, z ∈ Tile δ q → q = p := fun q hq => by
    by_contra hqp
    obtain ⟨i, rfl⟩ := exists_tileNbr hqp hp hq
    exact hne i hq
  obtain ⟨k, j⟩ := p
  obtain ⟨a, b, c, d⟩ := hp
  refine h ⟨lt_of_le_of_ne a fun e => ?_, lt_of_le_of_ne b fun e => ?_,
    lt_of_le_of_ne c fun e => ?_, lt_of_le_of_ne d fun e => ?_⟩
  · simp only at e
    have := h0 (k - 1, j) ⟨by push_cast at e ⊢; linarith, by push_cast at e ⊢; linarith, c, d⟩
    simp at this
  · simp only at e
    have := h0 (k + 1, j) ⟨by push_cast at e ⊢; linarith, by push_cast at e ⊢; linarith, c, d⟩
    simp at this
  · rcases le_total ((2 * k + j + 1 : ℤ) : ℝ) (z.re / δ) with h' | h' <;>
      simp only at e a b
    · have := h0 (k + 1, j - 1) ⟨by push_cast at h' ⊢; linarith, by push_cast at b ⊢; linarith,
        by push_cast at e ⊢; linarith, by push_cast at e ⊢; linarith⟩
      simp at this
    · have := h0 (k, j - 1) ⟨by push_cast at a ⊢; linarith, by push_cast at h' ⊢; linarith,
        by push_cast at e ⊢; linarith, by push_cast at e ⊢; linarith⟩
      simp at this
  · rcases le_total ((2 * k + j + 1 : ℤ) : ℝ) (z.re / δ) with h' | h' <;>
      simp only at e a b
    · have := h0 (k, j + 1) ⟨by push_cast at h' ⊢; linarith, by push_cast at b ⊢; linarith,
        by push_cast at e ⊢; linarith, by push_cast at e ⊢; linarith⟩
      simp at this
    · have := h0 (k - 1, j + 1) ⟨by push_cast at a ⊢; linarith, by push_cast at h' ⊢; linarith,
        by push_cast at e ⊢; linarith, by push_cast at e ⊢; linarith⟩
      simp at this

theorem mem_tileEdges_iff {p : ℤ × ℤ} {z : ℂ} (hp : z ∈ Tile δ p) :
    z ∈ tileEdges δ ↔ z ∉ tileInt δ p := by
  constructor
  · rintro ⟨q, q', hne, hq, hq'⟩ h
    exact hne ((eq_of_mem_tileInt h hq).trans (eq_of_mem_tileInt h hq').symm)
  · intro h
    obtain ⟨i, hi⟩ := exists_mem_tileNbr hp h
    exact ⟨_, _, tileNbr_ne i p, hi, hp⟩

theorem isClosed_tileEdges (δ : ℝ) : IsClosed (tileEdges δ) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [eventually_mem_tile δ z] with w hw h
  obtain ⟨p, q, hne, hp, hq⟩ := h
  exact hz ⟨p, q, hne, hw p hp, hw q hq⟩

theorem dist_le_of_mem_tile (hδ : 0 < δ) {p : ℤ × ℤ} {z w : ℂ} (hz : z ∈ Tile δ p)
    (hw : w ∈ Tile δ p) : dist z w ≤ 3 * δ := by
  obtain ⟨a, b, c, d⟩ := hz
  obtain ⟨a', b', c', d'⟩ := hw
  push_cast at a b c d a' b' c' d'
  have e : ∀ x : ℝ, x = x / δ * δ := fun x => by field_simp
  have h1 : |(z - w).re| ≤ 2 * δ := by
    rw [Complex.sub_re, e z.re, e w.re, ← sub_mul, abs_mul, abs_of_pos hδ]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hδ.le
  have h2 : |(z - w).im| ≤ 1 * δ := by
    rw [Complex.sub_im, e z.im, e w.im, ← sub_mul, abs_mul, abs_of_pos hδ]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hδ.le
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Finitely many tiles meet a bounded set. -/
theorem finite_tile (hδ : 0 < δ) (R : ℝ) :
    {p | (Tile δ p ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (R / δ)
  refine ((finite_Icc (-(2 * n + 4 : ℤ)) (2 * n + 4)).prod
    (finite_Icc (-(n + 1 : ℤ)) (n + 1))).subset ?_
  rintro ⟨k, j⟩ ⟨z, ⟨a, b, c, d⟩, hz⟩
  rw [mem_closedBall_zero_iff] at hz
  have h1 : |z.re / δ| ≤ n := by
    rw [abs_div, abs_of_pos hδ]
    exact ((div_le_div_iff_of_pos_right hδ).2 ((Complex.abs_re_le_norm z).trans hz)).trans hn
  have h2 : |z.im / δ| ≤ n := by
    rw [abs_div, abs_of_pos hδ]
    exact ((div_le_div_iff_of_pos_right hδ).2 ((Complex.abs_im_le_norm z).trans hz)).trans hn
  rw [abs_le] at h1 h2
  simp only at a b c d
  have e1 : (2 * k + j : ℤ) ≤ n := by exact_mod_cast a.trans h1.2
  have e2 : (-n : ℤ) ≤ 2 * k + j + 2 := by exact_mod_cast h1.1.trans b
  have e3 : j ≤ n := by exact_mod_cast c.trans h2.2
  have e4 : (-n : ℤ) ≤ j + 1 := by exact_mod_cast h2.1.trans d
  constructor <;> constructor <;> simp only <;> omega

/-- **Parametrization of a tile.** A continuous injection of the closed disc onto a tile that
carries the `i`-th arc of length `1 / 6` of the circle onto the side shared with the `i`-th
neighbour. -/
theorem exists_tileMap (hδ : 0 < δ) (p : ℤ × ℤ) : ∃ χ : Disk → ℂ, Continuous χ ∧ Injective χ ∧
    range χ = Tile δ p ∧ ∀ (i : Fin 6) z, χ z ∈ Tile δ (tileNbr i p) ↔ z ∈ hexArc i := by
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := exists_brickMap
  have hβB : ∀ z, β z ∈ Brick := fun z => b3 ▸ ⟨z, rfl⟩
  let m : ℂ := ⟨(2 * p.1 + p.2 : ℤ), p.2⟩
  let χ : Disk → ℂ := fun z => (δ : ℂ) * (m + β z)
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hre : ∀ z, (χ z).re / δ = ((2 * p.1 + p.2 : ℤ) : ℝ) + (β z).re := fun z => by
    simp only [χ, Complex.re_ofReal_mul, Complex.add_re, m]; field_simp
  have him : ∀ z, (χ z).im / δ = (p.2 : ℝ) + (β z).im := fun z => by
    simp only [χ, Complex.im_ofReal_mul, Complex.add_im, m]; field_simp
  have key : ∀ (k : ℕ), k < 6 → ∀ z,
      (∃ v ∈ Icc (k : ℝ) (k + 1), brickLoop v = β z) ↔ z ∈ hexArc k := by
    intro k hk z
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hk6 : (k : ℝ) + 1 ≤ 6 := by exact_mod_cast hk
    constructor
    · rintro ⟨v, hv, hvz⟩
      rw [b5 v ⟨by linarith [hv.1], by linarith [hv.2]⟩ _ hvz.symm]
      exact ⟨v / 6, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨6 * x, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        (b4 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).symm⟩
  refine ⟨χ, continuous_const.mul (continuous_const.add b1), fun z w h =>
    b2 (add_left_cancel (mul_left_cancel₀ hδ0 h)), ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨a, b⟩, c, d⟩ := hβB z
      simp only [Tile, mem_ofPred_eq, hre, him]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨a, b, c, d⟩
      have : w / δ - m ∈ range β := by
        rw [b3]
        have e1 : (w / δ - m).re = w.re / δ - ((2 * p.1 + p.2 : ℤ) : ℝ) := by
          rw [Complex.sub_re, Complex.div_ofReal_re]
        have e2 : (w / δ - m).im = w.im / δ - p.2 := by
          rw [Complex.sub_im, Complex.div_ofReal_im]
        push_cast at a b c d e1
        refine ⟨?_, ?_⟩
        · rw [e1]; constructor <;> linarith
        · rw [e2]; constructor <;> linarith
      obtain ⟨z, hz⟩ := this
      refine ⟨z, ?_⟩
      simp only [χ, hz]; field_simp; ring
  · intro i z
    obtain ⟨⟨a, b⟩, c, d⟩ := hβB z
    have hB := hβB z
    fin_cases i
    · have h : (∃ v ∈ Icc (0 : ℝ) 1, brickLoop v = β z) ↔ z ∈ hexArc 0 := by
        have := key 0 (by norm_num) z
        rwa [show ((0 : ℕ) : ℝ) = 0 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num] at this
      change _ ↔ z ∈ hexArc 0
      rw [← h, ← brick_right_iff hB]
      simp only [Tile, tileNbr, mem_ofPred_eq, hre, him]
      push_cast
      constructor
      · intro h; linarith [h.1]
      · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have h : (∃ v ∈ Icc (1 : ℝ) 2, brickLoop v = β z) ↔ z ∈ hexArc 1 := by
        have := key 1 (by norm_num) z
        rwa [show ((1 : ℕ) : ℝ) = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at this
      change _ ↔ z ∈ hexArc 1
      rw [← h, ← brick_topRight_iff hB]
      simp only [Tile, tileNbr, mem_ofPred_eq, hre, him]
      push_cast
      constructor
      · intro h; exact ⟨by linarith [h.2.2.1], by linarith [h.1]⟩
      · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]
    · have h : (∃ v ∈ Icc (2 : ℝ) 3, brickLoop v = β z) ↔ z ∈ hexArc 2 := by
        have := key 2 (by norm_num) z
        rwa [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num] at this
      change _ ↔ z ∈ hexArc 2
      rw [← h, ← brick_topLeft_iff hB]
      simp only [Tile, tileNbr, mem_ofPred_eq, hre, him]
      push_cast
      constructor
      · intro h; exact ⟨by linarith [h.2.2.1], by linarith [h.2.1]⟩
      · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]
    · have h : (∃ v ∈ Icc (3 : ℝ) 4, brickLoop v = β z) ↔ z ∈ hexArc 3 := by
        have := key 3 (by norm_num) z
        rwa [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num] at this
      change _ ↔ z ∈ hexArc 3
      rw [← h, ← brick_left_iff hB]
      simp only [Tile, tileNbr, mem_ofPred_eq, hre, him]
      push_cast
      constructor
      · intro h; linarith [h.2.1]
      · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · have h : (∃ v ∈ Icc (4 : ℝ) 5, brickLoop v = β z) ↔ z ∈ hexArc 4 := by
        have := key 4 (by norm_num) z
        rwa [show ((4 : ℕ) : ℝ) = 4 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num] at this
      change _ ↔ z ∈ hexArc 4
      rw [← h, ← brick_bottomLeft_iff hB]
      simp only [Tile, tileNbr, mem_ofPred_eq, hre, him]
      push_cast
      constructor
      · intro h; exact ⟨by linarith [h.2.2.2], by linarith [h.2.1]⟩
      · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]
    · have h : (∃ v ∈ Icc (5 : ℝ) 6, brickLoop v = β z) ↔ z ∈ hexArc 5 := by
        have := key 5 (by norm_num) z
        rwa [show ((5 : ℕ) : ℝ) = 5 by norm_num, show (5 : ℝ) + 1 = 6 by norm_num] at this
      change _ ↔ z ∈ hexArc 5
      rw [← h, ← brick_bottomRight_iff hB]
      simp only [Tile, tileNbr, mem_ofPred_eq, hre, him]
      push_cast
      constructor
      · intro h; exact ⟨by linarith [h.2.2.2], by linarith [h.1]⟩
      · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]

theorem isCompact_tile (hδ : 0 < δ) (p : ℤ × ℤ) : IsCompact (Tile δ p) := by
  obtain ⟨χ, h1, -, h3, -⟩ := exists_tileMap hδ p
  rw [← h3]; exact isCompact_range h1

/-- A tile is the closure of its interior. -/
theorem tile_subset_closure (hδ : 0 < δ) (p : ℤ × ℤ) : Tile δ p ⊆ closure (tileInt δ p) := by
  intro z hz
  let c : ℂ := ⟨δ * ((2 * p.1 + p.2 : ℤ) + 1), δ * (p.2 + 1 / 2)⟩
  have c1 : c.re / δ = ((2 * p.1 + p.2 : ℤ) : ℝ) + 1 := by simp only [c]; field_simp
  have c2 : c.im / δ = (p.2 : ℝ) + 1 / 2 := by simp only [c]; field_simp
  have hf : Continuous fun t : ℝ => z + (t : ℂ) * (c - z) := by fun_prop
  have h0 : Filter.Tendsto (fun t : ℝ => z + (t : ℂ) * (c - z)) (𝓝[>] 0) (𝓝 z) := by
    have := hf.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h0 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  obtain ⟨a, b, c', d⟩ := hz
  obtain ⟨t0, t1⟩ := ht
  have e1 : (z + (t : ℂ) * (c - z)).re / δ = z.re / δ + t * (c.re / δ - z.re / δ) := by
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]; ring
  have e2 : (z + (t : ℂ) * (c - z)).im / δ = z.im / δ + t * (c.im / δ - z.im / δ) := by
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]; ring
  have h1 : 0 < 1 - t := by linarith
  simp only [tileInt, mem_ofPred_eq, e1, e2, c1, c2]
  push_cast at a b c' d ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Two points of the unit circle are joined by an arc in it. -/
theorem arcJoined_circle {z w : Disk} (hz : ‖(z : ℂ)‖ = 1) (hw : ‖(w : ℂ)‖ = 1) :
    ArcJoined {z : Disk | ‖(z : ℂ)‖ = 1} z w := by
  obtain ⟨a, -, rfl⟩ := exists_circPt 0 hz
  obtain ⟨b, hb, rfl⟩ := exists_circPt a hw
  rcases hb.1.eq_or_lt with rfl | hab
  · exact ArcJoined.refl hz
  · have hs : Icc a b ⊆ Ico a (a + 1) := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
    exact IsArc.arcJoined (f := circPt) ⟨hab, continuous_circPt.continuousOn,
      (circPt_injOn a).mono hs, fun t _ => norm_circPt t⟩

/-- Two points on the sides of a tile are joined by an arc in the sides of the tile. -/
theorem arcJoined_tile (hδ : 0 < δ) (p : ℤ × ℤ) {z w : ℂ} (hz : z ∈ Tile δ p)
    (hz' : z ∈ tileEdges δ) (hw : w ∈ Tile δ p) (hw' : w ∈ tileEdges δ) :
    ArcJoined (Tile δ p ∩ tileEdges δ) z w := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_tileMap hδ p
  have key : ∀ z, χ z ∈ tileEdges δ ↔ ‖(z : ℂ)‖ = 1 := by
    intro z
    have hz : χ z ∈ Tile δ p := h3 ▸ ⟨z, rfl⟩
    rw [mem_tileEdges_iff hz]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := exists_mem_tileNbr hz h
      exact norm_of_mem_arcSet ((h4 i z).1 hi)
    · intro h h'
      have h5 : z ∈ arcSet ((0 : ℕ) / 6) ((6 : ℕ) / 6) := by
        have : z ∈ arcSet 0 (0 + 1) := by rw [arcSet_one]; exact h
        convert this using 2 <;> norm_num
      obtain ⟨j, -, hj, h6⟩ := (mem_arcSet_div_six (by norm_num)).1 h5
      exact tileNbr_ne _ _ (eq_of_mem_tileInt h' ((h4 ⟨j, hj⟩ z).2 h6))
  obtain ⟨z, rfl⟩ := h3 ▸ hz
  obtain ⟨w, rfl⟩ := h3 ▸ hw
  exact (arcJoined_circle ((key z).1 hz') ((key w).1 hw')).map h1.continuousOn h2.injOn
    fun u hu => ⟨h3 ▸ ⟨u, rfl⟩, (key u).2 hu⟩

/-- Every tile has a point on its sides. -/
theorem exists_mem_tileEdges (hδ : 0 < δ) (p : ℤ × ℤ) : ∃ z ∈ Tile δ p, z ∈ tileEdges δ := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_tileMap hδ p
  have h : circPt 0 ∈ hexArc ((0 : Fin 6) : ℕ) := ⟨0, by norm_num, rfl⟩
  exact ⟨χ (circPt 0), h3 ▸ ⟨_, rfl⟩, _, _, tileNbr_ne 0 p, (h4 0 _).2 h, h3 ▸ ⟨_, rfl⟩⟩

/-- **Paths in the sides of the tiles.** Let `σ` be a path in the plane, and let `z` and `w` be
points on the sides of tiles that contain the initial and the end point of `σ`. Then `z` and `w`
are joined by an arc in the sides of the tiles met by `σ`. -/
theorem exists_edgePath (hδ : 0 < δ) {σ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContinuousOn σ (Icc a b)) {p q : ℤ × ℤ} (hp : σ a ∈ Tile δ p) (hq : σ b ∈ Tile δ q)
    {z w : ℂ} (hz : z ∈ Tile δ p) (hz' : z ∈ tileEdges δ) (hw : w ∈ Tile δ q)
    (hw' : w ∈ tileEdges δ) :
    ArcJoined (tileEdges δ ∩ {y | ∃ r, y ∈ Tile δ r ∧ ∃ t ∈ Icc a b, σ t ∈ Tile δ r}) z w := by
  set Γ : Set ℂ := tileEdges δ ∩ {y | ∃ r, y ∈ Tile δ r ∧ ∃ t ∈ Icc a b, σ t ∈ Tile δ r} with hΓ
  have htile : ∀ r, (∃ t ∈ Icc a b, σ t ∈ Tile δ r) → Tile δ r ∩ tileEdges δ ⊆ Γ :=
    fun r hr y hy => ⟨hy.2, r, hy.1, hr⟩
  -- the parameters whose tiles are joined to `z`
  let good : ℝ → Prop := fun t => ∀ r, σ t ∈ Tile δ r → ∀ y ∈ Tile δ r, y ∈ tileEdges δ →
    ArcJoined Γ z y
  -- it is enough to look at one tile
  have one : ∀ t ∈ Icc a b, ∀ r, σ t ∈ Tile δ r → (∃ y ∈ Tile δ r, y ∈ tileEdges δ ∧
      ArcJoined Γ z y) → good t := by
    rintro t ht r hr ⟨y, hy, hy', hzy⟩ s hs x hx hx'
    have hzr : ∀ u ∈ Tile δ r, u ∈ tileEdges δ → ArcJoined Γ z u := fun u hu hu' =>
      hzy.trans ((arcJoined_tile hδ r hy hy' hu hu').mono (htile r ⟨t, ht, hr⟩))
    by_cases hrs : r = s
    · subst hrs; exact hzr x hx hx'
    · have h0 : σ t ∈ tileEdges δ := ⟨r, s, hrs, hr, hs⟩
      exact (hzr _ hr h0).trans ((arcJoined_tile hδ s hs h0 hx hx').mono (htile s ⟨t, ht, hs⟩))
  have hsp : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, ∀ r, σ s ∈ Tile δ r → σ t ∈ Tile δ r :=
    fun t ht => (hσ t ht).eventually (eventually_mem_tile δ (σ t))
  have hloc : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t, good t ↔ good s := by
    intro t ht
    filter_upwards [hsp t ht, self_mem_nhdsWithin] with s hs hsI
    obtain ⟨r, hr⟩ := exists_mem_tile δ (σ s)
    obtain ⟨y, hy, hy'⟩ := exists_mem_tileEdges hδ r
    exact ⟨fun h => one s hsI r hr ⟨y, hy, hy', h r (hs r hr) y hy hy'⟩,
      fun h => one t ht r (hs r hr) ⟨y, hy, hy', h r hr y hy hy'⟩⟩
  have h0 : good a := one a ⟨le_rfl, hab⟩ p hp
    ⟨z, hz, hz', .refl (htile p ⟨a, ⟨le_rfl, hab⟩, hp⟩ ⟨hz, hz'⟩)⟩
  have h1 := (isPreconnected_Icc (a := a) (b := b)).induction₂ (fun s t => good s ↔ good t)
    hloc (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  exact h1.1 h0 q hq w hw hw'

end TopComb.Surface
