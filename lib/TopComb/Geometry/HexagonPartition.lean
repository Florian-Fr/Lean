module

public import TopComb.Geometry.CountableClosedPartitions
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.GaugeRescale
import TopComb.FlatQuadrangles.Hull

/-!
# Partitions of three-dimensional space into hexagonal disks

* `TopComb.exists_isPartition_regularHexagon`: **`ℝ³` is a disjoint union of nonplanar hexagonal
  disks that are as close as desired to a given regular hexagon**. Each of the disks consists of six
  triangles with a common vertex `c`, and the vectors from `c` to the other six vertices differ by
  less than `ε` from the vertices of the regular hexagon.
* `TopComb.exists_isPartition_hexagon`: the same for hexagons with the vertices `±p`, `±q`,
  `±(p + q)`, where `p` and `q` are linearly independent.

The half-open cube `[0, 1)³` is a disjoint union of disks `H_t`, `0 ≤ t < 1`. With a parameter
`0 < u < 1` and `s = u + t (1 - u)`, the disk `H_t` (`TopComb.HexagonPartition.slice`) is the union
of the triangles that are spanned by `(t, t, t)` and two successive points of the closed polygon
`(s, 0, 0)`, `(s, s, 0)`, `(0, s, 0)`, `(0, s, s)`, `(0, 0, s)`, `(s, 0, s)`. A point of the cube
with smallest coordinate `m` and largest coordinate `M` is in `H_t` if and only if `m = c t` and
`M = (1 - c) s + c t` for some `c` in `[0, 1]`, and these equations determine `t`. The space is a
disjoint union of integer translates of the cube, and a linear map that sends the three basis
vectors close to alternate vertices of the regular hexagon gives the result.

## References

* J. B. Wilker, *Tiling `R³` with circles and disks*, Geom. Dedicata 32 (1989), 203–209.
-/

@[expose] public section

open Module Set
open scoped unitInterval

namespace TopComb

namespace HexagonPartition

/-! ### The disks in the cube -/

/-- The smallest coordinate of a point of `ℝ³`. -/
def low (p : Fin 3 → ℝ) : ℝ := min (p 0) (min (p 1) (p 2))

/-- The largest coordinate of a point of `ℝ³`. -/
def high (p : Fin 3 → ℝ) : ℝ := max (p 0) (max (p 1) (p 2))

/-- The set of all points whose smallest and largest coordinates are `c t` and `(1 - c) s + c t` for
some `c` in `[0, 1]`. -/
def slice (s t : ℝ) : Set (Fin 3 → ℝ) :=
  {p | ∃ c ∈ Icc (0 : ℝ) 1, low p = c * t ∧ high p = (1 - c) * s + c * t}

/-- The vertices of the boundary polygon of `slice s t`. -/
def vertex (s : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![s, 0, 0], ![s, s, 0], ![0, s, 0], ![0, s, s], ![0, 0, s], ![s, 0, s]]

private theorem exists_of_order {s t c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) {x y z : ℝ} (hxy : y ≤ x)
    (hyz : z ≤ y) (hz : z = c * t) (hx : x = (1 - c) * s + c * t) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α * s + β * s + γ * t = x ∧
      β * s + γ * t = y ∧ γ * t = z := by
  refine ⟨(x - y) / s, (y - z) / s, c, div_nonneg (by linarith) hs.le,
    div_nonneg (by linarith) hs.le, hc, ?_, ?_, ?_, hz.symm⟩
  · field_simp
    linear_combination hx - hz
  · field_simp
    linear_combination -hz
  · field_simp
    linear_combination -hz

/-- `slice s t` is the union of six triangles with the common vertex `(t, t, t)`. -/
theorem slice_eq_iUnion {s t : ℝ} (hs : 0 < s) :
    slice s t = ⋃ i, convexHull ℝ {vertex s i, vertex s (i + 1), fun _ => t} := by
  ext p
  simp only [mem_iUnion, FlatQuadrangles.mem_convexHull_triple]
  constructor
  · rintro ⟨c, ⟨hc, -⟩, hl, hh⟩
    simp only [low, high] at hl hh
    rcases le_total (p 0) (p 1) with h01 | h01 <;> rcases le_total (p 1) (p 2) with h12 | h12
    · simp only [h01, h12, h01.trans h12, min_eq_left, max_eq_right] at hl hh
      obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_of_order hs hc h12 h01 hl hh
      refine ⟨3, β, α, γ, h2, h1, h3, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp [vertex] <;> linarith
    · rcases le_total (p 0) (p 2) with h02 | h02 <;>
        simp only [h01, h12, h02, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hl hh
      · obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_of_order hs hc h12 h02 hl hh
        refine ⟨2, α, β, γ, h1, h2, h3, h4, ?_⟩
        ext i
        fin_cases i <;> simp [vertex] <;> linarith
      · obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_of_order hs hc h01 h02 hl hh
        refine ⟨1, β, α, γ, h2, h1, h3, by linarith, ?_⟩
        ext i
        fin_cases i <;> simp [vertex] <;> linarith
    · rcases le_total (p 0) (p 2) with h02 | h02 <;>
        simp only [h01, h12, h02, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hl hh
      · obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_of_order hs hc h02 h01 hl hh
        refine ⟨4, α, β, γ, h1, h2, h3, h4, ?_⟩
        ext i
        fin_cases i <;> simp [vertex] <;> linarith
      · obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_of_order hs hc h02 h12 hl hh
        refine ⟨5, β, α, γ, h2, h1, h3, by linarith, ?_⟩
        ext i
        fin_cases i <;> simp [vertex] <;> linarith
    · simp only [h12, h12.trans h01, h01, min_eq_right, max_eq_left] at hl hh
      obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_of_order hs hc h01 h12 hl hh
      refine ⟨0, α, β, γ, h1, h2, h3, h4, ?_⟩
      ext i
      fin_cases i <;> simp [vertex] <;> linarith
  · rintro ⟨i, α, β, γ, h1, h2, h3, h4, hp⟩
    have ha := mul_nonneg h1 hs.le
    have hb := mul_nonneg h2 hs.le
    have hc : (1 - γ) * s = α * s + β * s := by rw [← h4]; ring
    have e0 := congrFun hp 0
    have e1 := congrFun hp 1
    have e2 := congrFun hp 2
    refine ⟨γ, ⟨h3, by linarith⟩, ?_, ?_⟩ <;> fin_cases i <;> simp [vertex] at e0 e1 e2 <;>
      simp only [low, high, min_def, max_def, hc] <;> split_ifs <;> linarith

/-! ### The disks partition the cube -/

theorem low_le (p : Fin 3 → ℝ) (i : Fin 3) : low p ≤ p i := by
  fin_cases i <;> simp [low]

theorem le_high (p : Fin 3 → ℝ) (i : Fin 3) : p i ≤ high p := by
  fin_cases i <;> simp [high]

theorem le_low {p : Fin 3 → ℝ} {a : ℝ} (h : ∀ i, a ≤ p i) : a ≤ low p :=
  le_min (h 0) (le_min (h 1) (h 2))

theorem high_lt {p : Fin 3 → ℝ} {a : ℝ} (h : ∀ i, p i < a) : high p < a :=
  max_lt (h 0) (max_lt (h 1) (h 2))

/-- The size `s = u + t (1 - u)` of the boundary polygon of the disk with the parameter `t`. -/
def size (u t : ℝ) : ℝ := u + t * (1 - u)

variable {u t t' : ℝ}

theorem size_pos (hu : u ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) : 0 < size u t :=
  add_pos_of_pos_of_nonneg hu.1 (mul_nonneg ht (by linarith [hu.2]))

theorem size_lt_one (hu : u ∈ Ioo (0 : ℝ) 1) (ht : t < 1) : size u t < 1 := by
  have := mul_pos (sub_pos.2 ht) (sub_pos.2 hu.2)
  rw [size]
  linarith

/-- The disks are contained in the half-open cube. -/
theorem slice_subset (hu : u ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : p ∈ slice (size u t) t) (i : Fin 3) : p i ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨c, ⟨hc0, hc1⟩, hl, hh⟩ := hp
  refine ⟨(hl ▸ mul_nonneg hc0 ht.1).trans (low_le p i), (le_high p i).trans_lt ?_⟩
  have h1 := size_lt_one hu ht.2
  have h2 := size_pos hu ht.1
  rw [hh]
  rcases hc0.eq_or_lt with rfl | hc
  · linarith
  · nlinarith [ht.2]

/-- Different disks are disjoint. -/
theorem slice_le (hu : u ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) {p : Fin 3 → ℝ}
    (hp : p ∈ slice (size u t) t) (hp' : p ∈ slice (size u t') t') : t' ≤ t := by
  obtain ⟨c, ⟨hc0, hc1⟩, hl, hh⟩ := hp
  obtain ⟨c', ⟨hc0', hc1'⟩, hl', hh'⟩ := hp'
  by_contra! h
  have h1 : c * t = c' * t' := hl.symm.trans hl'
  have h2 : (1 - c) * size u t = (1 - c') * size u t' := by linarith
  have h3 : size u t < size u t' := by
    have := mul_pos (sub_pos.2 h) (sub_pos.2 hu.2)
    rw [size, size]
    linarith
  have h4 : c' ≤ c := by
    by_contra! h4
    nlinarith
  have h5 := size_pos hu ht
  have h6 : (1 - c) * size u t ≤ (1 - c') * size u t := by gcongr
  rcases hc1'.eq_or_lt with rfl | hc
  · obtain rfl : c = 1 := le_antisymm hc1 h4
    linarith
  · have := mul_lt_mul_of_pos_left h3 (sub_pos.2 hc)
    linarith

/-- Every point of the half-open cube is in one of the disks. -/
theorem exists_mem_slice (hu : u ∈ Ioo (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1) : ∃ t ∈ Ico (0 : ℝ) 1, p ∈ slice (size u t) t := by
  have h0 : 0 ≤ low p := le_low fun i => (hp i).1
  have h1 : high p < 1 := high_lt fun i => (hp i).2
  have h01 : low p ≤ high p := (low_le p 0).trans (le_high p 0)
  have hu1 : 0 < 1 - u := sub_pos.2 hu.2
  rcases h0.eq_or_lt with h0 | h0
  · rcases le_total (high p) u with h | h
    · refine ⟨0, by simp, 1 - high p / u, ⟨?_, ?_⟩, by simp [← h0], ?_⟩
      · exact sub_nonneg.2 ((div_le_one hu.1).2 h)
      · linarith [div_nonneg (h0.symm ▸ h01) hu.1.le]
      · have := hu.1.ne'
        simp only [size]
        field_simp
        ring
    · refine ⟨(high p - u) / (1 - u), ⟨div_nonneg (by linarith) hu1.le,
        (div_lt_one hu1).2 (by linarith)⟩, 0, by simp, by simp [← h0], ?_⟩
      simp only [size]
      field_simp
      ring
  · obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc (h01.trans h1.le)
      (f := fun t => (t - low p) * size u t - (high p - low p) * t)
      (by unfold size; fun_prop) (show (0 : ℝ) ∈ _ by
        constructor
        · nlinarith
        · simp only [size]
          linarith)
    have ht' : t ≠ 1 := by
      rintro rfl
      simp only [size] at ht
      linarith
    have htp : 0 < t := h0.trans_le ht0
    refine ⟨t, ⟨htp.le, lt_of_le_of_ne ht1 ht'⟩, low p / t, ⟨by positivity,
      (div_le_one htp).2 ht0⟩, by field_simp, ?_⟩
    field_simp
    linarith

/-! ### The disks are homeomorphic to a square -/

/-- The convex hexagon `max (|a|, |b|, |a - b|) ≤ 1` in the plane. -/
def planeHexagon : Set (ℝ × ℝ) := {q | |q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ |q.1 - q.2| ≤ 1}

/-- Compact convex sets with nonempty interior in the plane are disks. -/
theorem isDisk_of_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hne : (interior K).Nonempty) : IsDisk K := by
  have hQ : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_eq
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
    (by rw [interior_prod_eq, interior_Icc]; exact (nonempty_Ioo.2 one_pos).prod
          (nonempty_Ioo.2 one_pos))
    (NormedSpace.isVonNBounded_of_isBounded ℝ hQ.isBounded) hK hne
    (NormedSpace.isVonNBounded_of_isBounded ℝ hKc.isBounded)
  rw [hQ.isClosed.closure_eq, hKc.isClosed.closure_eq] at he
  exact ⟨(Homeomorph.Set.prod _ _).symm.trans ((e.image _).trans (Homeomorph.setCongr he))⟩

theorem isDisk_planeHexagon : IsDisk planeHexagon := by
  have h1 : Continuous fun q : ℝ × ℝ => |q.1| := by fun_prop
  have h2 : Continuous fun q : ℝ × ℝ => |q.2| := by fun_prop
  have h3 : Continuous fun q : ℝ × ℝ => |q.1 - q.2| := by fun_prop
  have hcl : IsClosed planeHexagon := (isClosed_le h1 continuous_const).inter
    ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))
  refine isDisk_of_convex ?_ (Metric.isCompact_of_isClosed_isBounded hcl
    (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1) |>.subset fun q hq => ?_)) ?_
  · rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
    simp only [abs_le] at hx1 hx2 hx3 hy1 hy2 hy3
    simp only [planeHexagon, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      Prod.snd_add, Prod.smul_snd, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hq.1 hq.2.1
  · refine ⟨0, mem_interior.2 ⟨{q | |q.1| < 1 ∧ |q.2| < 1 ∧ |q.1 - q.2| < 1},
      fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, ?_, by simp⟩⟩
    exact (isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const))

/-- The point of a disk over a point of the plane hexagon. -/
def lift (s t : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ := fun i =>
  s * (![q.1, q.2, 0] i - low ![q.1, q.2, 0]) +
    (1 - (high ![q.1, q.2, 0] - low ![q.1, q.2, 0])) * t

theorem continuous_low : Continuous low := by unfold low; fun_prop

theorem continuous_high : Continuous high := by unfold high; fun_prop

theorem low_affine {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p : Fin 3 → ℝ) :
    low (fun i => a * p i + b) = a * low p + b := by
  simp only [low, mul_min_of_nonneg _ _ ha, min_add_add_right]

theorem high_affine {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p : Fin 3 → ℝ) :
    high (fun i => a * p i + b) = a * high p + b := by
  simp only [high, mul_max_of_nonneg _ _ ha, max_add_add_right]

theorem isDisk_slice {s t : ℝ} (hs : 0 < s) : IsDisk (slice s t) := by
  obtain ⟨e⟩ := isDisk_planeHexagon
  have hcont : Continuous fun q : ℝ × ℝ => (![q.1, q.2, 0] : Fin 3 → ℝ) :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  have hl : ∀ q, lift s t q = fun i => s * ![q.1, q.2, 0] i +
      (-(s * low ![q.1, q.2, 0]) + (1 - (high ![q.1, q.2, 0] - low ![q.1, q.2, 0])) * t) :=
    fun q => funext fun i => by simp only [lift]; ring
  have hK : ∀ q : ℝ × ℝ, q ∈ planeHexagon ↔
      high ![q.1, q.2, 0] - low ![q.1, q.2, 0] ≤ 1 := fun q => by
    simp only [planeHexagon, mem_ofPred_eq, high, low, abs_le, Matrix.cons_val]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      simp only [min_def, max_def]
      split_ifs <;> linarith
    · intro h
      have h1 := le_max_left q.1 (max q.2 0)
      have h2 := (le_max_left q.2 0).trans (le_max_right q.1 (max q.2 0))
      have h3 := (le_max_right q.2 0).trans (le_max_right q.1 (max q.2 0))
      have h4 := min_le_left q.1 (min q.2 0)
      have h5 := (min_le_right q.1 (min q.2 0)).trans (min_le_left q.2 0)
      have h6 := (min_le_right q.1 (min q.2 0)).trans (min_le_right q.2 0)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hpos : ∀ p : Fin 3 → ℝ, low p ≤ high p := fun p => (low_le p 0).trans (le_high p 0)
  have hw : ∀ p : Fin 3 → ℝ, (![(p 0 - p 2) / s, (p 1 - p 2) / s, 0] : Fin 3 → ℝ) =
      fun i => s⁻¹ * p i + -(s⁻¹ * p 2) := fun p => by
    ext i
    fin_cases i <;> simp <;> ring
  have hsi : 0 ≤ s⁻¹ := (inv_pos.2 hs).le
  refine ⟨e.trans
    { toFun := fun q => ⟨lift s t q, 1 - (high ![q.1.1, q.1.2, 0] - low ![q.1.1, q.1.2, 0]),
        ⟨sub_nonneg.2 ((hK _).1 q.2), by linarith [hpos ![q.1.1, q.1.2, 0]]⟩, by
          rw [hl, low_affine hs.le]; ring, by rw [hl, high_affine hs.le]; ring⟩
      invFun := fun p => ⟨((p.1 0 - p.1 2) / s, (p.1 1 - p.1 2) / s), ?_⟩
      left_inv := fun q => ?_
      right_inv := fun p => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · obtain ⟨p, c, ⟨hc, -⟩, h1, h2⟩ := p
    rw [hK, hw, low_affine hsi, high_affine hsi]
    have : s⁻¹ * (high p - low p) = 1 - c := by
      rw [h1, h2]
      field_simp
      ring
    linarith
  · refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [lift, Matrix.cons_val] <;> field_simp <;>
      ring
  · obtain ⟨p, c, ⟨hc, -⟩, h1, h2⟩ := p
    refine Subtype.ext (funext fun i => ?_)
    simp only [hl]
    rw [hw, low_affine hsi, high_affine hsi, h1, h2]
    field_simp
    ring
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 := continuous_low.comp hcont
    have h2 := continuous_high.comp hcont
    have h3 := (continuous_apply i).comp hcont
    exact (((continuous_const.mul (h3.sub h1)).add
      ((continuous_const.sub (h2.sub h1)).mul continuous_const))).comp continuous_subtype_val
  · have h (i : Fin 3) : Continuous fun p : slice s t => p.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((((h 0).sub (h 2)).div_const s).prodMk
      (((h 1).sub (h 2)).div_const s)).subtype_mk _

/-- The disks are not contained in a plane, also after a linear isomorphism and a translation. -/
theorem not_coplanar_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : (Fin 3 → ℝ) ≃ₗ[ℝ] E) (z : Fin 3 → ℝ) {s t : ℝ}
    (hs : 0 < s) : ¬ Coplanar ℝ ((fun p => A (z + p)) '' slice s t) := by
  intro h
  rw [coplanar_iff_finrank_le_two] at h
  have hv : ∀ i, A (z + vertex s i) ∈ (fun p => A (z + p)) '' slice s t := fun i => by
    refine mem_image_of_mem _ ?_
    rw [slice_eq_iUnion hs]
    exact mem_iUnion.2 ⟨i, subset_convexHull ℝ _ (by simp)⟩
  have hd : ∀ i j, A (vertex s i - vertex s j) ∈
      vectorSpan ℝ ((fun p => A (z + p)) '' slice s t) := fun i j => by
    have := vsub_mem_vectorSpan ℝ (hv i) (hv j)
    rwa [vsub_eq_sub, ← map_sub, add_sub_add_left_eq_sub] at this
  have hb : ∀ i, A (Pi.single i 1) ∈ vectorSpan ℝ ((fun p => A (z + p)) '' slice s t) := by
    have key : ∀ i j k, vertex s i - vertex s j = s • Pi.single k 1 →
        A (Pi.single k 1) ∈ vectorSpan ℝ ((fun p => A (z + p)) '' slice s t) :=
      fun i j k h => by
        have h1 := Submodule.smul_mem _ s⁻¹ (hd i j)
        rwa [h, map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h1
    refine Fin.forall_fin_succ.2 ⟨key 1 2 0 ?_, Fin.forall_fin_two.2 ⟨key 1 0 1 ?_, key 5 0 2 ?_⟩⟩
    all_goals
      ext i
      fin_cases i <;> simp [vertex]
  have htop : vectorSpan ℝ ((fun p => A (z + p)) '' slice s t) = ⊤ := by
    refine (Submodule.eq_top_iff'.2 fun x => ?_)
    obtain ⟨p, rfl⟩ := A.surjective x
    rw [← (Pi.basisFun ℝ (Fin 3)).sum_repr p, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul, Pi.basisFun_apply]
      exact Submodule.smul_mem _ _ (hb i)
  rw [htop, finrank_top, ← A.finrank_eq, finrank_fin_fun] at h
  omega

/-! ### Partitions of the space -/

/-- The vertices `p`, `p + q`, `q`, `-p`, `-(p + q)`, `-q` of an affinely regular hexagon. -/
def hexagon {E : Type*} [AddCommGroup E] (p q : E) : Fin 6 → E :=
  ![p, p + q, q, -p, -(p + q), -q]

theorem norm_hexagon_le {E : Type*} [SeminormedAddCommGroup E] (p q : E) (i : Fin 6) :
    ‖hexagon p q i‖ ≤ ‖p‖ + ‖q‖ := by
  have hp := norm_nonneg p
  have hq := norm_nonneg q
  have hpq := norm_add_le p q
  fin_cases i <;> simp only [hexagon, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    norm_neg] <;> linarith

end HexagonPartition

open HexagonPartition

/-- `ℝ³` is a disjoint union of nonplanar hexagonal disks that are close to a given affinely regular
hexagon with the vertices `p`, `p + q`, `q`, `-p`, `-(p + q)`, `-q`: each of the disks is the union
of six triangles with a common vertex `c`, and the vectors from `c` to the other six vertices differ
by less than `ε` from the vertices of the hexagon. -/
theorem exists_isPartition_hexagon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 3) {p q : E} (hpq : LinearIndependent ℝ ![p, q]) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒟 : Set (Set E), Setoid.IsPartition 𝒟 ∧ ∀ D ∈ 𝒟, IsDisk D ∧ ¬ Coplanar ℝ D ∧
      ∃ (c : E) (v : Fin 6 → E), D = ⋃ i, convexHull ℝ {v i, v (i + 1), c} ∧
        ∀ i, dist (v i) (c + hexagon p q i) < ε := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨n, hn⟩ := exists_linearIndependent_snoc_of_lt_rank hpq
    (by rw [← finrank_eq_rank, hE]; norm_num)
  -- the parameters
  obtain ⟨η, ⟨hη0, hη1⟩, hη⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, η * (‖p‖ + ‖q‖) < ε / 2 := by
    have hM : 0 ≤ ‖p‖ + ‖q‖ := by positivity
    refine ⟨ε / (2 * (‖p‖ + ‖q‖ + 1) + ε), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε hε]
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 * δ * ‖n‖ < ε / 2 := by
    refine ⟨ε / (6 * (‖n‖ + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg n]
  have hu : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the images of the basis vectors
  let w : Fin 3 → E := ![p + δ • n, q + δ • n, -(p + q) + δ • n]
  have hw : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff] at hn ⊢
    intro g hg
    have h1 := hn ![g 0 - g 2, g 1 - g 2, δ * (g 0 + g 1 + g 2)] (by
      rw [← hg]
      simp [Fin.sum_univ_succ, w, Fin.snoc]
      module)
    have h2 := h1 0
    have h3 := h1 1
    have h4 := h1 2
    simp only [Matrix.cons_val, mul_eq_zero, hδ0.ne', false_or] at h2 h3 h4
    exact Fin.forall_fin_succ.2 ⟨by linarith, Fin.forall_fin_two.2 ⟨by
      simp only [Fin.succ_zero_eq_one]; linarith, by
      simp only [Fin.succ_one_eq_two]; linarith⟩⟩
  let b : Basis (Fin 3) ℝ E := basisOfLinearIndependentOfCardEqFinrank hw (by simp [hE])
  let A : (Fin 3 → ℝ) ≃ₗ[ℝ] E := b.equivFun.symm
  have hA : ∀ x, A x = x 0 • (p + δ • n) + x 1 • (q + δ • n) + x 2 • (-(p + q) + δ • n) :=
    fun x => by
      simp [A, b, Basis.equivFun_symm_apply, Fin.sum_univ_succ, w, add_assoc]
  -- the family of disks
  let T : (Fin 3 → ℤ) → ℝ → Set E := fun z t =>
    (fun x => A ((fun i => (z i : ℝ)) + x)) '' slice (size (1 - η) t) t
  have hmem : ∀ z t x, A x ∈ T z t ↔ (fun i => x i - z i) ∈ slice (size (1 - η) t) t :=
    fun z t x => by
      constructor
      · rintro ⟨y, hy, hyx⟩
        have h1 := A.injective hyx
        rw [← h1]
        simpa using hy
      · exact fun h => ⟨_, h, congrArg A (by ext i; simp)⟩
  have hTdisk : ∀ z, ∀ t ∈ Ico (0 : ℝ) 1, IsDisk (T z t) := fun z t ht => by
    obtain ⟨e⟩ := isDisk_slice (t := t) (size_pos hu ht.1)
    exact ⟨e.trans (((Homeomorph.addLeft fun i => (z i : ℝ)).trans
      A.toContinuousLinearEquiv.toHomeomorph).image _)⟩
  refine ⟨{D | ∃ z, ∃ t ∈ Ico (0 : ℝ) 1, T z t = D}, ⟨?_, fun x => ?_⟩, ?_⟩
  · rintro ⟨z, t, ht, h⟩
    obtain ⟨e⟩ := hTdisk z t ht
    exact (h ▸ (e 0).2 : ((e 0 : T z t) : E) ∈ (∅ : Set E))
  · obtain ⟨y, rfl⟩ := A.surjective x
    obtain ⟨t, ht, hyt⟩ := exists_mem_slice hu (p := fun i => y i - ⌊y i⌋) fun i =>
      ⟨Int.fract_nonneg (y i), Int.fract_lt_one (y i)⟩
    refine ⟨T (fun i => ⌊y i⌋) t, ⟨⟨_, t, ht, rfl⟩, (hmem _ _ _).2 hyt⟩, ?_⟩
    rintro _ ⟨⟨z, t', ht', rfl⟩, hy⟩
    rw [hmem] at hy
    obtain rfl : (fun i => ⌊y i⌋) = z := funext fun i => by
      have := slice_subset hu ht' hy i
      exact Int.floor_eq_iff.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [le_antisymm (slice_le hu ht.1 hyt hy) (slice_le hu ht'.1 hy hyt)]
  · rintro _ ⟨z, t, ht, rfl⟩
    have hs := size_pos hu ht.1
    refine ⟨hTdisk z t ht, not_coplanar_image A _ hs, A ((fun i => (z i : ℝ)) + fun _ => t),
      fun i => A ((fun i => (z i : ℝ)) + vertex (size (1 - η) t) i), ?_, fun i => ?_⟩
    · let f : (Fin 3 → ℝ) →ᵃ[ℝ] E := (A : (Fin 3 → ℝ) →ₗ[ℝ] E).toAffineMap.comp
        (AffineEquiv.constVAdd ℝ (Fin 3 → ℝ) fun i => (z i : ℝ)).toAffineMap
      have hf : ⇑f = fun x => A ((fun i => (z i : ℝ)) + x) := rfl
      change (fun x => A ((fun i => (z i : ℝ)) + x)) '' _ = _
      rw [slice_eq_iUnion hs, ← hf, image_iUnion]
      refine iUnion_congr fun i => ?_
      rw [f.image_convexHull, image_insert_eq, image_pair]
      rfl
    · have h1 : ∃ k : ℝ, k ∈ Icc (1 : ℝ) 2 ∧ A (vertex (size (1 - η) t) i) =
          size (1 - η) t • hexagon p q i + (size (1 - η) t * k * δ) • n := by
        have h2 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
        have h3 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
        fin_cases i
        · exact ⟨1, h2, by rw [hA]; simp [vertex, hexagon]; module⟩
        · exact ⟨2, h3, by rw [hA]; simp [vertex, hexagon]; module⟩
        · exact ⟨1, h2, by rw [hA]; simp [vertex, hexagon]; module⟩
        · exact ⟨2, h3, by rw [hA]; simp [vertex, hexagon]; module⟩
        · exact ⟨1, h2, by rw [hA]; simp [vertex, hexagon]; module⟩
        · exact ⟨2, h3, by rw [hA]; simp [vertex, hexagon]; module⟩
      obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := h1
      have h2 : A (fun _ => t) = (3 * t * δ) • n := by
        rw [hA]
        module
      have hsv : size (1 - η) t = 1 - η * (1 - t) := by rw [size]; ring
      have hs1 := size_lt_one hu ht.2
      have h3 : A ((fun i => (z i : ℝ)) + vertex (size (1 - η) t) i) -
          (A ((fun i => (z i : ℝ)) + fun _ => t) + hexagon p q i) =
          (-(η * (1 - t))) • hexagon p q i + ((size (1 - η) t * k - 3 * t) * δ) • n := by
        rw [map_add, map_add, hk, h2, hsv]
        module
      have h4 : |size (1 - η) t * k - 3 * t| ≤ 3 := by
        rw [abs_le]
        constructor <;> nlinarith [ht.1, ht.2]
      have h5 : ‖(-(η * (1 - t))) • hexagon p q i‖ ≤ η * (‖p‖ + ‖q‖) := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg
          (mul_nonneg hη0.le (sub_nonneg.2 ht.2.le))]
        exact mul_le_mul (mul_le_of_le_one_right hη0.le (by linarith [ht.1]))
          (norm_hexagon_le p q i) (norm_nonneg _) hη0.le
      have h6 : ‖((size (1 - η) t * k - 3 * t) * δ) • n‖ ≤ 3 * δ * ‖n‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
        gcongr
      rw [dist_eq_norm, h3]
      linarith [norm_add_le ((-(η * (1 - t))) • hexagon p q i)
        (((size (1 - η) t * k - 3 * t) * δ) • n)]

/-- **Three-dimensional space is a disjoint union of nonplanar hexagonal disks that are as close as
desired to a regular hexagon** (J. B. Wilker, *Tiling `R³` with circles and disks*, Geom. Dedicata
32 (1989), 203–209, Theorem 2). The regular hexagon has the vertices
`r (cos (k π / 3) a + sin (k π / 3) b)`, where `a` and `b` are orthogonal unit vectors. For every
`ε > 0` there is a partition of `ℝ³` into sets `D` that are homeomorphic to `[0, 1]²`, are not
contained in a plane, and are the union of six triangles with a common vertex `c`, such that the
vectors from `c` to the other six vertices differ by less than `ε` from the vertices of the regular
hexagon. -/
theorem exists_isPartition_regularHexagon {a b : EuclideanSpace ℝ (Fin 3)}
    (hab : Orthonormal ℝ ![a, b]) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒟 : Set (Set (EuclideanSpace ℝ (Fin 3))), Setoid.IsPartition 𝒟 ∧
      ∀ D ∈ 𝒟, IsDisk D ∧ ¬ Coplanar ℝ D ∧
        ∃ (c : EuclideanSpace ℝ (Fin 3)) (v : Fin 6 → EuclideanSpace ℝ (Fin 3)),
          D = ⋃ i, convexHull ℝ {v i, v (i + 1), c} ∧
          ∀ k : Fin 6, dist (v k) (c + r • (Real.cos (k * (Real.pi / 3)) • a +
            Real.sin (k * (Real.pi / 3)) • b)) < ε := by
  have hli : LinearIndependent ℝ ![r • a, (-(r / 2)) • a + (r * (√3 / 2)) • b] := by
    have h1 := hab.linearIndependent
    rw [LinearIndependent.pair_iff] at h1 ⊢
    intro x y hxy
    obtain ⟨h2, h3⟩ := h1 (x * r - y * (r / 2)) (y * (r * (√3 / 2))) (by
      rw [← hxy]
      module)
    have hy : y = 0 := by simpa [hr.ne'] using h3
    subst hy
    simpa [hr.ne'] using h2
  obtain ⟨𝒟, h𝒟, h⟩ := exists_isPartition_hexagon (by simp) hli hε
  refine ⟨𝒟, h𝒟, fun D hD => ?_⟩
  obtain ⟨h1, h2, c, v, h3, h4⟩ := h D hD
  refine ⟨h1, h2, c, v, h3, fun k => ?_⟩
  convert h4 k using 3
  have e2 : (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
  have e3 : (3 : ℝ) * (Real.pi / 3) = Real.pi := by ring
  have e4 : (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
  have e5 : (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 := by ring
  fin_cases k <;> simp [hexagon, e2, e3, e4, e5, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_two_pi_sub, Real.sin_two_pi_sub] <;> module

end TopComb
