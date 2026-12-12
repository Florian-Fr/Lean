module

public import TopComb.Index.BoxCone
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section

/-!
# Circular colorings and cones

An `r`-circular coloring of a graph maps its vertices to the circle `ℝP¹ = ℝ/πℤ` of circumference
`π` so that adjacent vertices are at distance at least `π/r` (`TopComb.IsCircularColoring`); the
circular chromatic number is the infimum of the `r > 0` that admit one
(`TopComb.circularChromaticNumber`). These are Definitions 5.1 and 5.2 of arXiv:2106.14677.

* A proper coloring with `k` colors gives a `k`-circular coloring at equally spaced points
  (`isCircularColoring_of_coloring`), so `χ_c(G) ≤ χ(G)`
  (`circularChromaticNumber_le_of_colorable`).
* In an `r`-circular coloring of the cone `CG` (`TopComb.coneGraph`), with the apex at `0`, the
  other vertices lie in `[π/r, π − π/r]`, and cutting this interval into pieces of length `π/r`
  colors `G` with `⌊r⌋ − 1` colors (`colorable_of_isCircularColoring_cone`). Hence
  `χ_c(CG) = χ(G) + 1` (`circularChromaticNumber_cone_eq`), and an odd map `S^d → B₀(CG)` gives
  `χ_c(CG) ≥ d + 1` (`le_circularChromaticNumber_cone`), which is Theorem 8 of arXiv:2106.14677
  for `d = 2k`.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): Definitions 5.1 and 5.2,
Theorem 8 and Lemma 5.3.
-/

noncomputable section
open Real

namespace TopComb

variable {V : Type*}

/-- An `r`-circular coloring of `G` (Definition 5.1 of arXiv:2106.14677): a map to the circle
`ℝP¹ = ℝ/πℤ` of circumference `π` with adjacent vertices at distance at least `π/r`. -/
def IsCircularColoring (G : SimpleGraph V) (r : ℝ) (f : V → AddCircle π) : Prop :=
  ∀ v w, G.Adj v w → π / r ≤ dist (f v) (f w)

/-- The circular chromatic number `χ_c(G) = inf {r > 0 | G is r-circular colorable}`
(Definition 5.2 of arXiv:2106.14677). -/
def circularChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ f : V → AddCircle π, IsCircularColoring G r f}

namespace CircularColoring

/-- The distance from `x` to `0` in `ℝ/πℤ` is at most `|x − zπ|` for every integer `z`. -/
theorem norm_coe_le_abs_sub (x : ℝ) (z : ℤ) : ‖(x : AddCircle π)‖ ≤ |x - z * π| := by
  rw [AddCircle.norm_eq' π pi_pos]
  have e : x - z * π = π * (π⁻¹ * x - z) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ pi_ne_zero, one_mul, mul_comm (z : ℝ)]
  rw [e, abs_mul, abs_of_pos pi_pos]
  exact mul_le_mul_of_nonneg_left (round_le _ z) pi_pos.le

/-- If `a` is at distance at least `m` from every multiple of `N`, then `aπ/N` is at distance at
least `mπ/N` from `0` in `ℝ/πℤ`. -/
theorem le_norm_coe_int_mul {a : ℤ} {N m : ℕ} (hN : 0 < N)
    (h : ∀ t : ℤ, (m : ℤ) ≤ a - t * N ∨ a - t * N ≤ -m) :
    m * π / N ≤ ‖(((a : ℝ) * (π / N) : ℝ) : AddCircle π)‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [AddCircle.norm_eq' π pi_pos]
  have e : π⁻¹ * (a * (π / N)) = a / N := by field_simp
  rw [e]
  set t := round ((a : ℝ) / N)
  have key : (m : ℝ) ≤ |(a : ℝ) - t * N| := by
    rcases h t with h | h
    · have : ((m : ℤ) : ℝ) ≤ ((a - t * N : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      exact this.trans (le_abs_self _)
    · have : ((a - t * N : ℤ) : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      linarith [neg_le_abs ((a : ℝ) - t * N)]
  have e2 : (a : ℝ) / N - t = ((a : ℝ) - t * N) / N := by field_simp
  rw [e2, abs_div, abs_of_pos hN']
  calc m * π / N = π * (m / N) := by ring
    _ ≤ π * (|(a : ℝ) - t * N| / N) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right key hN'.le) pi_pos.le

theorem coe_sub_int_mul_pi (x : ℝ) (n : ℤ) : ((x - n * π : ℝ) : AddCircle π) = x := by
  rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    sub_zero]

/-- Points `X v ∈ [π/r, π − π/r]` with adjacent points at distance at least `π/r` give a coloring
with `⌊r⌋ − 1` colors: `v` gets the color `⌊X v · r/π⌋ − 1`. -/
theorem colorable_of_interval {G : SimpleGraph V} {r : ℝ} (hr : 0 < r) (X : V → ℝ)
    (hX : ∀ v, π / r ≤ X v ∧ X v ≤ π - π / r)
    (hadj : ∀ v w, G.Adj v w → π / r ≤ |X v - X w|) : G.Colorable (⌊r⌋₊ - 1) := by
  set u : V → ℝ := fun v => X v * r / π
  have hu (v : V) : 1 ≤ u v ∧ u v ≤ r - 1 := by
    obtain ⟨h1, h2⟩ := hX v
    constructor
    · rw [le_div_iff₀ pi_pos, one_mul]
      calc π = π / r * r := by field_simp
        _ ≤ X v * r := mul_le_mul_of_nonneg_right h1 hr.le
    · rw [div_le_iff₀ pi_pos]
      calc X v * r ≤ (π - π / r) * r := mul_le_mul_of_nonneg_right h2 hr.le
        _ = (r - 1) * π := by field_simp
  have huv (v w : V) (h : G.Adj v w) : 1 ≤ |u v - u w| := by
    have e : u v - u w = (X v - X w) * (r / π) := by simp only [u]; ring
    rw [e, abs_mul, abs_of_pos (div_pos hr pi_pos)]
    calc (1 : ℝ) = π / r * (r / π) := by field_simp
      _ ≤ |X v - X w| * (r / π) :=
        mul_le_mul_of_nonneg_right (hadj v w h) (div_pos hr pi_pos).le
  have hlo (v : V) : 1 ≤ ⌊u v⌋₊ := Nat.le_floor (by exact_mod_cast (hu v).1)
  have hhi (v : V) : ⌊u v⌋₊ + 1 ≤ ⌊r⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith [Nat.floor_le (zero_le_one.trans (hu v).1), (hu v).2]
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨⌊u v⌋₊ - 1, by have := hlo v; have := hhi v; omega⟩)
    fun {v w} h he => ?_⟩
  have he' : ⌊u v⌋₊ = ⌊u w⌋₊ := by
    have := congrArg Fin.val he
    simp only at this
    have := hlo v
    have := hlo w
    omega
  have h0v : 0 ≤ u v := zero_le_one.trans (hu v).1
  have h0w : 0 ≤ u w := zero_le_one.trans (hu w).1
  have a1 := Nat.floor_le h0v
  have a2 := Nat.lt_floor_add_one (u v)
  have a3 := Nat.floor_le h0w
  have a4 := Nat.lt_floor_add_one (u w)
  rw [he'] at a1 a2
  rcases le_abs'.mp (huv v w h) with h' | h' <;> linarith

end CircularColoring

open CircularColoring

/-- A proper coloring with `k` colors gives a `k`-circular coloring: color `i` goes to `iπ/k`. -/
theorem isCircularColoring_of_coloring {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    IsCircularColoring G k (fun v => (((c v : ℕ) : ℤ) * (π / k) : ℝ)) := by
  intro v w hvw
  have hk : 0 < k := (c v).pos
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have hne : (c v : ℕ) ≠ c w := fun h => c.valid hvw (Fin.ext h)
  have e : (((c v : ℕ) : ℤ) : ℝ) * (π / k) - (((c w : ℕ) : ℤ) : ℝ) * (π / k) =
      ((((c v : ℕ) : ℤ) - ((c w : ℕ) : ℤ) : ℤ) : ℝ) * (π / k) := by push_cast; ring
  rw [e]
  have h := le_norm_coe_int_mul (a := ((c v : ℕ) : ℤ) - ((c w : ℕ) : ℤ)) (m := 1) hk ?_
  · simpa using h
  · intro t
    have h1 := (c v).isLt
    have h2 := (c w).isLt
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have : t * (k : ℤ) ≤ -k := by nlinarith
      generalize t * (k : ℤ) = s at this ⊢
      omega
    · omega
    · have : (k : ℤ) ≤ t * k := by nlinarith
      generalize t * (k : ℤ) = s at this ⊢
      omega

/-- `χ_c(G) ≤ k` for a graph with a proper coloring by `k ≥ 1` colors. -/
theorem circularChromaticNumber_le_of_colorable {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k)
    (hk : 0 < k) : circularChromaticNumber G ≤ k := by
  obtain ⟨c⟩ := h
  exact csInf_le ⟨0, fun _ hr => hr.1.le⟩
    ⟨by exact_mod_cast hk, _, isCircularColoring_of_coloring c⟩

/-- A graph with an edge has no `r`-circular coloring for `r < 2`. -/
theorem two_le_of_isCircularColoring {G : SimpleGraph V} {r : ℝ} (hr : 0 < r)
    {f : V → AddCircle π} (hf : IsCircularColoring G r f) {v w : V} (h : G.Adj v w) : 2 ≤ r := by
  have h1 := hf v w h
  rw [dist_eq_norm] at h1
  have h2 := AddCircle.norm_le_half_period π (x := f v - f w) pi_ne_zero
  rw [abs_of_pos pi_pos] at h2
  exact (div_le_div_iff_of_pos_left pi_pos hr two_pos).mp (h1.trans h2)

/-- In an `r`-circular coloring of the cone `CG`, the vertices of `G` lie in `[π/r, π − π/r]`
measured from the apex, which colors `G` with `⌊r⌋ − 1` colors. -/
theorem colorable_of_isCircularColoring_cone {G : SimpleGraph V} {r : ℝ} (hr : 0 < r)
    {f : Option V → AddCircle π} (hf : IsCircularColoring (coneGraph G) r f) :
    G.Colorable (⌊r⌋₊ - 1) := by
  have hrep (v : V) : ∃ x : ℝ, (x : AddCircle π) = f (some v) - f none :=
    QuotientAddGroup.mk_surjective _
  choose x hx using hrep
  set X : V → ℝ := fun v => x v - ⌊x v / π⌋ * π
  have hXc (v : V) : (X v : AddCircle π) = f (some v) - f none := by
    simp only [X, coe_sub_int_mul_pi, hx]
  have hX0 (v : V) : 0 ≤ X v := by
    have := Int.floor_le (x v / π)
    have : (⌊x v / π⌋ : ℝ) * π ≤ x v := by
      rwa [le_div_iff₀ pi_pos] at this
    simp only [X]
    linarith
  have hXπ (v : V) : X v ≤ π := by
    have := Int.lt_floor_add_one (x v / π)
    have : x v < ((⌊x v / π⌋ : ℝ) + 1) * π := by
      rwa [div_lt_iff₀ pi_pos] at this
    simp only [X]
    linarith
  refine colorable_of_interval hr X (fun v => ?_) (fun v w h => ?_)
  · have h1 := hf (some v) none (coneGraph_adj_some_none G v)
    rw [dist_eq_norm, ← hXc] at h1
    have a := h1.trans (norm_coe_le_abs_sub (X v) 0)
    have b := h1.trans (norm_coe_le_abs_sub (X v) 1)
    simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul] at a b
    rw [abs_of_nonneg (hX0 v)] at a
    rw [abs_of_nonpos (by linarith [hXπ v])] at b
    constructor <;> linarith
  · have h1 := hf (some v) (some w) h
    rw [dist_eq_norm, show f (some v) - f (some w) = (f (some v) - f none) - (f (some w) - f none)
      by abel, ← hXc, ← hXc, ← AddCircle.coe_sub] at h1
    simpa using h1.trans (norm_coe_le_abs_sub (X v - X w) 0)

/-- A coloring of `G` with `k` colors and one more color for the apex colors the cone. -/
theorem colorable_cone {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k) :
    (coneGraph G).Colorable (k + 1) := by
  obtain ⟨c⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun o => o.elim (Fin.last k) fun v => (c v).castSucc) ?_⟩
  rintro (_ | v) (_ | w) hvw
  · exact (not_coneGraph_adj_none_none G hvw).elim
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact fun e => c.valid hvw (Fin.castSucc_injective _ e)

/-- `χ_c(CG) = χ(G) + 1`: if `χ(G) = k + 1`, then `χ_c(CG) = k + 2`. -/
theorem circularChromaticNumber_cone_eq {G : SimpleGraph V} {k : ℕ} (h : G.Colorable (k + 1))
    (h' : ¬ G.Colorable k) : circularChromaticNumber (coneGraph G) = k + 2 := by
  obtain ⟨c⟩ := colorable_cone h
  have hc := isCircularColoring_of_coloring c
  refine le_antisymm ?_ (le_csInf ⟨_, by positivity, _, hc⟩ ?_)
  · have := circularChromaticNumber_le_of_colorable (colorable_cone h) (by omega)
    push_cast at this
    linarith
  · rintro r ⟨hr, f, hf⟩
    have hG := colorable_of_isCircularColoring_cone hr hf
    have hk : k + 2 ≤ ⌊r⌋₊ := by
      by_contra hlt
      exact h' (hG.mono (by omega))
    calc (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ⌊r⌋₊ := by exact_mod_cast hk
      _ ≤ r := Nat.floor_le hr.le

/-- **Theorem 8 of arXiv:2106.14677**, for every `d`: if there is a continuous odd map
`S^d → B₀(CG)`, then `χ_c(CG) ≥ d + 1`. For `d ≥ 1` the graph `G` has a vertex; for `d = 0`
this is assumed. -/
theorem le_circularChromaticNumber_cone [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hV : Nonempty V ∨ 1 ≤ d) (h : CoindexGE (BoxComplex.involution (coneGraph G)) d) :
    (d + 1 : ℝ) ≤ circularChromaticNumber (coneGraph G) := by
  have hne : Nonempty V := by
    rcases hV with hV | hd
    · exact hV
    · by_contra hV
      have h0 : G.Colorable 0 := SimpleGraph.colorable_zero_iff.mpr (not_nonempty_iff.mp hV)
      have := BoxComplex.succ_le_of_coindexGE _ h (colorable_cone h0)
      omega
  obtain ⟨c⟩ := (coneGraph G).colorable_of_fintype
  have hc := isCircularColoring_of_coloring c
  refine le_csInf ⟨_, by exact_mod_cast Fintype.card_pos, _, hc⟩ ?_
  rintro r ⟨hr, f, hf⟩
  obtain ⟨v⟩ := hne
  have h2 := two_le_of_isCircularColoring hr hf (coneGraph_adj_none_some G v)
  have hfl : 2 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have hd := BoxComplex.succ_le_of_coindexGE _ h
    (colorable_cone (colorable_of_isCircularColoring_cone hr hf))
  calc (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ⌊r⌋₊ := by exact_mod_cast (show d + 1 ≤ ⌊r⌋₊ by omega)
    _ ≤ r := Nat.floor_le hr.le

end TopComb
