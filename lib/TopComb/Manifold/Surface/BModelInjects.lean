module

public import TopComb.Manifold.Surface.Model

/-!
# Continuous injections of the polygon models into `ℝ⁴`

Proof of `TopComb.Surface.ModelInjectsStatement`: every polygon model `Polygon w` (the closed unit
disc with its `2 n` boundary edges identified in pairs by `w : EdgePairing n`) admits a continuous
injection into `ℝ⁴`.

## The construction

Write the closed disc in polar form `r · exp (2 π i x / N)`, `N = 6 n`, `0 ≤ r ≤ 1`,
`0 ≤ x ≤ N`; the boundary circle is divided into `N` arcs, three for each edge. The quotient of the
boundary circle by the pairing is a finite graph `G`; its vertices are the classes of the corners,
and each edge of `G` is subdivided twice. Every vertex of the subdivided graph gets a distinct
integer, and the boundary circle runs through the walk of `N` integers `code k`
(`k = 0, …, N - 1`) on this graph, each edge of `G` being traversed twice (`code` is defined from
the pairing; the vertex classes are numbered by `Nat.find`).

For `0 ≤ s ≤ 1` the closed polygon `C_s` in `ℝ³` has the vertices `γ (code k + s k / N)` on the
moment curve `γ t = (t, t², t³)`, linearly interpolated (`plCurve`). For `s > 0` its vertices are
distinct points of the moment curve, so `C_s` is an embedded closed curve (any four points of the
moment curve are affinely independent: `segment_moment`); `C_0` is the walk on the subdivided graph
`G`, embedded in `ℝ³` by straight segments, and two points of the circle have the same image under
`C_0` exactly when they are identified in the model (`mk_bpt_eq_of_wcoord_eq`). The injection is
`r · exp (2 π i x / N) ↦ (r · C_{1 - r} (x), r)`: the last coordinate separates the circles of
radius `r`, the inner circles go to scaled copies of embedded curves, and the boundary circle to the
graph `G`.

## Main results

* `TopComb.Surface.segment_moment`: two segments with endpoints on the moment curve in `ℝ³` meet
  only if they coincide or in a common endpoint.
* `TopComb.Surface.ModelInjects.exists_continuous_injective`: the injection for `n ≥ 1`.
* `TopComb.Surface.modelInjectsStatement`: `ModelInjectsStatement` holds.
* `TopComb.Surface.closedSurfaceInjectsStatement_of_surfaceNormalFormStatement`: with the normal
  form of closed surfaces, every compact smooth surface without boundary admits a continuous
  injection into `ℝ⁴`.
-/

@[expose] public section

open Set Function Finset

noncomputable section

namespace TopComb.Surface

/-! ### Segments with endpoints on the moment curve -/

/-- Three distinct points of the moment curve are affinely independent (in the form used here). -/
theorem vandermonde_three {a b c α β γ : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : α + β + γ = 0) (h1 : α * a + β * b + γ * c = 0)
    (h2 : α * a ^ 2 + β * b ^ 2 + γ * c ^ 2 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hα : α * ((a - b) * (a - c)) = 0 := by
    linear_combination h2 - (b + c) * h1 + b * c * h0
  have hβ : β * ((b - a) * (b - c)) = 0 := by
    linear_combination h2 - (a + c) * h1 + a * c * h0
  have hγ : γ * ((c - a) * (c - b)) = 0 := by
    linear_combination h2 - (a + b) * h1 + a * b * h0
  refine ⟨(mul_eq_zero.mp hα).resolve_right ?_, (mul_eq_zero.mp hβ).resolve_right ?_,
    (mul_eq_zero.mp hγ).resolve_right ?_⟩
  · exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  · exact mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc)
  · exact mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)

/-- Four distinct points of the moment curve are affinely independent (the first two
coefficients of a vanishing affine combination vanish). -/
theorem vandermonde_four {a b c d α β γ δ : ℝ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (h0 : α + β + γ + δ = 0)
    (h1 : α * a + β * b + γ * c + δ * d = 0)
    (h2 : α * a ^ 2 + β * b ^ 2 + γ * c ^ 2 + δ * d ^ 2 = 0)
    (h3 : α * a ^ 3 + β * b ^ 3 + γ * c ^ 3 + δ * d ^ 3 = 0) : α = 0 ∧ β = 0 := by
  have hα : α * ((a - b) * (a - c) * (a - d)) = 0 := by
    linear_combination h3 - (b + c + d) * h2 + (b * c + b * d + c * d) * h1 - b * c * d * h0
  have hβ : β * ((b - a) * (b - c) * (b - d)) = 0 := by
    linear_combination h3 - (a + c + d) * h2 + (a * c + a * d + c * d) * h1 - a * c * d * h0
  refine ⟨(mul_eq_zero.mp hα).resolve_right ?_, (mul_eq_zero.mp hβ).resolve_right ?_⟩
  · exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
      (sub_ne_zero.mpr had)
  · exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hbd)

/-- Two segments with endpoints on the moment curve `t ↦ (t, t², t³)`: the point at parameter `l`
of the segment from `γ a` to `γ b` and the point at parameter `m` of the segment from `γ c` to
`γ d` (`a ≠ b`, `c ≠ d`) coincide only if the segments coincide (with the same or the reversed
orientation) or the point is a common endpoint. -/
theorem segment_moment {a b c d l m : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : (1 - l) * a + l * b = (1 - m) * c + m * d)
    (h2 : (1 - l) * a ^ 2 + l * b ^ 2 = (1 - m) * c ^ 2 + m * d ^ 2)
    (h3 : (1 - l) * a ^ 3 + l * b ^ 3 = (1 - m) * c ^ 3 + m * d ^ 3) :
    (a = c ∧ b = d ∧ l = m) ∨ (a = d ∧ b = c ∧ l = 1 - m) ∨ (l = 0 ∧ m = 0 ∧ a = c) ∨
      (l = 0 ∧ m = 1 ∧ a = d) ∨ (l = 1 ∧ m = 0 ∧ b = c) ∨ (l = 1 ∧ m = 1 ∧ b = d) := by
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      refine Or.inl ⟨rfl, rfl, ?_⟩
      have : (l - m) * (b - a) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hab.symm))
    · obtain ⟨-, h₂, h₃⟩ := vandermonde_three (α := (1 - l) - (1 - m)) (β := l) (γ := -m)
        hab hcd hbd (by ring) (by linear_combination h1) (by linear_combination h2)
      exact Or.inr (Or.inr (Or.inl ⟨h₂, by linarith, rfl⟩))
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
        have : (1 - l - m) * (a - b) = 0 := by linear_combination h1
        have := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hab)
        linarith
      · obtain ⟨-, h₂, h₃⟩ := vandermonde_three (α := (1 - l) - m) (β := l) (γ := -(1 - m))
          hab hac hbc (by ring) (by linear_combination h1) (by linear_combination h2)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h₂, by linarith, rfl⟩)))
    · by_cases hbc : b = c
      · subst hbc
        obtain ⟨h₁, h₂, h₃⟩ := vandermonde_three (α := 1 - l) (β := l - (1 - m)) (γ := -m)
          hab had hcd (by ring) (by linear_combination h1) (by linear_combination h2)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩))))
      · by_cases hbd : b = d
        · subst hbd
          obtain ⟨h₁, h₂, h₃⟩ := vandermonde_three (α := 1 - l) (β := l - m) (γ := -(1 - m))
            hab hac hbc (by ring) (by linear_combination h1) (by linear_combination h2)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, rfl⟩))))
        · obtain ⟨h₁, h₂⟩ := vandermonde_four (α := 1 - l) (β := l) (γ := -(1 - m)) (δ := -m)
            hab hac had hbc hbd (by ring) (by linear_combination h1) (by linear_combination h2)
            (by linear_combination h3)
          exfalso
          linarith

/-! ### Piecewise linear interpolation -/

namespace ModelInjects

/-- The hat function `max 0 (1 - |x|)`. -/
def hat (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem continuous_hat : Continuous hat :=
  continuous_const.max (continuous_const.sub continuous_abs)

theorem hat_eq_zero {x : ℝ} (h : 1 ≤ |x|) : hat x = 0 := max_eq_left (by linarith)

/-- The piecewise linear interpolation on `[0, N]` of the values `P 0, …, P N` at the integers. -/
def plCurve (N : ℕ) (P : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ range (N + 1), hat (x - k) * P k

theorem plCurve_eq {N k : ℕ} (hk : k < N) (P : ℕ → ℝ) {x : ℝ} (h0 : (k : ℝ) ≤ x)
    (h1 : x ≤ k + 1) : plCurve N P x = (1 - (x - k)) * P k + (x - k) * P (k + 1) := by
  unfold plCurve
  rw [Finset.sum_eq_add k (k + 1) (by omega)]
  · congr 1
    · congr 1
      unfold hat
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    · congr 1
      unfold hat
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
  · intro j _ hne
    rw [hat_eq_zero, zero_mul]
    rcases lt_or_gt_of_ne hne.1 with h | h
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (k : ℝ) + 2 ≤ j := by
        have : k + 2 ≤ j := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]
      linarith
  · intro h
    exact absurd (mem_range.mpr (by omega)) h
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem exists_segment {N : ℕ} (hN : 0 < N) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ N) :
    ∃ k : ℕ, k < N ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  rcases lt_or_eq_of_le h1 with h | h
  · exact ⟨⌊x⌋₊, (Nat.floor_lt h0).mpr h, Nat.floor_le h0, (Nat.lt_floor_add_one x).le⟩
  · refine ⟨N - 1, by omega, ?_, ?_⟩ <;> rw [h, Nat.cast_sub (by omega)] <;> push_cast <;> linarith

/-- Two interpolations agree on a stretch of length `3` where their values agree. -/
theorem plCurve_shift {N : ℕ} {P Q : ℕ → ℝ} {a b : ℕ} (ha : a + 3 ≤ N) (hb : b + 3 ≤ N)
    (h : ∀ m ≤ 3, P (a + m) = Q (b + m)) {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    plCurve N P (a + t) = plCurve N Q (b + t) := by
  obtain ⟨m, hm, hm0, hm1⟩ := exists_segment (N := 3) (by norm_num) ht0 (by exact_mod_cast ht3)
  rw [plCurve_eq (k := a + m) (by omega) P (by push_cast; linarith) (by push_cast; linarith),
    plCurve_eq (k := b + m) (by omega) Q (by push_cast; linarith) (by push_cast; linarith),
    h m (by omega), add_assoc, add_assoc, h (m + 1) (by omega)]
  push_cast
  ring

/-- Two interpolations agree on a stretch of length `3`, run in opposite directions, where their
values agree in reverse order. -/
theorem plCurve_rev {N : ℕ} {P Q : ℕ → ℝ} {a b : ℕ} (ha : a + 3 ≤ N) (hb : b + 3 ≤ N)
    (h : ∀ m ≤ 3, P (a + m) = Q (b + (3 - m))) {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    plCurve N P (a + t) = plCurve N Q (b + (3 - t)) := by
  obtain ⟨m, hm, hm0, hm1⟩ := exists_segment (N := 3) (by norm_num) ht0 (by exact_mod_cast ht3)
  have hc : ((b + (2 - m) : ℕ) : ℝ) = b + 2 - m := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [plCurve_eq (k := a + m) (by omega) P (by push_cast; linarith) (by push_cast; linarith),
    plCurve_eq (k := b + (2 - m)) (by omega) Q (by rw [hc]; linarith) (by rw [hc]; linarith),
    h m (by omega), add_assoc, h (m + 1) (by omega), hc]
  have e1 : b + (2 - m) + 1 = b + (3 - m) := by omega
  have e2 : b + (3 - (m + 1)) = b + (2 - m) := by omega
  rw [e1, e2]
  push_cast
  ring

/-! ### The boundary walk of a polygon model -/

variable {n : ℕ} (w : EdgePairing n)

/-- The point of the boundary circle at walk parameter `x`: the point of angle
`2 π x / (6 n)`. -/
def bpt (n : ℕ) (x : ℝ) : Disk :=
  ⟨Complex.exp (((2 * Real.pi * x / (6 * n) : ℝ) : ℂ) * Complex.I), by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]⟩

theorem coe_bpt (n : ℕ) (x : ℝ) :
    (bpt n x : ℂ) = Complex.exp (((2 * Real.pi * x / (6 * n) : ℝ) : ℂ) * Complex.I) := rfl

theorem edgePointDisk_eq_bpt (hn : 0 < n) (i : Fin (2 * n)) (τ : ℝ) :
    edgePointDisk n i τ = bpt n (3 * ((i : ℝ) + τ)) := by
  apply Subtype.ext
  rw [coe_edgePointDisk, edgePoint, coe_bpt]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : Real.pi * ((i : ℝ) + τ) / n = 2 * Real.pi * (3 * ((i : ℝ) + τ)) / (6 * n) := by
    field_simp
    ring
  rw [this]

theorem bpt_add_mul (hn : 0 < n) (x : ℝ) (m : ℕ) : bpt n (x + 6 * n * m) = bpt n x := by
  apply Subtype.ext
  rw [coe_bpt, coe_bpt, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

theorem bpt_natCast_mod (hn : 0 < n) (k : ℕ) :
    bpt n (k : ℝ) = bpt n ((k % (6 * n) : ℕ) : ℝ) := by
  have : (k : ℝ) = ((k % (6 * n) : ℕ) : ℝ) + 6 * n * ((k / (6 * n) : ℕ) : ℝ) := by
    have := Nat.mod_add_div k (6 * n)
    exact_mod_cast this.symm
  rw [this, bpt_add_mul hn]

open Classical in
/-- A numbering of the vertex classes: the least walk parameter `a < 6 n` whose boundary point has
the same image in the model. -/
def vidx (p : Polygon w) : ℕ :=
  if h : ∃ a : ℕ, a < 6 * n ∧ Polygon.mk w (bpt n a) = p then Nat.find h else 0

theorem mk_bpt_vidx (hn : 0 < n) (k : ℕ) :
    Polygon.mk w (bpt n (vidx w (Polygon.mk w (bpt n k)))) = Polygon.mk w (bpt n k) := by
  classical
  have h : ∃ a : ℕ, a < 6 * n ∧ Polygon.mk w (bpt n a) = Polygon.mk w (bpt n k) :=
    ⟨k % (6 * n), Nat.mod_lt _ (by omega), by rw [← bpt_natCast_mod hn]⟩
  unfold vidx
  rw [dite_eq_left h]
  exact (Nat.find_spec h).2

theorem mk_bpt_eq_of_vidx_eq (hn : 0 < n) {k l : ℕ}
    (h : vidx w (Polygon.mk w (bpt n k)) = vidx w (Polygon.mk w (bpt n l))) :
    Polygon.mk w (bpt n k) = Polygon.mk w (bpt n l) := by
  rw [← mk_bpt_vidx w hn k, ← mk_bpt_vidx w hn l, h]

/-- The pairing on edge numbers. -/
def pairN (a : ℕ) : ℕ := if h : a < 2 * n then (w.pair ⟨a, h⟩ : ℕ) else a

/-- The orientation flag on edge numbers. -/
def invN (a : ℕ) : Bool := if h : a < 2 * n then w.inv ⟨a, h⟩ else false

/-- The number of the edge of the quotient graph of edge `a`: the smaller edge of its pair. -/
def erep (a : ℕ) : ℕ := min a (pairN w a)

/-- Whether edge `a` runs through its edge of the quotient graph backwards. -/
def flipN (a : ℕ) : ℕ := if pairN w a < a ∧ invN w a = true then 1 else 0

/-- The walk of the boundary circle on the subdivided quotient graph: walk vertex `k` (taken modulo
`6 n`) is the corner `k / 3` if `3 ∣ k` (numbered `3 · vidx`), and otherwise one of the two
subdivision points `3 e + 1`, `3 e + 2` of the edge `e = erep (k / 3)` of the quotient graph. -/
def code (k : ℕ) : ℕ :=
  if k % (6 * n) % 3 = 0 then 3 * vidx w (Polygon.mk w (bpt n (k % (6 * n) : ℕ)))
  else if k % (6 * n) % 3 = 1 then
    3 * erep w (k % (6 * n) / 3) + 1 + flipN w (k % (6 * n) / 3)
  else 3 * erep w (k % (6 * n) / 3) + 2 - flipN w (k % (6 * n) / 3)

theorem pairN_of_lt {a : ℕ} (h : a < 2 * n) : pairN w a = w.pair ⟨a, h⟩ := dite_eq_left h

theorem pairN_lt {a : ℕ} (h : a < 2 * n) : pairN w a < 2 * n := by
  rw [pairN_of_lt w h]
  exact Fin.is_lt _

theorem pairN_pairN {a : ℕ} (h : a < 2 * n) : pairN w (pairN w a) = a := by
  have e : (⟨pairN w a, pairN_lt w h⟩ : Fin (2 * n)) = w.pair ⟨a, h⟩ :=
    Fin.ext (pairN_of_lt w h)
  rw [pairN_of_lt w (pairN_lt w h), e, w.pair_pair]

theorem pairN_ne {a : ℕ} (h : a < 2 * n) : pairN w a ≠ a := by
  rw [pairN_of_lt w h]
  intro e
  exact w.pair_ne ⟨a, h⟩ (Fin.ext e)

theorem invN_pairN {a : ℕ} (h : a < 2 * n) : invN w (pairN w a) = invN w a := by
  rw [invN, dite_eq_left (pairN_lt w h), invN, dite_eq_left h]
  simp only [pairN_of_lt w h, Fin.eta, w.inv_pair]

theorem flipN_le (a : ℕ) : flipN w a ≤ 1 := by
  unfold flipN
  split_ifs <;> omega

theorem code_mod (k : ℕ) : code w (k % (6 * n)) = code w k := by
  simp only [code, Nat.mod_mod]

theorem code_mod_three (k : ℕ) : code w k % 3 = 0 ↔ k % (6 * n) % 3 = 0 := by
  have := flipN_le w (k % (6 * n) / 3)
  unfold code
  split_ifs with h1 h2 <;> omega

theorem code_vertex (hn : 0 < n) {k : ℕ} (h : k % (6 * n) % 3 = 0) :
    code w k = 3 * vidx w (Polygon.mk w (bpt n k)) := by
  rw [code, ite_eq_left h, ← bpt_natCast_mod hn]

theorem code_M {i mm : ℕ} (hi : i < 2 * n) (hmm : mm = 1 ∨ mm = 2) :
    code w (3 * i + mm) =
      3 * erep w i + (if mm = 1 then 1 + flipN w i else 2 - flipN w i) := by
  have h1 : (3 * i + mm) % (6 * n) = 3 * i + mm := Nat.mod_eq_of_lt (by omega)
  have h2 : (3 * i + mm) % 3 = mm := by omega
  have h3 : (3 * i + mm) / 3 = i := by omega
  have := flipN_le w i
  unfold code
  rw [h1, h2, h3]
  rcases hmm with rfl | rfl <;> simp <;> omega

theorem mod_three_of_lt {k : ℕ} (hk : k < 6 * n) :
    (code w k % 3 = 0 ↔ k % 3 = 0) ∧ (code w (k + 1) % 3 = 0 ↔ k % 3 = 2) := by
  rw [code_mod_three, code_mod_three, Nat.mod_eq_of_lt hk]
  refine ⟨Iff.rfl, ?_⟩
  rcases Nat.lt_or_ge (k + 1) (6 * n) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have : k + 1 = 6 * n := by omega
    rw [this, Nat.mod_self]
    omega

/-- Two subdivision points of the walk with the same number lie on paired edges, at corresponding
places. -/
theorem code_M_eq {i j mm mm' : ℕ} (hi : i < 2 * n) (hj : j < 2 * n) (hmm : mm = 1 ∨ mm = 2)
    (hmm' : mm' = 1 ∨ mm' = 2) (h : code w (3 * i + mm) = code w (3 * j + mm')) :
    (j = i ∧ mm' = mm) ∨ (j = pairN w i ∧ invN w i = false ∧ mm' = mm) ∨
      (j = pairN w i ∧ invN w i = true ∧ mm' = 3 - mm) := by
  rw [code_M w hi hmm, code_M w hj hmm'] at h
  have hfi := flipN_le w i
  have hfj := flipN_le w j
  have he : erep w i = erep w j := by split_ifs at h <;> omega
  have hji : j = i ∨ j = pairN w i := by
    have hpi := pairN_pairN w hi
    have hpj := pairN_pairN w hj
    unfold erep at he
    rcases le_total i (pairN w i) with h1 | h1 <;> rcases le_total j (pairN w j) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at he
      exact Or.inl he.symm
    · rw [min_eq_left h1, min_eq_right h2] at he
      right
      rw [he, hpj]
    · rw [min_eq_right h1, min_eq_left h2] at he
      exact Or.inr he.symm
    · rw [min_eq_right h1, min_eq_right h2] at he
      left
      rw [← hpi, he, hpj]
  rcases hji with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    split_ifs at h <;> omega
  · right
    have hne := pairN_ne w hi
    have hinv := invN_pairN w hi
    have hpi := pairN_pairN w hi
    unfold flipN at h
    rw [hinv, hpi] at h
    rcases Bool.eq_false_or_eq_true (invN w i) with hb | hb
    · right
      refine ⟨rfl, hb, ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt <;>
        simp [hb, hlt, not_lt_of_gt hlt] at h <;> split_ifs at h <;> omega
    · left
      refine ⟨rfl, hb, ?_⟩
      simp [hb] at h
      split_ifs at h <;> omega

/-- The identifications of the model at the boundary points of the walk. -/
theorem mk_bpt_pair (hn : 0 < n) {i : ℕ} (hi : i < 2 * n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Polygon.mk w (bpt n (3 * i + 3 * τ)) =
      Polygon.mk w (bpt n (3 * pairN w i + 3 * (if invN w i then 1 - τ else τ))) := by
  have h := Polygon.mk_edgePointDisk (w := w) ⟨i, hi⟩ hτ
  rw [edgePointDisk_eq_bpt hn, edgePointDisk_eq_bpt hn] at h
  rw [pairN_of_lt w hi, invN, dite_eq_left hi]
  convert h using 3 <;> simp [EdgePairing.partnerParam] <;> (try split_ifs) <;> ring

/-- The identifications of the model, in the walk parameter: the point `x` of the stretch
`[3 i, 3 i + 3]` of edge `i` and the corresponding point `y` of the stretch of edge `pairN w i`. -/
theorem mk_bpt_pair' (hn : 0 < n) {i : ℕ} (hi : i < 2 * n) {x y : ℝ} (hx0 : 3 * (i : ℝ) ≤ x)
    (hx1 : x ≤ 3 * i + 3)
    (hy : y = 3 * (pairN w i : ℝ) + (if invN w i then 3 * i + 3 - x else x - 3 * i)) :
    Polygon.mk w (bpt n x) = Polygon.mk w (bpt n y) := by
  have hτ : (x - 3 * i) / 3 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by norm_num), by rw [div_le_one (by norm_num)]; linarith⟩
  have h := mk_bpt_pair w hn hi hτ
  have ex : 3 * (i : ℝ) + 3 * ((x - 3 * i) / 3) = x := by ring
  rw [ex] at h
  rw [h, hy]
  congr 3
  split_ifs <;> ring

theorem code_vertex' (hn : 0 < n) {k : ℕ} (hk : k ≤ 6 * n) (h3 : k % 3 = 0) :
    code w k = 3 * vidx w (Polygon.mk w (bpt n k)) := by
  refine code_vertex w hn ?_
  rcases lt_or_eq_of_le hk with h | h
  · rwa [Nat.mod_eq_of_lt h]
  · rw [h, Nat.mod_self]

theorem code_eq_of_mk_eq (hn : 0 < n) {k l : ℕ} (hk : k ≤ 6 * n) (hl : l ≤ 6 * n) (hk3 : k % 3 = 0)
    (hl3 : l % 3 = 0) (h : Polygon.mk w (bpt n k) = Polygon.mk w (bpt n l)) :
    code w k = code w l := by
  rw [code_vertex' w hn hk hk3, code_vertex' w hn hl hl3, h]

theorem code_pair_M {i mm : ℕ} (hi : i < 2 * n) (hmm : mm = 1 ∨ mm = 2) :
    code w (3 * pairN w i + mm) = code w (3 * i + (if invN w i then 3 - mm else mm)) := by
  have he : erep w (pairN w i) = erep w i := by
    unfold erep
    rw [pairN_pairN w hi, min_comm]
  have hne := pairN_ne w hi
  have hf : flipN w (pairN w i) = if i < pairN w i ∧ invN w i = true then 1 else 0 := by
    unfold flipN
    rw [pairN_pairN w hi, invN_pairN w hi]
  have hmm' : (if invN w i then 3 - mm else mm) = 1 ∨ (if invN w i then 3 - mm else mm) = 2 := by
    split_ifs <;> omega
  rw [code_M w (pairN_lt w hi) hmm, code_M w hi hmm', he, hf]
  unfold flipN
  cases hb : invN w i
  · rcases hmm with rfl | rfl <;> simp
  · rcases lt_or_gt_of_ne hne with hlt | hlt <;> rcases hmm with rfl | rfl <;>
      simp [hlt, not_lt_of_gt hlt]

/-- Two walk vertices with the same number are identified in the model. -/
theorem mk_bpt_eq_of_code_eq (hn : 0 < n) {k l : ℕ} (h : code w k = code w l) :
    Polygon.mk w (bpt n k) = Polygon.mk w (bpt n l) := by
  rw [bpt_natCast_mod hn k, bpt_natCast_mod hn l]
  rw [← code_mod w k, ← code_mod w l] at h
  have hk : k % (6 * n) < 6 * n := Nat.mod_lt _ (by omega)
  have hl : l % (6 * n) < 6 * n := Nat.mod_lt _ (by omega)
  generalize k % (6 * n) = a at h hk ⊢
  generalize l % (6 * n) = b at h hl ⊢
  have ha3 := (mod_three_of_lt w hk).1
  have hb3 := (mod_three_of_lt w hl).1
  rw [h] at ha3
  obtain ⟨i, mm, rfl, hmm⟩ : ∃ i mm, a = 3 * i + mm ∧ mm < 3 :=
    ⟨a / 3, a % 3, (Nat.div_add_mod a 3).symm, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨j, mm', rfl, hmm'⟩ : ∃ j mm', b = 3 * j + mm' ∧ mm' < 3 :=
    ⟨b / 3, b % 3, (Nat.div_add_mod b 3).symm, Nat.mod_lt _ (by norm_num)⟩
  by_cases h3 : mm = 0
  · subst h3
    have hb : mm' = 0 := by omega
    subst hb
    rw [code_vertex' w hn hk.le (by omega), code_vertex' w hn hl.le (by omega)] at h
    exact mk_bpt_eq_of_vidx_eq w hn (by omega)
  · have hm : mm = 1 ∨ mm = 2 := by omega
    have hm' : mm' = 1 ∨ mm' = 2 := by omega
    have hi : i < 2 * n := by omega
    have hmR : (mm : ℝ) ≤ 2 := by exact_mod_cast (by omega : mm ≤ 2)
    have hx0 : 3 * (i : ℝ) ≤ ((3 * i + mm : ℕ) : ℝ) := by push_cast; linarith
    have hx1 : ((3 * i + mm : ℕ) : ℝ) ≤ 3 * i + 3 := by push_cast; linarith
    rcases code_M_eq w hi (by omega) hm hm' h with ⟨hj, he⟩ | ⟨hj, hinv, he⟩ | ⟨hj, hinv, he⟩
    · rw [hj, he]
    · rw [hj, he]
      apply mk_bpt_pair' w hn hi hx0 hx1
      rw [hinv]
      push_cast
      simp
    · rw [hj, he]
      apply mk_bpt_pair' w hn hi hx0 hx1
      rw [hinv, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      simp only [ite_true]
      ring

theorem mod_three_eqs {k l : ℕ} (hk : k < 6 * n) (hl : l < 6 * n) :
    (code w k % 3 = 0 ↔ k % 3 = 0) ∧ (code w (k + 1) % 3 = 0 ↔ k % 3 = 2) ∧
      (code w l % 3 = 0 ↔ l % 3 = 0) ∧ (code w (l + 1) % 3 = 0 ↔ l % 3 = 2) :=
  ⟨(mod_three_of_lt w hk).1, (mod_three_of_lt w hk).2, (mod_three_of_lt w hl).1,
    (mod_three_of_lt w hl).2⟩

/-- Two segments of the walk with the same numbers at their ends are identified in the model. -/
theorem mk_bpt_eq_of_seg_eq (hn : 0 < n) {k l : ℕ} (hk : k < 6 * n) (hl : l < 6 * n)
    (h0 : code w k = code w l) (h1 : code w (k + 1) = code w (l + 1)) {x y : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x ≤ k + 1) (hxy : x - k = y - l) :
    Polygon.mk w (bpt n x) = Polygon.mk w (bpt n y) := by
  obtain ⟨p1, p2, p3, p4⟩ := mod_three_eqs w hk hl
  rw [h0] at p1
  rw [h1] at p2
  obtain ⟨i, m, rfl, hm⟩ : ∃ i m, k = 3 * i + m ∧ m < 3 :=
    ⟨k / 3, k % 3, (Nat.div_add_mod k 3).symm, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨j, m', rfl, hm'⟩ : ∃ j m', l = 3 * j + m' ∧ m' < 3 :=
    ⟨l / 3, l % 3, (Nat.div_add_mod l 3).symm, Nat.mod_lt _ (by norm_num)⟩
  have hmm : m = m' := by
    have q1 : (3 * i + m) % 3 = 0 ↔ (3 * j + m') % 3 = 0 := p1.symm.trans p3
    have q2 : (3 * i + m) % 3 = 2 ↔ (3 * j + m') % 3 = 2 := p2.symm.trans p4
    omega
  subst hmm
  have hi : i < 2 * n := by omega
  have hj : j < 2 * n := by omega
  obtain ⟨mm, hmm, hcode⟩ : ∃ mm, (mm = 1 ∨ mm = 2) ∧
      code w (3 * i + mm) = code w (3 * j + mm) := by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨1, Or.inl rfl, h0⟩
    · exact ⟨2, Or.inr rfl, h0⟩
  push_cast at hx0 hx1 hxy
  have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
  rcases code_M_eq w hi hj hmm hmm hcode with ⟨rfl, -⟩ | ⟨rfl, hinv, -⟩ | ⟨-, -, h3⟩
  · have : x = y := by linarith
    rw [this]
  · apply mk_bpt_pair' w hn hi (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by linarith)
    rw [hinv]
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · omega

/-- Two segments of the walk with the same numbers at their ends, in reverse order, are identified
in the model with reversed orientation. -/
theorem mk_bpt_eq_of_seg_rev (hn : 0 < n) {k l : ℕ} (hk : k < 6 * n) (hl : l < 6 * n)
    (h0 : code w k = code w (l + 1)) (h1 : code w (k + 1) = code w l) {x y : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x ≤ k + 1) (hxy : x - k = 1 - (y - l)) :
    Polygon.mk w (bpt n x) = Polygon.mk w (bpt n y) := by
  obtain ⟨p1, p2, p3, p4⟩ := mod_three_eqs w hk hl
  rw [h0] at p1
  rw [h1] at p2
  obtain ⟨i, m, rfl, hm⟩ : ∃ i m, k = 3 * i + m ∧ m < 3 :=
    ⟨k / 3, k % 3, (Nat.div_add_mod k 3).symm, Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨j, m', rfl, hm'⟩ : ∃ j m', l = 3 * j + m' ∧ m' < 3 :=
    ⟨l / 3, l % 3, (Nat.div_add_mod l 3).symm, Nat.mod_lt _ (by norm_num)⟩
  have hmm : m + m' = 2 := by
    have q1 : (3 * i + m) % 3 = 0 ↔ (3 * j + m') % 3 = 2 := p1.symm.trans p4
    have q2 : (3 * i + m) % 3 = 2 ↔ (3 * j + m') % 3 = 0 := p2.symm.trans p3
    omega
  have hi : i < 2 * n := by omega
  have hj : j < 2 * n := by omega
  obtain ⟨mm, hmm1, hcode⟩ : ∃ mm, (mm = 1 ∨ mm = 2) ∧
      code w (3 * i + mm) = code w (3 * j + (3 - mm)) := by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · obtain rfl : m' = 2 := by omega
      exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · obtain rfl : m' = 1 := by omega
      exact ⟨1, Or.inl rfl, by simpa using h0⟩
    · obtain rfl : m' = 0 := by omega
      exact ⟨2, Or.inr rfl, by simpa using h0⟩
  push_cast at hx0 hx1 hxy
  have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
  have hmm3 : ((m' : ℕ) : ℝ) = 2 - m := by
    have : m' = 2 - m := by omega
    rw [this, Nat.cast_sub (by omega)]
    norm_num
  rcases code_M_eq w hi hj hmm1 (by omega) hcode with ⟨-, h3⟩ | ⟨-, -, h3⟩ |
    ⟨rfl, hinv, -⟩
  · omega
  · omega
  · apply mk_bpt_pair' w hn hi (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by linarith)
    rw [hinv]
    simp only [ite_true]
    rw [hmm3] at hxy
    linarith

theorem code_ne_succ {k : ℕ} (hk : k < 6 * n) : code w k ≠ code w (k + 1) := by
  intro h
  obtain ⟨p1, p2⟩ := mod_three_of_lt w hk
  obtain ⟨i, m, rfl, hm⟩ : ∃ i m, k = 3 * i + m ∧ m < 3 :=
    ⟨k / 3, k % 3, (Nat.div_add_mod k 3).symm, Nat.mod_lt _ (by norm_num)⟩
  rw [h] at p1
  have hm1 : m = 1 := by omega
  subst hm1
  have hi : i < 2 * n := by omega
  rcases code_M_eq w hi hi (Or.inl rfl) (Or.inr rfl) h with ⟨-, h3⟩ | ⟨h3, -⟩ | ⟨h3, -⟩
  · omega
  · exact pairN_ne w hi h3.symm
  · exact pairN_ne w hi h3.symm

/-! ### The closed polygons `C_s` -/

/-- The parameter on the moment curve of walk vertex `k` of the closed polygon `C_s`. -/
def wpar (k : ℕ) (s : ℝ) : ℝ := code w k + s * ((k % (6 * n) : ℕ) : ℝ) / (6 * n)

/-- The coordinate `p` (`p = 1, 2, 3`) of the closed polygon `C_s` at walk parameter `x`. -/
def wcoord (p : ℕ) (s x : ℝ) : ℝ := plCurve (6 * n) (fun k => wpar w k s ^ p) x

theorem wpar_zero (k : ℕ) : wpar w k 0 = code w k := by simp [wpar]

theorem wpar_mod (k : ℕ) (s : ℝ) : wpar w (k % (6 * n)) s = wpar w k s := by
  simp only [wpar, code_mod, Nat.mod_mod]

theorem continuous_wcoord (p : ℕ) : Continuous fun q : ℝ × ℝ => wcoord w p q.1 q.2 := by
  unfold wcoord plCurve wpar
  refine continuous_finsetSum _ fun k _ => ?_
  exact (continuous_hat.comp (continuous_snd.sub continuous_const)).mul
    ((continuous_const.add ((continuous_fst.mul continuous_const).div_const _)).pow p)

/-- For `s > 0` the walk vertices of `C_s` are distinct points of the moment curve. -/
theorem mod_eq_of_wpar_eq (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {k l : ℕ}
    (h : wpar w k s = wpar w l s) : k % (6 * n) = l % (6 * n) := by
  have hN : (0 : ℝ) < 6 * n := by positivity
  have ha : ((k % (6 * n) : ℕ) : ℝ) < 6 * n := by
    exact_mod_cast Nat.mod_lt _ (by omega : 0 < 6 * n)
  have hb : ((l % (6 * n) : ℕ) : ℝ) < 6 * n := by
    exact_mod_cast Nat.mod_lt _ (by omega : 0 < 6 * n)
  have ha0 : (0 : ℝ) ≤ ((k % (6 * n) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((l % (6 * n) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold wpar at h
  have e : (code w k : ℝ) - code w l = s * ((l % (6 * n) : ℕ) : ℝ) / (6 * n) -
      s * ((k % (6 * n) : ℕ) : ℝ) / (6 * n) := by linarith
  have key : ((code w k : ℝ) - code w l) * (6 * n) =
      s * (((l % (6 * n) : ℕ) : ℝ) - ((k % (6 * n) : ℕ) : ℝ)) := by
    rw [e]
    field_simp
  have hup : s * (((l % (6 * n) : ℕ) : ℝ) - ((k % (6 * n) : ℕ) : ℝ)) < 6 * n := by
    nlinarith [mul_pos hs0 (by linarith : (0 : ℝ) < 6 * n - (((l % (6 * n) : ℕ) : ℝ) -
      ((k % (6 * n) : ℕ) : ℝ))), mul_nonneg (sub_nonneg.2 hs1) hN.le]
  have hlo : -(6 * n : ℝ) < s * (((l % (6 * n) : ℕ) : ℝ) - ((k % (6 * n) : ℕ) : ℝ)) := by
    nlinarith [mul_pos hs0 (by linarith : (0 : ℝ) < (((l % (6 * n) : ℕ) : ℝ) -
      ((k % (6 * n) : ℕ) : ℝ)) + 6 * n), mul_nonneg (sub_nonneg.2 hs1) hN.le]
  have hc : code w k = code w l := by
    rcases lt_trichotomy (code w k) (code w l) with hlt | heq | hgt
    · have h1 : (code w k : ℝ) + 1 ≤ code w l := by exact_mod_cast hlt
      have : ((code w k : ℝ) - code w l) * (6 * n) ≤ -1 * (6 * n) :=
        mul_le_mul_of_nonneg_right (by linarith) hN.le
      linarith
    · exact heq
    · have h1 : (code w l : ℝ) + 1 ≤ code w k := by exact_mod_cast hgt
      have : 1 * (6 * n) ≤ ((code w k : ℝ) - code w l) * (6 * n) :=
        mul_le_mul_of_nonneg_right (by linarith) hN.le
      linarith
  rw [hc, sub_self, zero_mul] at key
  have hz : ((l % (6 * n) : ℕ) : ℝ) - ((k % (6 * n) : ℕ) : ℝ) = 0 := by
    rcases mul_eq_zero.mp key.symm with h' | h'
    · linarith
    · exact h'
  exact_mod_cast (by linarith : ((k % (6 * n) : ℕ) : ℝ) = ((l % (6 * n) : ℕ) : ℝ))

/-- `C_0` is the walk on the subdivided quotient graph, embedded by straight segments: two points
of the boundary circle with the same image under `C_0` are identified in the model. -/
theorem mk_bpt_eq_of_wcoord_eq (hn : 0 < n) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) (6 * n))
    (hy : y ∈ Icc (0 : ℝ) (6 * n)) (h1 : wcoord w 1 0 x = wcoord w 1 0 y)
    (h2 : wcoord w 2 0 x = wcoord w 2 0 y) (h3 : wcoord w 3 0 x = wcoord w 3 0 y) :
    Polygon.mk w (bpt n x) = Polygon.mk w (bpt n y) := by
  have hN : 0 < 6 * n := by omega
  obtain ⟨k, hk, hk0, hk1⟩ := exists_segment hN hx.1 (by push_cast; exact hx.2)
  obtain ⟨l, hl, hl0, hl1⟩ := exists_segment hN hy.1 (by push_cast; exact hy.2)
  simp only [wcoord, plCurve_eq hk _ hk0 hk1, plCurve_eq hl _ hl0 hl1, wpar_zero,
    pow_one] at h1 h2 h3
  have hab : (code w k : ℝ) ≠ code w (k + 1) := by exact_mod_cast code_ne_succ w hk
  have hcd : (code w l : ℝ) ≠ code w (l + 1) := by exact_mod_cast code_ne_succ w hl
  rcases segment_moment hab hcd h1 h2 h3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact mk_bpt_eq_of_seg_eq w hn hk hl (by exact_mod_cast e1) (by exact_mod_cast e2) hk0 hk1 e3
  · exact mk_bpt_eq_of_seg_rev w hn hk hl (by exact_mod_cast e1) (by exact_mod_cast e2) hk0 hk1
      (by linarith)
  · have hx' : x = ((k : ℕ) : ℝ) := by linarith
    have hy' : y = ((l : ℕ) : ℝ) := by linarith
    rw [hx', hy']
    exact mk_bpt_eq_of_code_eq w hn (by exact_mod_cast e3)
  · have hx' : x = ((k : ℕ) : ℝ) := by linarith
    have hy' : y = ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [hx', hy']
    exact mk_bpt_eq_of_code_eq w hn (by exact_mod_cast e3)
  · have hx' : x = ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hy' : y = ((l : ℕ) : ℝ) := by linarith
    rw [hx', hy']
    exact mk_bpt_eq_of_code_eq w hn (by exact_mod_cast e3)
  · have hx' : x = ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hy' : y = ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [hx', hy']
    exact mk_bpt_eq_of_code_eq w hn (by exact_mod_cast e3)

theorem succ_mod_six {k : ℕ} (hk : k < 6 * n) :
    (k + 1) % (6 * n) = k + 1 ∧ k + 1 < 6 * n ∨ (k + 1) % (6 * n) = 0 ∧ k + 1 = 6 * n := by
  rcases Nat.lt_or_ge (k + 1) (6 * n) with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have e : k + 1 = 6 * n := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

/-- For `0 < s ≤ 1` the closed polygon `C_s` is an embedded closed curve: two parameters in
`[0, 6 n]` with the same image are equal or the two ends of the interval. -/
theorem eq_of_wcoord_eq (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (6 * n)) (hy : y ∈ Icc (0 : ℝ) (6 * n))
    (h1 : wcoord w 1 s x = wcoord w 1 s y) (h2 : wcoord w 2 s x = wcoord w 2 s y)
    (h3 : wcoord w 3 s x = wcoord w 3 s y) :
    x = y ∨ (x = 0 ∧ y = 6 * n) ∨ (x = 6 * n ∧ y = 0) := by
  have hN : 0 < 6 * n := by omega
  obtain ⟨k, hk, hk0, hk1⟩ := exists_segment hN hx.1 (by push_cast; exact hx.2)
  obtain ⟨l, hl, hl0, hl1⟩ := exists_segment hN hy.1 (by push_cast; exact hy.2)
  simp only [wcoord, plCurve_eq hk _ hk0 hk1, plCurve_eq hl _ hl0 hl1, pow_one] at h1 h2 h3
  have hkk := Nat.mod_eq_of_lt hk
  have hll := Nat.mod_eq_of_lt hl
  have hks := succ_mod_six (n := n) hk
  have hls := succ_mod_six (n := n) hl
  have hab : wpar w k s ≠ wpar w (k + 1) s := fun e => by
    have := mod_eq_of_wpar_eq w hn hs0 hs1 e
    omega
  have hcd : wpar w l s ≠ wpar w (l + 1) s := fun e => by
    have := mod_eq_of_wpar_eq w hn hs0 hs1 e
    omega
  rcases segment_moment hab hcd h1 h2 h3 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · have := mod_eq_of_wpar_eq w hn hs0 hs1 e1
    have hkl : k = l := by omega
    subst hkl
    left
    linarith
  · have := mod_eq_of_wpar_eq w hn hs0 hs1 e1
    have := mod_eq_of_wpar_eq w hn hs0 hs1 e2
    omega
  · have := mod_eq_of_wpar_eq w hn hs0 hs1 e3
    have hkl : k = l := by omega
    subst hkl
    left
    linarith
  · have := mod_eq_of_wpar_eq w hn hs0 hs1 e3
    rcases (by omega : k = l + 1 ∨ (k = 0 ∧ l + 1 = 6 * n)) with h | ⟨h, h'⟩
    · left
      have : (k : ℝ) = l + 1 := by exact_mod_cast h
      linarith
    · right; left
      have : (k : ℝ) = 0 := by exact_mod_cast h
      have : (l : ℝ) + 1 = 6 * n := by exact_mod_cast h'
      constructor <;> linarith
  · have := mod_eq_of_wpar_eq w hn hs0 hs1 e3
    rcases (by omega : l = k + 1 ∨ (l = 0 ∧ k + 1 = 6 * n)) with h | ⟨h, h'⟩
    · left
      have : (l : ℝ) = k + 1 := by exact_mod_cast h
      linarith
    · right; right
      have : (l : ℝ) = 0 := by exact_mod_cast h
      have : (k : ℝ) + 1 = 6 * n := by exact_mod_cast h'
      constructor <;> linarith
  · have := mod_eq_of_wpar_eq w hn hs0 hs1 e3
    have hkl : k = l := by omega
    subst hkl
    left
    linarith

/-- The walk numbers along an edge and along its partner agree (in the same or in the reversed
order). -/
theorem code_pair_shift (hn : 0 < n) {i : ℕ} (hi : i < 2 * n) (hb : invN w i = false) :
    ∀ m ≤ 3, code w (3 * i + m) = code w (3 * pairN w i + m) := by
  have hpi := pairN_lt w hi
  intro m hm
  interval_cases m
  · apply code_eq_of_mk_eq w hn (by omega) (by omega) (by omega) (by omega)
    apply mk_bpt_pair' w hn hi (by push_cast; linarith) (by push_cast; linarith)
    rw [hb]
    push_cast
    simp
  · have := code_pair_M w hi (Or.inl rfl)
    rw [hb] at this
    exact (this.trans (by simp)).symm
  · have := code_pair_M w hi (Or.inr rfl)
    rw [hb] at this
    exact (this.trans (by simp)).symm
  · apply code_eq_of_mk_eq w hn (by omega) (by omega) (by omega) (by omega)
    apply mk_bpt_pair' w hn hi (by push_cast; linarith) (by push_cast; linarith)
    rw [hb]
    push_cast
    simp

theorem code_pair_rev (hn : 0 < n) {i : ℕ} (hi : i < 2 * n) (hb : invN w i = true) :
    ∀ m ≤ 3, code w (3 * i + m) = code w (3 * pairN w i + (3 - m)) := by
  have hpi := pairN_lt w hi
  intro m hm
  interval_cases m
  · apply code_eq_of_mk_eq w hn (by omega) (by omega) (by omega) (by omega)
    apply mk_bpt_pair' w hn hi (by push_cast; linarith) (by push_cast; linarith)
    rw [hb]
    push_cast
    simp only [ite_true]
    ring
  · have := code_pair_M w hi (Or.inr rfl)
    rw [hb] at this
    exact (this.trans (by simp)).symm
  · have := code_pair_M w hi (Or.inl rfl)
    rw [hb] at this
    exact (this.trans (by simp)).symm
  · apply code_eq_of_mk_eq w hn (by omega) (by omega) (by omega) (by omega)
    apply mk_bpt_pair' w hn hi (by push_cast; linarith) (by push_cast; linarith)
    rw [hb]
    push_cast
    simp only [ite_true]
    ring

/-- `C_0` respects the identifications of the model. -/
theorem wcoord_pair (hn : 0 < n) (p : ℕ) (i : Fin (2 * n)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    wcoord w p 0 (3 * ((i : ℝ) + τ)) =
      wcoord w p 0 (3 * (((w.pair i : ℕ) : ℝ) + w.partnerParam i τ)) := by
  have hi : (i : ℕ) < 2 * n := i.2
  have hp : ((w.pair i : ℕ)) = pairN w i := (pairN_of_lt w hi).symm
  have hv : w.inv i = invN w i := by rw [invN, dite_eq_left hi]
  rw [hp, EdgePairing.partnerParam, hv]
  have hpi := pairN_lt w hi
  unfold wcoord
  cases hb : invN w i
  · simp only [Bool.false_eq_true, ite_false]
    have e1 : 3 * ((i : ℕ) + τ) = ((3 * (i : ℕ) : ℕ) : ℝ) + 3 * τ := by push_cast; ring
    have e2 : 3 * ((pairN w i : ℝ) + τ) = ((3 * pairN w i : ℕ) : ℝ) + 3 * τ := by
      push_cast; ring
    rw [e1, e2]
    refine plCurve_shift (by omega) (by omega) (fun m hm => ?_) (by linarith [hτ.1])
      (by linarith [hτ.2])
    rw [wpar_zero, wpar_zero, code_pair_shift w hn hi hb m hm]
  · simp only [ite_true]
    have e1 : 3 * ((i : ℕ) + τ) = ((3 * (i : ℕ) : ℕ) : ℝ) + 3 * τ := by push_cast; ring
    have e2 : 3 * ((pairN w i : ℝ) + (1 - τ)) = ((3 * pairN w i : ℕ) : ℝ) + (3 - 3 * τ) := by
      push_cast; ring
    rw [e1, e2]
    refine plCurve_rev (by omega) (by omega) (fun m hm => ?_) (by linarith [hτ.1])
      (by linarith [hτ.2])
    rw [wpar_zero, wpar_zero, code_pair_rev w hn hi hb m hm]

theorem wcoord_wrap (hn : 0 < n) (p : ℕ) (s : ℝ) : wcoord w p s (6 * n) = wcoord w p s 0 := by
  have hN : 0 < 6 * n := by omega
  have hc : ((6 * n - 1 : ℕ) : ℝ) = 6 * n - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold wcoord
  rw [plCurve_eq (k := 0) (x := 0) hN _ (by simp) (by simp),
    plCurve_eq (k := 6 * n - 1) (x := 6 * n) (by omega) _ (by rw [hc]; linarith)
      (by rw [hc]; linarith), hc,
    Nat.sub_add_cancel (by omega), ← wpar_mod w (6 * n), Nat.mod_self]
  ring

/-! ### Polar coordinates and the injection -/

/-- Polar coordinates on the closed disc: the point `r · exp (2 π i x / (6 n))`. -/
def pol (n : ℕ) (r x : ℝ) : ℂ := (r : ℂ) * (bpt n x : ℂ)

theorem norm_pol {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖pol n r x‖ = r := by
  rw [pol, norm_mul, coe_bpt, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-- The rectangle of polar coordinates `[0, 1] × [0, 6 n]`. -/
def rect (n : ℕ) : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * n)

/-- Polar coordinates as a map from the rectangle onto the closed disc. -/
def polR (n : ℕ) (q : rect n) : Disk :=
  ⟨pol n q.1.1 q.1.2, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pol q.2.1.1]
    exact q.2.1.2⟩

theorem continuous_polR (n : ℕ) : Continuous (polR n) := by
  apply Continuous.subtype_mk
  unfold pol
  simp only [coe_bpt]
  fun_prop

theorem polR_surjective (hn : 0 < n) : Surjective (polR n) := by
  intro z
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hπ := Real.pi_pos
  have hN : (0 : ℝ) < 6 * n := by positivity
  have harg1 := Complex.arg_le_pi (z : ℂ)
  have harg0 := Complex.neg_pi_lt_arg (z : ℂ)
  obtain ⟨x, hx0, hx1, m, hm⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 6 * n ∧ ∃ m : ℤ,
      2 * Real.pi * x / (6 * n) = Complex.arg z + m * (2 * Real.pi) := by
    rcases le_or_gt 0 (Complex.arg z) with h | h
    · refine ⟨6 * n * Complex.arg z / (2 * Real.pi), by positivity, ?_, 0, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
      · field_simp
        simp
    · refine ⟨6 * n * (Complex.arg z + 2 * Real.pi) / (2 * Real.pi),
        div_nonneg (mul_nonneg hN.le (by linarith)) (by positivity), ?_, 1, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
      · field_simp
        push_cast
        ring
  refine ⟨⟨(‖(z : ℂ)‖, x), ⟨norm_nonneg _, hz⟩, hx0, hx1⟩, ?_⟩
  apply Subtype.ext
  change pol n ‖(z : ℂ)‖ x = z
  rw [pol, coe_bpt, hm]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ)]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by push_cast; ring⟩

/-- Two points of the rectangle with the same image in the disc: the same radius, and the same
angle unless the radius is `0` or the angles are the two ends `0` and `6 n`. -/
theorem pol_eq_pol (hn : 0 < n) {r x r' x' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hx : x ∈ Icc (0 : ℝ) (6 * n)) (hx' : x' ∈ Icc (0 : ℝ) (6 * n))
    (h : pol n r x = pol n r' x') :
    r = r' ∧ (r = 0 ∨ x = x' ∨ (x = 0 ∧ x' = 6 * n) ∨ (x = 6 * n ∧ x' = 0)) := by
  have hrr : r = r' := by rw [← norm_pol hr x, ← norm_pol hr' x', h]
  subst hrr
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne r 0 with h0 | h0
  · exact Or.inl h0
  right
  have hb : (bpt n x : ℂ) = bpt n x' := mul_left_cancel₀ (by exact_mod_cast h0) h
  rw [coe_bpt, coe_bpt, Complex.exp_eq_exp_iff_exists_int] at hb
  obtain ⟨m, hm⟩ := hb
  have hc : ((2 * Real.pi * x / (6 * n) : ℝ) : ℂ) =
      ((2 * Real.pi * x' / (6 * n) + m * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hm]
    push_cast
    ring
  have hre := Complex.ofReal_injective hc
  have hπ := Real.pi_pos
  have hN : (0 : ℝ) < 6 * n := by positivity
  have he : x = x' + 6 * n * m := by
    have h1 : 2 * Real.pi * x / (6 * n) * (6 * n / (2 * Real.pi)) = x := by field_simp
    have h2 : (2 * Real.pi * x' / (6 * n) + m * (2 * Real.pi)) * (6 * n / (2 * Real.pi)) =
        x' + 6 * n * m := by
      field_simp
    rw [← h1, hre, h2]
  have hm1 : (m : ℝ) ≤ 1 := by nlinarith [hx.1, hx.2, hx'.1, hx'.2]
  have hm2 : (-1 : ℝ) ≤ m := by nlinarith [hx.1, hx.2, hx'.1, hx'.2]
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  interval_cases m
  · right; left
    push_cast at he
    constructor <;> linarith [hx.1, hx'.2]
  · left
    push_cast at he
    linarith
  · right; right
    push_cast at he
    constructor <;> linarith [hx.2, hx'.1]

/-- The injection in polar coordinates: `(r, x) ↦ (r · C_{1 - r} (x), r)`. -/
def walkMap (r x : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[r * wcoord w 1 (1 - r) x, r * wcoord w 2 (1 - r) x, r * wcoord w 3 (1 - r) x, r]

theorem continuous_walkMap : Continuous fun q : ℝ × ℝ => walkMap w q.1 q.2 := by
  have hc : ∀ p, Continuous fun q : ℝ × ℝ => wcoord w p (1 - q.1) q.2 := fun p =>
    (continuous_wcoord w p).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  unfold walkMap
  fun_prop

theorem walkMap_eq_of_pol_eq (hn : 0 < n) {q q' : ℝ × ℝ} (hq : q ∈ rect n) (hq' : q' ∈ rect n)
    (h : pol n q.1 q.2 = pol n q'.1 q'.2) : walkMap w q.1 q.2 = walkMap w q'.1 q'.2 := by
  obtain ⟨⟨hr0, -⟩, hx⟩ := hq
  obtain ⟨⟨hr0', -⟩, hx'⟩ := hq'
  obtain ⟨hrr, h0 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := pol_eq_pol hn hr0 hr0' hx hx' h
  · rw [← hrr, h0]
    simp [walkMap]
  · rw [← hrr, h1]
  · rw [← hrr, h1, h2]
    simp only [walkMap, wcoord_wrap w hn]
  · rw [← hrr, h1, h2]
    simp only [walkMap, wcoord_wrap w hn]

/-- **The injection of a polygon model with `n ≥ 1`.** -/
theorem exists_continuous_injective (hn : 0 < n) :
    ∃ f : Polygon w → EuclideanSpace ℝ (Fin 4), Continuous f ∧ Injective f := by
  have : CompactSpace (rect n) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hsurj := polR_surjective (n := n) hn
  have hquot : Topology.IsQuotientMap (polR n) :=
    Topology.IsQuotientMap.of_surjective_continuous hsurj (continuous_polR n)
  let F : rect n → EuclideanSpace ℝ (Fin 4) := fun q => walkMap w q.1.1 q.1.2
  let fD : Disk → EuclideanSpace ℝ (Fin 4) := fun z => F (Classical.choose (hsurj z))
  have hfD : ∀ q, fD (polR n q) = F q := fun q =>
    walkMap_eq_of_pol_eq w hn (Classical.choose (hsurj (polR n q))).2 q.2
      (congrArg Subtype.val (Classical.choose_spec (hsurj (polR n q))))
  have hcont : Continuous fD := by
    rw [hquot.continuous_iff]
    have : fD ∘ polR n = F := funext hfD
    rw [this]
    exact (continuous_walkMap w).comp continuous_subtype_val
  have hedge : ∀ (i : Fin (2 * n)) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 →
      fD (edgePointDisk n i τ) = walkMap w 1 (3 * ((i : ℝ) + τ)) := by
    intro i τ hτ
    have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
    have hmem : ((1 : ℝ), 3 * ((i : ℝ) + τ)) ∈ rect n :=
      ⟨⟨zero_le_one, le_rfl⟩, mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) hτ.1),
        by linarith [hτ.2]⟩
    have : edgePointDisk n i τ = polR n ⟨_, hmem⟩ := by
      apply Subtype.ext
      simp [polR, pol, edgePointDisk_eq_bpt hn]
    rw [this, hfD]
  have hresp : ∀ x y, PolygonRel w x y → fD x = fD y := by
    rintro _ _ ⟨i, τ, hτ, rfl, rfl⟩
    have hτ' : w.partnerParam i τ ∈ Icc (0 : ℝ) 1 := by
      unfold EdgePairing.partnerParam
      split_ifs
      · exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      · exact hτ
    rw [hedge i τ hτ, hedge (w.pair i) _ hτ']
    simp only [walkMap, sub_self, wcoord_pair w hn _ i hτ]
  refine ⟨Quot.lift fD hresp, Polygon.continuous_lift hcont hresp, ?_⟩
  intro p p' hpp
  obtain ⟨z, rfl⟩ := Polygon.surjective_mk p
  obtain ⟨z', rfl⟩ := Polygon.surjective_mk p'
  obtain ⟨q, rfl⟩ := hsurj z
  obtain ⟨q', rfl⟩ := hsurj z'
  change fD (polR n q) = fD (polR n q') at hpp
  rw [hfD, hfD] at hpp
  obtain ⟨⟨r, x⟩, ⟨hr0, hr1⟩, hx⟩ := q
  obtain ⟨⟨r', x'⟩, ⟨hr0', hr1'⟩, hx'⟩ := q'
  simp only at hr0 hr1 hx hr0' hr1' hx'
  simp only [F, walkMap] at hpp
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hpp
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hpp
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hpp
  have e4 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hpp
  simp at e1 e2 e3 e4
  subst e4
  have hpol : ∀ {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) (6 * n)) (hx' : x' ∈ Icc (0 : ℝ) (6 * n)),
      pol n r x = pol n r x' →
      Polygon.mk w (polR n ⟨(r, x), ⟨hr0, hr1⟩, hx⟩) =
        Polygon.mk w (polR n ⟨(r, x'), ⟨hr0, hr1⟩, hx'⟩) := fun _ _ h => by
    congr 1
    exact Subtype.ext h
  rcases eq_or_lt_of_le hr0 with h0 | h0
  · obtain rfl : r = 0 := h0.symm
    apply hpol hx hx'
    simp [pol]
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · subst h1
    simp only [one_mul, sub_self] at e1 e2 e3
    have hb := mk_bpt_eq_of_wcoord_eq w hn hx hx' e1 e2 e3
    have hz : ∀ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (6 * n)),
        polR n ⟨((1 : ℝ), y), ⟨hr0, hr1⟩, hy⟩ = bpt n y := fun y hy =>
      Subtype.ext (by simp [polR, pol])
    rw [hz x hx, hz x' hx']
    exact hb
  · have e1' := mul_left_cancel₀ h0.ne' e1
    have e2' := mul_left_cancel₀ h0.ne' e2
    have e3' := mul_left_cancel₀ h0.ne' e3
    rcases eq_of_wcoord_eq w hn (by linarith) (by linarith) hx hx' e1' e2' e3' with
      h | ⟨h, h'⟩ | ⟨h, h'⟩
    · subst h
      rfl
    · apply hpol hx hx'
      have hw := bpt_add_mul hn 0 1
      simp only [zero_add, Nat.cast_one, mul_one] at hw
      rw [pol, pol, h, h', hw]
    · apply hpol hx hx'
      have hw := bpt_add_mul hn 0 1
      simp only [zero_add, Nat.cast_one, mul_one] at hw
      rw [pol, pol, h, h', hw]

end ModelInjects

open ModelInjects in
/-- **Every polygon model admits a continuous injection into `ℝ⁴`.** -/
theorem modelInjectsStatement : ModelInjectsStatement := by
  intro n w
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let f : Disk → EuclideanSpace ℝ (Fin 4) := fun z => !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]
    have hresp : ∀ x y, PolygonRel w x y → f x = f y := by
      rintro _ _ ⟨i, -⟩
      exact absurd i.2 (by omega)
    have hf : Continuous f := by fun_prop
    refine ⟨Quot.lift f hresp, Polygon.continuous_lift hf hresp, ?_⟩
    intro p p' hpp
    obtain ⟨z, rfl⟩ := Polygon.surjective_mk p
    obtain ⟨z', rfl⟩ := Polygon.surjective_mk p'
    change f z = f z' at hpp
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hpp
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hpp
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
    congr 1
    exact Subtype.ext (Complex.ext e1 e2)
  · exact exists_continuous_injective w hn

universe u

/-- **Closed surfaces into `ℝ⁴`, given the normal form**: with `SurfaceNormalFormStatement`, every
compact smooth surface without boundary (with any number of components) admits a continuous
injection into `ℝ⁴`. -/
theorem closedSurfaceInjectsStatement_of_surfaceNormalFormStatement
    (hA : SurfaceNormalFormStatement.{u}) : ClosedSurfaceInjectsStatement.{u} :=
  closedSurfaceInjectsStatement_of_statements hA modelInjectsStatement

end TopComb.Surface
