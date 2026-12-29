module

public import TopComb.AntiVietorisRips.Basic
public import TopComb.Rips.Critical.GeoSphere
public import TopComb.Index.BorsukGraph
public import TopComb.Index.CircularColoring

@[expose] public section

/-!
# Graph homomorphisms between Borsuk graphs

The Borsuk graph `Bor(Sⁿ; r)` joins different points of the round sphere `Sⁿ` at angular distance at
least `r` (`TopComb.AntiVietorisRips.Bor`). For `k > n`, `r < π` and `α > π/2` there is no graph
homomorphism `Bor(Sᵏ; r) → Bor(Sⁿ; α)`, continuous or not
(`TopComb.AntiVietorisRips.isEmpty_hom_of_pi_div_two_lt`). For `α > 2π/3` this is Theorem 10.3 of
H. Adams, A. Elchesen, S. Mallick, M. Moy, *Anti-Vietoris–Rips metric thickenings and Borsuk
graphs*, arXiv:2503.08862 (`TopComb.AntiVietorisRips.isEmpty_hom_of_two_pi_div_three_lt`).

The proof is direct. Let `f` be a homomorphism, let `p₁, …, p_m` be a fine net of `Sᵏ`, and let
`w_i(x)` be continuous weights supported in small balls about the `p_i`. The map
`g(x) = Σ w_i(x) f(p_i) ∈ ℝⁿ⁺¹` is continuous. Points `p_i`, `p_j` with `w_i(x) > 0` and
`w_j(-x) > 0` are at distance more than `r`, so `⟨f(p_i), f(p_j)⟩ ≤ cos α < 0` and
`⟨g(x), g(-x)⟩ < 0` for all `x`. This contradicts the Borsuk–Ulam theorem
(`TopComb.AntiVietorisRips.exists_nonneg_inner`).

* `TopComb.AntiVietorisRips.exists_hom_pi_div_two`: for `k ≤ 2n` and `α = π/2` there is a
  homomorphism for all `r` close to `π`. Hence the range `α > π/2` cannot be enlarged for
  `n < k ≤ 2n`.
* `TopComb.AntiVietorisRips.four_le_circularChromaticNumber`: for `k ≥ 2` and `r < π` the circular
  chromatic number of `Bor(Sᵏ; r)` is at least `4`.
* `TopComb.AntiVietorisRips.add_two_le_chromaticNumber` and
  `TopComb.AntiVietorisRips.exists_chromaticNumber_eq`: the chromatic number of `Bor(Sⁿ; r)` is at
  least `n + 2` for `r < π`, and equal to `n + 2` for `r` close to `π` (Section 9.2 of
  arXiv:2503.08862, after L. Lovász and A. M. Raigorodskii).
-/

noncomputable section

open Real Finset TopComb.Rips TopComb.Examples

namespace TopComb.AntiVietorisRips

/-- The Borsuk graph `Bor(Sⁿ; r)`: different points of the sphere `Sⁿ` are adjacent if their angular
distance is at least `r` (arXiv:2503.08862, Section 9.2). -/
abbrev Bor (n : ℕ) (r : ℝ) : SimpleGraph (GeoSphere n) := farGraph (GeoSphere n) r

/-- The scalar product of two points of the round sphere is the cosine of their distance. -/
theorem inner_eq_cos_dist {n : ℕ} (x y : GeoSphere n) :
    inner ℝ x.toSphere.val y.toSphere.val = cos (dist x y) := by
  rw [GeoSphere.dist_eq_theta]
  exact InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (Rips.unit _) (Rips.unit _)

theorem inner_le_cos_iff {n : ℕ} {x y : GeoSphere n} {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ π) :
    inner ℝ x.toSphere.val y.toSphere.val ≤ cos r ↔ r ≤ dist x y := by
  rw [inner_eq_cos_dist]
  exact strictAntiOn_cos.le_iff_ge ⟨dist_nonneg, GeoSphere.dist_le_pi x y⟩ ⟨h0, hr⟩

/-- **The obstruction from the Borsuk–Ulam theorem.** Let `f` be a map from the round sphere `Sᵏ`,
not necessarily continuous, to an inner product space of dimension at most `k`, and let `r < π`.
Then there are different points `x`, `y` at distance at least `r` with `⟨f x, f y⟩ ≥ 0`. -/
theorem exists_nonneg_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E ≤ k) {r : ℝ} (hr : r < π)
    (f : GeoSphere k → E) :
    ∃ x y : GeoSphere k, x ≠ y ∧ r ≤ dist x y ∧ 0 ≤ inner ℝ (f x) (f y) := by
  classical
  by_contra! hneg
  set δ : ℝ := min ((π - r) / 2) (π / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ (π - r) / 2 := min_le_left _ _
  have hδ2 : δ ≤ π / 2 := min_le_right _ _
  obtain ⟨T, -, hTf, hT⟩ := (isCompact_univ (X := GeoSphere k)).finite_cover_balls hδ0
  lift T to Finset (GeoSphere k) using hTf
  let w (p x : GeoSphere k) : ℝ := max 0 (δ - dist x p)
  have hw0 (p x) : 0 ≤ w p x := le_max_left _ _
  have hwpos {p x} (h : 0 < w p x) : dist x p < δ := by
    rcases lt_max_iff.1 h with h | h <;> linarith
  have hex (x : GeoSphere k) : ∃ p ∈ T, 0 < w p x := by
    obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    exact ⟨p, hp, lt_max_of_lt_right (sub_pos.2 h)⟩
  let g (x : GeoSphere k) : E := ∑ p ∈ T, w p x • f p
  have hg : Continuous g := by unfold g w; fun_prop
  have hterm (x p q : GeoSphere k) (hp : 0 < w p x) (hq : 0 < w q (-x)) :
      inner ℝ (f p) (f q) < 0 := by
    have h1 := hwpos hp
    have h2 := hwpos hq
    rw [GeoSphere.dist_neg_left] at h2
    have h3 := dist_triangle x p q
    refine hneg p q (fun he => ?_) (by linarith)
    rw [he, dist_self] at h3
    rw [he] at h1
    linarith
  have hlt (x : GeoSphere k) : inner ℝ (g x) (g (-x)) < 0 := by
    have hs : inner ℝ (g x) (g (-x)) =
        ∑ p ∈ T, ∑ q ∈ T, w p x * (w q (-x) * inner ℝ (f p) (f q)) := by
      rw [sum_inner]
      refine sum_congr rfl fun p _ => ?_
      rw [inner_sum]
      exact sum_congr rfl fun q _ => by rw [real_inner_smul_left, real_inner_smul_right]
    have hle (p q : GeoSphere k) : w p x * (w q (-x) * inner ℝ (f p) (f q)) ≤ 0 := by
      rcases (hw0 p x).eq_or_lt with h | h
      · rw [← h, zero_mul]
      rcases (hw0 q (-x)).eq_or_lt with h' | h'
      · rw [← h', zero_mul, mul_zero]
      exact (mul_neg_of_pos_of_neg h (mul_neg_of_pos_of_neg h' (hterm x p q h h'))).le
    obtain ⟨p, hp, hp0⟩ := hex x
    obtain ⟨q, hq, hq0⟩ := hex (-x)
    rw [hs]
    exact sum_neg' (fun p _ => sum_nonpos fun q _ => hle p q)
      ⟨p, hp, sum_neg' (fun q _ => hle p q)
        ⟨q, hq, mul_neg_of_pos_of_neg hp0 (mul_neg_of_pos_of_neg hq0 (hterm x p q hp0 hq0))⟩⟩
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq_finrank hk
    (f := fun x : Sphere k => g (GeoSphere.ofSphere x))
    (hg.comp (GeoSphere.homeomorph k).symm.continuous)
  have h := hlt (GeoSphere.ofSphere x)
  rw [← GeoSphere.ofSphere_neg,
    ← show g (GeoSphere.ofSphere x) = g (GeoSphere.ofSphere (-x)) from hx]
    at h
  exact h.not_ge real_inner_self_nonneg

/-- A graph homomorphism from `Bor(Sᵏ; r)` with `r < π` to a Borsuk graph `Bor(Sⁿ; α)` of a sphere
of smaller dimension has `α ≤ π/2`. -/
theorem le_pi_div_two_of_hom {k n : ℕ} (hkn : n < k) {r α : ℝ} (hr : r < π)
    (f : Bor k r →g Bor n α) : α ≤ π / 2 := by
  obtain ⟨x, y, hxy, hd, h⟩ := exists_nonneg_inner (E := EuclideanSpace ℝ (Fin (n + 1)))
    (by simpa using hkn) hr fun x => (f x).toSphere.val
  have h1 : α ≤ dist (f x) (f y) := (f.map_adj (farGraph_adj.2 ⟨hxy, hd⟩)).2
  refine h1.trans ?_
  by_contra! h2
  rw [inner_eq_cos_dist] at h
  exact h.not_gt (cos_neg_of_pi_div_two_lt_of_lt h2
    (by linarith [GeoSphere.dist_le_pi (f x) (f y), pi_pos]))

/-- **Nonexistence of graph homomorphisms between Borsuk graphs.** For `k > n`, `r < π` and
`α > π/2` there is no graph homomorphism `Bor(Sᵏ; r) → Bor(Sⁿ; α)`. -/
theorem isEmpty_hom_of_pi_div_two_lt {k n : ℕ} (hkn : n < k) {r α : ℝ} (hr : r < π)
    (hα : π / 2 < α) : IsEmpty (Bor k r →g Bor n α) :=
  ⟨fun f => (le_pi_div_two_of_hom hkn hr f).not_gt hα⟩

/-- **Theorem 10.3 of arXiv:2503.08862**: for all `k > n` and `r < π` there is no graph homomorphism
`Bor(Sᵏ; r) → Bor(Sⁿ; α)` when `α > 2π/3`. -/
theorem isEmpty_hom_of_two_pi_div_three_lt {k n : ℕ} (hkn : n < k) {r α : ℝ} (hr : r < π)
    (hα : 2 * π / 3 < α) : IsEmpty (Bor k r →g Bor n α) :=
  isEmpty_hom_of_pi_div_two_lt hkn hr (by linarith [pi_pos])

/-! ### Comparison with the chordal metric, chromatic numbers -/

/-- For `α < 2` the chordal Borsuk graph with parameter `α` contains `Bor(Sⁿ; r)` if
`r ≥ πα/2`. -/
theorem bor_le_borsukGraph (n : ℕ) {α r : ℝ} (h : π * α / 2 ≤ r) :
    (Bor n r).Adj ≤ fun x y => (borsukGraph n α).Adj x.toSphere y.toSphere := by
  rintro x y ⟨hxy, hd⟩
  refine ⟨hxy, ?_⟩
  have h1 := GeoSphere.theta_le_mul_chord x.toSphere y.toSphere
  rw [GeoSphere.dist_eq_theta] at hd
  have h2 : π / 2 * α ≤ π / 2 * dist x.toSphere y.toSphere := by linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- For `r < π` there is a chordal Borsuk graph with parameter less than `2` in `Bor(Sⁿ; r)`. -/
theorem exists_borsukGraph_le (n : ℕ) {r : ℝ} (hr : r < π) :
    ∃ α < 2, (borsukGraph n α).Adj ≤
      fun x y => (Bor n r).Adj (GeoSphere.ofSphere x) (GeoSphere.ofSphere y) := by
  set s := max r 0
  have hs : s < π := max_lt hr pi_pos
  have hs0 : 0 ≤ s := le_max_right _ _
  refine ⟨2 * sin (s / 2), ?_, ?_⟩
  · have := sin_lt_sin_of_lt_of_le_pi_div_two (x := s / 2) (y := π / 2) (by linarith) le_rfl
      (by linarith)
    rw [sin_pi_div_two] at this
    linarith
  · rintro x y ⟨hxy, hd⟩
    refine ⟨hxy, (le_max_left r 0).trans ?_⟩
    rw [GeoSphere.dist_eq_theta]
    change s ≤ Rips.θ x y
    rw [GeoSphere.chord_eq_two_mul_sin] at hd
    by_contra! hlt
    have h0 : 0 ≤ Rips.θ x y := InnerProductGeometry.angle_nonneg _ _
    have := sin_lt_sin_of_lt_of_le_pi_div_two (x := Rips.θ x y / 2) (y := s / 2) (by linarith)
      (by linarith) (by linarith)
    linarith

/-- For `r < π` the chromatic number of `Bor(Sⁿ; r)` is at least `n + 2` (arXiv:2503.08862,
Section 9.2, after L. Lovász). -/
theorem add_two_le_chromaticNumber (n : ℕ) {r : ℝ} (hr : r < π) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (Bor n r).chromaticNumber := by
  obtain ⟨α, hα, h⟩ := exists_borsukGraph_le n hr
  obtain ⟨X, hX⟩ := BoxComplex.exists_coindexGE_borsukGraph n hα
  let e : borsukGraph n α →g Bor n r := ⟨GeoSphere.ofSphere, fun {x y} hxy => h x y hxy⟩
  exact (BoxComplex.coindexGE_succ_le_chromaticNumber _ hX).trans
    (SimpleGraph.chromaticNumber_mono_of_hom
      (e.comp (SimpleGraph.Embedding.induce _).toHom))

/-- For `r` close to `π` the graph `Bor(Sⁿ; r)` has a proper coloring with `n + 2` colors. -/
theorem exists_colorable (n : ℕ) : ∃ r₀ < π, ∀ r, r₀ ≤ r → (Bor n r).Colorable (n + 2) := by
  obtain ⟨α₀, h0, h⟩ := exists_colorable_borsukGraph n
  refine ⟨π * α₀ / 2, by nlinarith [pi_pos], fun r hr => ?_⟩
  exact (h α₀ le_rfl).of_hom
    (⟨GeoSphere.toSphere, fun {x y} hxy => bor_le_borsukGraph n hr x y hxy⟩ :
      Bor n r →g borsukGraph n α₀)

/-- For `r < π` close to `π` the chromatic number of `Bor(Sⁿ; r)` is `n + 2` (Lemma 9.2 of
arXiv:2503.08862, without the explicit bound for `r`). -/
theorem exists_chromaticNumber_eq (n : ℕ) :
    ∃ r₀ < π, ∀ r, r₀ ≤ r → r < π → (Bor n r).chromaticNumber = (n + 2 : ℕ) := by
  obtain ⟨r₀, h0, h⟩ := exists_colorable n
  exact ⟨r₀, h0, fun r h1 h2 =>
    le_antisymm (h r h1).chromaticNumber_le (add_two_le_chromaticNumber n h2)⟩

/-! ### Homomorphisms at scale `π/2` -/

/-- The `2n + 2` points `±e_i` of `Sⁿ`. -/
def crossPoint (n : ℕ) (p : Fin (n + 1) × Bool) : GeoSphere n :=
  let e : GeoSphere n := GeoSphere.ofSphere ⟨EuclideanSpace.single p.1 1, by simp⟩
  if p.2 then e else -e

theorem coe_crossPoint (n : ℕ) (p : Fin (n + 1) × Bool) : (crossPoint n p).toSphere.val =
    (if p.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 (1 : ℝ) := by
  obtain ⟨i, a⟩ := p
  cases a
  · simp only [crossPoint, GeoSphere.toSphere_neg, Bool.false_eq_true, ↓reduceIte, neg_smul,
      one_smul]
    rfl
  · simp only [crossPoint, ↓reduceIte, one_smul]
    rfl

/-- The points `±e_i` have pairwise angular distances at least `π/2`. -/
theorem pi_div_two_le_dist_crossPoint (n : ℕ) {p q : Fin (n + 1) × Bool} (h : p ≠ q) :
    π / 2 ≤ dist (crossPoint n p) (crossPoint n q) := by
  rw [← inner_le_cos_iff (by positivity) (by linarith [pi_pos]), cos_pi_div_two]
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  have hij : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then (1 : ℝ) else 0 := by
    simp [eq_comm]
  have key : inner ℝ (crossPoint n (i, a)).toSphere.val (crossPoint n (j, b)).toSphere.val =
      (if a then 1 else -1) * (if b then 1 else -1) * if i = j then (1 : ℝ) else 0 := by
    rw [coe_crossPoint, coe_crossPoint, real_inner_smul_left, real_inner_smul_right, hij, mul_assoc]
  rw [key]
  by_cases hi : i = j
  · subst hi
    have hab : a ≠ b := fun hab => h (by rw [hab])
    cases a <;> cases b <;> simp_all
  · simp [hi]

/-- **The bound `π/2` is attained for `k ≤ 2n`**: for `r` close to `π` there is a graph homomorphism
`Bor(Sᵏ; r) → Bor(Sⁿ; π/2)`. The source has a proper coloring with `k + 2 ≤ 2n + 2` colors, and the
points `±e_i` form a clique with `2n + 2` vertices in the target. -/
theorem exists_hom_pi_div_two {k n : ℕ} (hk : k ≤ 2 * n) :
    ∃ r₀ < π, ∀ r, r₀ ≤ r → Nonempty (Bor k r →g Bor n (π / 2)) := by
  obtain ⟨r₀, h0, h⟩ := exists_colorable k
  refine ⟨r₀, h0, fun r hr => ?_⟩
  obtain ⟨c⟩ := h r hr
  have hcard : Fintype.card (Fin (k + 2)) ≤ Fintype.card (Fin (n + 1) × Bool) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨⟨fun x => crossPoint n (e (c x)), fun {x y} hxy => ?_⟩⟩
  have hne : e (c x) ≠ e (c y) := fun he => c.valid hxy (e.injective he)
  have hd := pi_div_two_le_dist_crossPoint n hne
  exact farGraph_adj.2 ⟨fun he => by rw [he, dist_self] at hd; linarith [pi_pos], hd⟩

/-- For `n < k ≤ 2n` the supremum of the scales `α` for which there are graph homomorphisms
`Bor(Sᵏ; r) → Bor(Sⁿ; α)` is `π/2`, for all `r < π` close to `π`. -/
theorem exists_forall_nonempty_hom_iff {k n : ℕ} (hnk : n < k) (hk : k ≤ 2 * n) :
    ∃ r₀ < π, ∀ r, r₀ ≤ r → r < π → ∀ α, Nonempty (Bor k r →g Bor n α) ↔ α ≤ π / 2 := by
  obtain ⟨r₀, h0, h⟩ := exists_hom_pi_div_two hk
  refine ⟨r₀, h0, fun r h1 h2 α => ⟨fun ⟨f⟩ => le_pi_div_two_of_hom hnk h2 f, fun hα => ?_⟩⟩
  obtain ⟨f⟩ := h r h1
  exact ⟨(SimpleGraph.Hom.ofLE (farGraph_anti hα)).comp f⟩

/-! ### Circular chromatic numbers -/

/-- The distance of two points of `ℝ/πℤ` in terms of scalar products of the doubled angles. -/
theorem exists_circlePoint : ∃ e : AddCircle π → EuclideanSpace ℝ (Fin 2),
    ∀ a b, inner ℝ (e a) (e b) = cos (2 * dist a b) := by
  choose ρ hρ using fun a : AddCircle π => QuotientAddGroup.mk_surjective a
  refine ⟨fun a => !₂[cos (2 * ρ a), sin (2 * ρ a)], fun a b => ?_⟩
  have h1 : inner ℝ (!₂[cos (2 * ρ a), sin (2 * ρ a)] : EuclideanSpace ℝ (Fin 2))
      !₂[cos (2 * ρ b), sin (2 * ρ b)] = cos (2 * (ρ a - ρ b)) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, cos_sub]
    ring
  rw [h1]
  have h2 : dist a b = |ρ a - ρ b - round (π⁻¹ * (ρ a - ρ b)) * π| := by
    rw [dist_eq_norm, ← hρ a, ← hρ b, hρ, hρ]
    have := AddCircle.norm_eq (p := π) (x := ρ a - ρ b)
    rw [← this, ← hρ a, ← hρ b]
    simp [hρ]
  rw [h2, ← abs_two, ← abs_mul, cos_abs]
  have h3 : 2 * (ρ a - ρ b - round (π⁻¹ * (ρ a - ρ b)) * π) =
      2 * (ρ a - ρ b) - (round (π⁻¹ * (ρ a - ρ b)) : ℤ) * (2 * π) := by ring
  rw [abs_two, h3, cos_sub_int_mul_two_pi]

/-- **The circular chromatic number of Borsuk graphs**: for `k ≥ 2` and `r < π` the circular
chromatic number of `Bor(Sᵏ; r)` is at least `4`. By Lemma 9.3 of arXiv:2503.08862 the circular
colorings are the graph homomorphisms to the Borsuk graphs of the circle. -/
theorem four_le_circularChromaticNumber {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr : r < π) :
    4 ≤ circularChromaticNumber (Bor k r) := by
  obtain ⟨m, ⟨c⟩⟩ := exists_colorable_farGraph (X := GeoSphere k) hr0
  have hm : 0 < m := (Nat.zero_le _).trans_lt (c (Classical.arbitrary _)).2
  refine le_csInf ⟨m, by exact_mod_cast hm, _, isCircularColoring_of_coloring c⟩ ?_
  rintro s ⟨hs, f, hf⟩
  obtain ⟨e, he⟩ := exists_circlePoint
  obtain ⟨x, y, hxy, hd, h⟩ := exists_nonneg_inner (E := EuclideanSpace ℝ (Fin 2))
    (by simpa using hk) hr fun x => e (f x)
  rw [he] at h
  have h1 := hf x y (farGraph_adj.2 ⟨hxy, hd⟩)
  have h2 : dist (f x) (f y) ≤ π / 2 := by
    rw [dist_eq_norm]
    simpa [abs_of_pos pi_pos] using AddCircle.norm_le_half_period π pi_ne_zero (x := f x - f y)
  have h3 : dist (f x) (f y) ≤ π / 4 := by
    by_contra! h3
    exact h.not_gt (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos]))
  have h4 : π / s ≤ π / 4 := h1.trans h3
  exact (div_le_div_iff_of_pos_left pi_pos hs (by norm_num)).1 h4

end TopComb.AntiVietorisRips
