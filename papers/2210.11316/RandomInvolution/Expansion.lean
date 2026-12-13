module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TopComb.LinAlg.BiluLinial
public import TopComb.Simplicial.Garland

@[expose] public section

/-!
# Theorem 23: spectral expansion of bipartite graphs from discrepancy

Theorem 23 of arXiv:2210.11316. Let `G` be a finite graph, bipartite with sides `X` and
`Y = Xᶜ`, with `d̄` and `c̄` the average degrees on `X` and on `Y`, and suppose that for all
`U ⊆ X`, `W ⊆ Y`, `|e(U, W) − |U| |W| c̄ / |X|| ≤ ε √(|U| |W|)`. Let `D` be the degree matrix and
`A` the adjacency matrix. For every vector `g` orthogonal to `D^{1/2} 1_X` and `D^{1/2} 1_Y`,

`|⟨D^{-1/2} A D^{-1/2} g, g⟩| ≤ λ ‖g‖²` with
`λ = ε (130 + 64 log₂(K/ε)) / δ(G) + 2 σ_X σ_Y / (δ(X) δ(Y))`,

where `K = Δ(G) + d̄ + c̄`, `σ_X`, `σ_Y` are the standard deviations of the degrees on `X` and on
`Y`, and `Δ`, `δ` are the largest and smallest degrees (`theorem_23`, for `0 < ε ≤ K`; any
upper bound for `Δ` and any positive lower bounds for the `δ`s may be used). Consequently every
eigenvalue `ν` of the normalized Laplacian `I − D^{-1/2} A D^{-1/2}` with an eigenvector
orthogonal to `D^{1/2} 1_X` and `D^{1/2} 1_Y` (when `G` is connected: every eigenvalue but the
trivial `0` and `2`) has `|1 − ν| ≤ λ` (`theorem_23_eigenvalue`), and `G` has spectral gap at
least `1 − λ`, `TopComb.Spectral.HasGap G (1 − λ)` (`theorem_23_hasGap`; the direction of the
eigenvalue `2`, the function `1_X − 1_Y`, only increases the energy). The bound for an arbitrary
number `t` of dyadic levels in Theorem 22,
`λ_t = (64 ε (t + 1) + 2 K / 2ᵗ) / δ(G) + 2 σ_X σ_Y / (δ(X) δ(Y))`, needs no relation between `ε`
and `K` (`theorem_23_quadForm`).

The proof is the paper's: Theorem 22 (`TopComb.BiluLinial.abs_quadForm_le`) applied to
`A − Ā`, where `Ā` is the expectation matrix, `Ā_{xy} = Ā_{yx} = c̄ / |X| = d̄ / |Y|` for
`x ∈ X`, `y ∈ Y`; it has zero diagonal, row `ℓ₁`-norms at most `K` and discrepancy `2ε`. The rank
two part `Ā` is bounded by Cauchy–Schwarz and the orthogonality of `g`.
-/

noncomputable section

open Finset TopComb.BiluLinial

namespace RandomInvolution.Expansion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency matrix of `G`, with real entries. -/
def adj (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The degree of a vertex, as a real number. -/
def deg (v : V) : ℝ := G.degree v

/-- The number `e(U, W)` of pairs `(u, w) ∈ U × W` of adjacent vertices. -/
def edges (U W : Finset V) : ℝ := ∑ u ∈ U, ∑ w ∈ W, adj G u w

/-- The average degree of the vertices of `S`. -/
def avgDeg (S : Finset V) : ℝ := (∑ v ∈ S, deg G v) / #S

/-- The standard deviation of the degrees of the vertices of `S`. -/
def stdDev (S : Finset V) : ℝ := √((∑ v ∈ S, (deg G v - avgDeg G S) ^ 2) / #S)

/-- The quadratic form `⟨D^{-1/2} A D^{-1/2} g, g⟩` of the normalized adjacency matrix. -/
def normAdjForm (g : V → ℝ) : ℝ :=
  ∑ u, ∑ v, g u / √(deg G u) * adj G u v * (g v / √(deg G v))

/-- `G` is bipartite with sides `X` and `Xᶜ`. -/
def IsBipartition (X : Finset V) : Prop := ∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)

variable {G}

omit [Fintype V] [DecidableEq V] in
theorem adj_comm (u v : V) : adj G u v = adj G v u := by
  simp [adj, G.adj_comm]

omit [Fintype V] [DecidableEq V] in
theorem adj_self (u : V) : adj G u u = 0 := by simp [adj]

omit [Fintype V] [DecidableEq V] in
theorem adj_nonneg (u v : V) : 0 ≤ adj G u v := by
  unfold adj; split_ifs <;> norm_num

omit [DecidableEq V] in
theorem deg_eq_sum (u : V) : deg G u = ∑ v, adj G u v := by
  simp [deg, adj, G.neighborFinset_eq_filter (v := u), ← G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
theorem deg_nonneg (u : V) : 0 ≤ deg G u := Nat.cast_nonneg _

omit [Fintype V] in
theorem adj_eq_zero_of_mem {X : Finset V} (hX : IsBipartition G X) {u v : V}
    (h : u ∈ X ↔ v ∈ X) : adj G u v = 0 := by
  unfold adj
  split_ifs with huv
  · exfalso
    have := hX u v huv
    tauto
  · rfl

/-- In a bipartite graph the degrees on the two sides have the same sum, `e(X, Y)`. -/
theorem sum_deg_eq_edges {X : Finset V} (hX : IsBipartition G X) :
    ∑ u ∈ X, deg G u = edges G X Xᶜ ∧ ∑ u ∈ Xᶜ, deg G u = edges G X Xᶜ := by
  have h1 : ∀ S : Finset V, ∀ u, ∑ v, adj G u v = ∑ v ∈ S, adj G u v + ∑ v ∈ Sᶜ, adj G u v :=
    fun S u => (sum_add_sum_compl S _).symm
  constructor
  · unfold edges
    refine sum_congr rfl fun u hu => ?_
    rw [deg_eq_sum, h1 X, sum_eq_zero fun v hv => adj_eq_zero_of_mem hX (by simp_all), zero_add]
  · unfold edges
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [deg_eq_sum, h1 X, add_eq_left.2 (sum_eq_zero fun v hv => adj_eq_zero_of_mem hX
      (by simp_all)), sum_congr rfl fun v _ => adj_comm u v]

/-- The expectation matrix `Ā`: `p` on `X × Xᶜ` and on `Xᶜ × X`, zero elsewhere. -/
def expAdj (X : Finset V) (p : ℝ) (u v : V) : ℝ :=
  p * ((if u ∈ X then 1 else 0) * (if v ∈ X then 0 else 1) +
    (if u ∈ X then 0 else 1) * (if v ∈ X then 1 else 0))

omit [Fintype V] in
theorem expAdj_comm (X : Finset V) (p : ℝ) (u v : V) : expAdj X p u v = expAdj X p v u := by
  unfold expAdj; ring

omit [Fintype V] in
theorem expAdj_eq_zero (X : Finset V) (p : ℝ) {u v : V} (h : u ∈ X ↔ v ∈ X) :
    expAdj X p u v = 0 := by
  unfold expAdj; by_cases hu : u ∈ X <;> simp_all

omit [Fintype V] in
theorem expAdj_eq (X : Finset V) (p : ℝ) {u v : V} (h : u ∈ X ↔ v ∉ X) :
    expAdj X p u v = p := by
  unfold expAdj; by_cases hu : u ∈ X <;> simp_all

/-- The quadratic form of `Ā` is `2 p (∑_X x) (∑_{Xᶜ} x)`. -/
theorem quadForm_expAdj (X : Finset V) (p : ℝ) (x : V → ℝ) :
    ∑ u, ∑ v, x u * expAdj X p u v * x v =
      2 * p * (∑ v ∈ X, x v) * ∑ v ∈ Xᶜ, x v := by
  set a : V → ℝ := fun v => x v * (if v ∈ X then 1 else 0) with ha
  set b : V → ℝ := fun v => x v * (if v ∈ X then 0 else 1) with hb
  have h1 : ∑ v ∈ X, x v = ∑ v, a v := by
    simp [ha, mul_ite, sum_ite_mem]
  have h2 : ∑ v ∈ Xᶜ, x v = ∑ v, b v := by
    rw [← sum_add_sum_compl X b, sum_eq_zero (s := X) fun v hv => by simp [hb, hv], zero_add]
    exact sum_congr rfl fun v hv => by simp [hb, mem_compl.1 hv]
  have key : ∀ u v, x u * expAdj X p u v * x v = p * (a u * b v) + p * (b u * a v) := by
    intro u v
    simp only [ha, hb, expAdj]
    ring
  rw [h1, h2]
  simp only [key, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The row sums of `|Ā|`. -/
theorem sum_abs_expAdj (X : Finset V) {p : ℝ} (hp : 0 ≤ p) (u : V) :
    ∑ v, |expAdj X p u v| = p * if u ∈ X then (#Xᶜ : ℝ) else #X := by
  rw [← sum_add_sum_compl X]
  by_cases hu : u ∈ X
  · rw [sum_eq_zero fun v hv => by rw [expAdj_eq_zero X p (by simp_all), abs_zero],
      sum_congr rfl fun v hv => by rw [expAdj_eq X p (by simp_all), abs_of_nonneg hp]]
    simp [hu, mul_comm]
  · rw [sum_congr rfl fun v hv => by rw [expAdj_eq X p (by simp_all), abs_of_nonneg hp],
      sum_eq_zero (s := Xᶜ) fun v hv => by rw [expAdj_eq_zero X p (by simp_all), abs_zero]]
    simp [hu, mul_comm]

omit [Fintype V] in
/-- A double sum of a function vanishing on pairs on the same side splits into the two
cross terms. -/
theorem sum_sum_split (X U W : Finset V) (f : V → V → ℝ)
    (hf : ∀ u v, (u ∈ X ↔ v ∈ X) → f u v = 0) :
    ∑ u ∈ U, ∑ w ∈ W, f u w =
      ∑ u ∈ U.filter (· ∈ X), ∑ w ∈ W.filter (· ∉ X), f u w +
        ∑ u ∈ U.filter (· ∉ X), ∑ w ∈ W.filter (· ∈ X), f u w := by
  rw [← sum_filter_add_sum_filter_not U (· ∈ X)]
  congr 1 <;> refine sum_congr rfl fun u hu => ?_ <;>
    rw [← sum_filter_add_sum_filter_not W (· ∈ X)]
  · rw [sum_eq_zero (s := W.filter (· ∈ X)) (fun w hw => hf u w (by simp_all)), zero_add]
  · rw [sum_eq_zero (s := W.filter (· ∉ X)) (fun w hw => hf u w (by simp_all)), add_zero]

omit [Fintype V] in
theorem sqrt_mul_add_sqrt_mul_le (U W : Finset V) (X : Finset V) :
    √((#(U.filter (· ∈ X)) : ℝ) * #(W.filter (· ∉ X))) +
        √((#(W.filter (· ∈ X)) : ℝ) * #(U.filter (· ∉ X))) ≤ 2 * √((#U : ℝ) * #W) := by
  have h1 := sqrt_card_mul_le (filter_subset (· ∈ X) U) (filter_subset (· ∉ X) W)
  have h2 := sqrt_card_mul_le (filter_subset (· ∉ X) U) (filter_subset (· ∈ X) W)
  rw [mul_comm] at h2
  linarith

/-- **The discrepancy of `A − Ā`.** If `|e(U, W) − |U| |W| p| ≤ ε √(|U| |W|)` for `U ⊆ X`,
`W ⊆ Xᶜ`, then `A − Ā` has discrepancy `2ε` in the sense of Bilu–Linial. -/
theorem disc_adj_sub_expAdj {X : Finset V} (hX : IsBipartition G X) {p ε : ℝ}
    (hdisc : ∀ U ⊆ X, ∀ W ⊆ Xᶜ, |edges G U W - #U * #W * p| ≤ ε * √((#U : ℝ) * #W))
    (hε : 0 ≤ ε) : Disc (fun u v => adj G u v - expAdj X p u v) (2 * ε) := by
  intro U W _
  rw [sum_sum_split X U W _ fun u v h => by
    rw [adj_eq_zero_of_mem hX h, expAdj_eq_zero X p h, sub_zero]]
  have e1 : ∑ u ∈ U.filter (· ∈ X), ∑ w ∈ W.filter (· ∉ X), (adj G u w - expAdj X p u w) =
      edges G (U.filter (· ∈ X)) (W.filter (· ∉ X)) -
        #(U.filter (· ∈ X)) * #(W.filter (· ∉ X)) * p := by
    unfold edges
    rw [sum_congr rfl fun u hu => sum_congr rfl fun w hw => by
      rw [expAdj_eq X p (by simp_all)]]
    simp [sum_sub_distrib]
    ring
  have e2 : ∑ u ∈ U.filter (· ∉ X), ∑ w ∈ W.filter (· ∈ X), (adj G u w - expAdj X p u w) =
      edges G (W.filter (· ∈ X)) (U.filter (· ∉ X)) -
        #(W.filter (· ∈ X)) * #(U.filter (· ∉ X)) * p := by
    unfold edges
    rw [sum_congr rfl fun u hu => sum_congr rfl fun w hw => by
      rw [expAdj_eq X p (by simp_all), adj_comm u w], sum_comm]
    simp [sum_sub_distrib]
    ring
  rw [e1, e2]
  have h1 := hdisc (U.filter (· ∈ X)) (fun v hv => (mem_filter.1 hv).2) (W.filter (· ∉ X))
    (fun v hv => mem_compl.2 (mem_filter.1 hv).2)
  have h2 := hdisc (W.filter (· ∈ X)) (fun v hv => (mem_filter.1 hv).2) (U.filter (· ∉ X))
    (fun v hv => mem_compl.2 (mem_filter.1 hv).2)
  have h3 := mul_le_mul_of_nonneg_left (sqrt_mul_add_sqrt_mul_le U W X) hε
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ ≤ 2 * ε * √((#U : ℝ) * #W) := by linarith

omit [DecidableEq V] in
/-- **The rank-two part, one side.** If `δ_S > 0` bounds the degrees on `S` from below and
`∑_{v ∈ S} g_v √(deg v) = 0`, then
`(∑_{v ∈ S} g_v / √(deg v))² ≤ ‖g‖² ∑_{v ∈ S} (deg v − d̄_S)² / (d̄_S² δ_S)`. -/
theorem sq_sum_div_sqrt_le {S : Finset V} {δS : ℝ} (hδS : 0 < δS)
    (hdeg : ∀ v ∈ S, δS ≤ deg G v) (hd : 0 < avgDeg G S) (g : V → ℝ)
    (hg : ∑ v ∈ S, g v * √(deg G v) = 0) :
    (∑ v ∈ S, g v / √(deg G v)) ^ 2 ≤
      (∑ v, g v ^ 2) * ((∑ v ∈ S, (deg G v - avgDeg G S) ^ 2) / (avgDeg G S ^ 2 * δS)) := by
  set d := avgDeg G S
  have hw : ∑ v ∈ S, g v / √(deg G v) =
      ∑ v ∈ S, g v * ((d - deg G v) / (d * √(deg G v))) := by
    have : ∑ v ∈ S, g v / √(deg G v) =
        ∑ v ∈ S, g v / √(deg G v) - (∑ v ∈ S, g v * √(deg G v)) / d := by
      rw [hg, zero_div, sub_zero]
    rw [this, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv0 : 0 < deg G v := hδS.trans_le (hdeg v hv)
    have hs : 0 < √(deg G v) := Real.sqrt_pos.2 hv0
    field_simp
    rw [Real.sq_sqrt hv0.le]
  rw [hw]
  refine (sum_mul_sq_le_sq_mul_sq S g _).trans ?_
  refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
  · rw [sum_div]
    refine sum_le_sum fun v hv => ?_
    have hv0 : 0 < deg G v := hδS.trans_le (hdeg v hv)
    rw [div_pow, mul_pow, Real.sq_sqrt hv0.le, show (d - deg G v) ^ 2 = (deg G v - d) ^ 2 by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (hdeg v hv) (sq_nonneg _))

/-- The arithmetic that combines the two one-sided bounds. -/
theorem abs_two_mul_le {p E nX nY a b G2 VX VY δX δY : ℝ} (hnX : 0 < nX) (hnY : 0 < nY)
    (hE : 0 < E) (hδX : 0 < δX) (hδY : 0 < δY) (hX : δX * nX ≤ E) (hY : δY * nY ≤ E)
    (hG2 : 0 ≤ G2) (hVX : 0 ≤ VX) (hVY : 0 ≤ VY) (hp : p = E / (nX * nY))
    (ha : a ^ 2 ≤ G2 * (VX / ((E / nX) ^ 2 * δX)))
    (hb : b ^ 2 ≤ G2 * (VY / ((E / nY) ^ 2 * δY))) :
    |2 * p * a * b| ≤ 2 * (√(VX / nX) * √(VY / nY)) / (δX * δY) * G2 := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have hr : (2 * (√(VX / nX) * √(VY / nY)) / (δX * δY) * G2) ^ 2 =
      4 * G2 ^ 2 * VX * VY / (nX * nY * δX ^ 2 * δY ^ 2) := by
    rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h1 : (2 * p * a * b) ^ 2 ≤
      4 * p ^ 2 * (G2 * (VX / ((E / nX) ^ 2 * δX))) * (G2 * (VY / ((E / nY) ^ 2 * δY))) := by
    rw [show (2 * p * a * b) ^ 2 = 4 * p ^ 2 * a ^ 2 * b ^ 2 by ring]
    gcongr
  have h2 : 4 * p ^ 2 * (G2 * (VX / ((E / nX) ^ 2 * δX))) * (G2 * (VY / ((E / nY) ^ 2 * δY))) =
      4 * G2 ^ 2 * VX * VY / (E ^ 2 * δX * δY) := by
    rw [hp]
    field_simp
  rw [hr]
  refine h1.trans (h2.le.trans ?_)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have : (δX * nX) * (δY * nY) ≤ E * E := mul_le_mul hX hY (by positivity) hE.le
  have h3 : nX * nY * δX ^ 2 * δY ^ 2 = ((δX * nX) * (δY * nY)) * (δX * δY) := by ring
  rw [h3, show E ^ 2 * δX * δY = (E * E) * (δX * δY) by ring]
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Theorem 23, for any number `t` of dyadic levels.** Let `G` be bipartite with sides `X`,
`Xᶜ`, both nonempty, with degrees at most `Δ`, at least `δ > 0`, at least `δX > 0` on `X` and at
least `δY > 0` on `Xᶜ`, and suppose `|e(U, W) − |U| |W| c̄ / |X|| ≤ ε √(|U| |W|)` for `U ⊆ X`,
`W ⊆ Xᶜ`. Then for `g` orthogonal to `D^{1/2} 1_X` and `D^{1/2} 1_Y`,
`|⟨D^{-1/2} A D^{-1/2} g, g⟩| ≤ ((64 ε (t + 1) + 2 K / 2ᵗ) / δ + 2 σ_X σ_Y / (δX δY)) ‖g‖²`
with `K = Δ + d̄ + c̄`. -/
theorem theorem_23_quadForm {X : Finset V} (hX : IsBipartition G X) (hXne : X.Nonempty)
    (hYne : Xᶜ.Nonempty) {Δ δ δX δY ε : ℝ} (hΔ : ∀ v, deg G v ≤ Δ) (hδ : 0 < δ)
    (hδle : ∀ v, δ ≤ deg G v) (hδX : 0 < δX) (hδXle : ∀ v ∈ X, δX ≤ deg G v) (hδY : 0 < δY)
    (hδYle : ∀ v ∈ Xᶜ, δY ≤ deg G v) (hε : 0 ≤ ε)
    (hdisc : ∀ U ⊆ X, ∀ W ⊆ Xᶜ,
      |edges G U W - #U * #W * avgDeg G Xᶜ / #X| ≤ ε * √((#U : ℝ) * #W))
    (g : V → ℝ) (hgX : ∑ v ∈ X, g v * √(deg G v) = 0) (hgY : ∑ v ∈ Xᶜ, g v * √(deg G v) = 0)
    (t : ℕ) :
    |normAdjForm G g| ≤
      ((64 * ε * (t + 1) + 2 * (Δ + avgDeg G X + avgDeg G Xᶜ) / 2 ^ t) / δ +
        2 * stdDev G X * stdDev G Xᶜ / (δX * δY)) * ∑ v, g v ^ 2 := by
  set E := edges G X Xᶜ
  set nX : ℝ := ((#X : ℕ) : ℝ) with hnXdef
  set nY : ℝ := ((#Xᶜ : ℕ) : ℝ) with hnYdef
  have hnX : 0 < nX := by simpa [nX] using hXne.card_pos
  have hnY : 0 < nY := by simpa [nY] using hYne.card_pos
  obtain ⟨hsX, hsY⟩ := sum_deg_eq_edges hX
  have hlow : ∀ (S : Finset V) (c : ℝ), (∀ v ∈ S, c ≤ deg G v) → c * #S ≤ ∑ v ∈ S, deg G v :=
    fun S c h => by
      have := sum_le_sum h
      simpa [mul_comm] using this
  have hEX : δX * nX ≤ E := by
    have := hlow X δX hδXle
    rwa [hsX] at this
  have hEY : δY * nY ≤ E := by
    have := hlow Xᶜ δY hδYle
    rwa [hsY] at this
  have hE : 0 < E := (mul_pos hδX hnX).trans_le hEX
  have hdX : avgDeg G X = E / nX := by rw [avgDeg, hsX]
  have hdY : avgDeg G Xᶜ = E / nY := by rw [avgDeg, hsY]
  set p := avgDeg G Xᶜ / nX with hp
  have hp' : p = E / (nX * nY) := by rw [hp, hdY]; field_simp
  have hp0 : 0 ≤ p := by rw [hp']; positivity
  -- the matrix `A − Ā`
  set M : V → V → ℝ := fun u v => adj G u v - expAdj X p u v with hM
  set K := Δ + avgDeg G X + avgDeg G Xᶜ
  have hsymm : ∀ u v, M u v = M v u := fun u v => by
    simp only [hM, adj_comm u v, expAdj_comm X p u v]
  have hdiag : ∀ u, |M u u| ≤ 0 := fun u => by
    simp [hM, adj_self, expAdj_eq_zero X p (Iff.rfl : u ∈ X ↔ u ∈ X)]
  have hrow : ∀ u, ∑ v, |M u v| ≤ K := fun u => by
    have h1 : ∑ v, |M u v| ≤ ∑ v, adj G u v + ∑ v, |expAdj X p u v| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      calc |M u v| ≤ |adj G u v| + |expAdj X p u v| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (adj_nonneg u v)]
    rw [← deg_eq_sum, sum_abs_expAdj X hp0] at h1
    have h2 : p * (if u ∈ X then nY else nX) ≤ avgDeg G X + avgDeg G Xᶜ := by
      have hX0 : 0 ≤ avgDeg G X := by rw [hdX]; positivity
      have hY0 : 0 ≤ avgDeg G Xᶜ := by rw [hdY]; positivity
      split_ifs
      · have : p * nY = avgDeg G X := by rw [hp', hdX]; field_simp
        linarith
      · have : p * nX = avgDeg G Xᶜ := by rw [hp]; field_simp
        linarith
    have := hΔ u
    simp only [K]
    linarith
  have hdisc' : ∀ U ⊆ X, ∀ W ⊆ Xᶜ, |edges G U W - #U * #W * p| ≤ ε * √((#U : ℝ) * #W) :=
    fun U hU W hW => by
      have := hdisc U hU W hW
      rwa [mul_div_assoc] at this
  have hD := disc_adj_sub_expAdj hX hdisc' hε
  -- the vector `D^{-1/2} g`
  set x : V → ℝ := fun v => g v / √(deg G v) with hx
  have hBL := abs_quadForm_le hsymm hrow hdiag hD (by positivity) x t
  have hG2 : 0 ≤ ∑ v, g v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hx2 : ∑ v, x v ^ 2 ≤ (∑ v, g v ^ 2) / δ := by
    rw [sum_div]
    refine sum_le_sum fun v _ => ?_
    have hv0 : 0 < deg G v := hδ.trans_le (hδle v)
    rw [hx, div_pow, Real.sq_sqrt hv0.le]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hδ (hδle v)
  have hsplit : normAdjForm G g =
      ∑ u, ∑ v, x u * M u v * x v + ∑ u, ∑ v, x u * expAdj X p u v * x v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hx, hM]
    ring
  rw [quadForm_expAdj] at hsplit
  -- the rank-two part
  have hdXpos : 0 < avgDeg G X := by rw [hdX]; positivity
  have hdYpos : 0 < avgDeg G Xᶜ := by rw [hdY]; positivity
  have ha := sq_sum_div_sqrt_le hδX hδXle hdXpos g hgX
  have hb := sq_sum_div_sqrt_le hδY hδYle hdYpos g hgY
  rw [hdX] at ha
  rw [hdY] at hb
  have hrank := abs_two_mul_le hnX hnY hE hδX hδY hEX hEY hG2
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) hp' ha hb
  have hσ : stdDev G X * stdDev G Xᶜ =
      √((∑ v ∈ X, (deg G v - E / nX) ^ 2) / nX) * √((∑ v ∈ Xᶜ, (deg G v - E / nY) ^ 2) / nY) := by
    rw [stdDev, stdDev, hdX, hdY]
  -- combine
  have hC : 0 ≤ 0 + 32 * (2 * ε) * (t + 1) + 2 * K / 2 ^ t := by
    have hK : 0 ≤ K := by
      obtain ⟨v, -⟩ := hXne
      have h0 : 0 ≤ Δ := (deg_nonneg v).trans (hΔ v)
      have h1 : 0 ≤ E / nX := by positivity
      have h2 : 0 ≤ E / nY := by positivity
      simp only [K]
      rw [hdX, hdY]
      linarith
    positivity
  have hBL' : |∑ u, ∑ v, x u * M u v * x v| ≤
      (64 * ε * (t + 1) + 2 * K / 2 ^ t) / δ * ∑ v, g v ^ 2 := by
    refine hBL.trans (le_trans (mul_le_mul_of_nonneg_left hx2 hC) (le_of_eq ?_))
    ring
  rw [hsplit, add_mul]
  refine (abs_add_le _ _).trans (add_le_add hBL' ?_)
  rw [mul_assoc (2 : ℝ) (stdDev G X) (stdDev G Xᶜ), hσ]
  exact hrank

/-- **Theorem 23.** Under the hypotheses of `theorem_23_quadForm`, for `0 < ε ≤ K`,
`K = Δ + d̄ + c̄`, and `g` orthogonal to `D^{1/2} 1_X` and `D^{1/2} 1_Y`,
`|⟨D^{-1/2} A D^{-1/2} g, g⟩| ≤ (ε (130 + 64 log₂(K/ε)) / δ + 2 σ_X σ_Y / (δX δY)) ‖g‖²`. -/
theorem theorem_23 {X : Finset V} (hX : IsBipartition G X) (hXne : X.Nonempty)
    (hYne : Xᶜ.Nonempty) {Δ δ δX δY ε : ℝ} (hΔ : ∀ v, deg G v ≤ Δ) (hδ : 0 < δ)
    (hδle : ∀ v, δ ≤ deg G v) (hδX : 0 < δX) (hδXle : ∀ v ∈ X, δX ≤ deg G v) (hδY : 0 < δY)
    (hδYle : ∀ v ∈ Xᶜ, δY ≤ deg G v) (hε : 0 < ε) (hεK : ε ≤ Δ + avgDeg G X + avgDeg G Xᶜ)
    (hdisc : ∀ U ⊆ X, ∀ W ⊆ Xᶜ,
      |edges G U W - #U * #W * avgDeg G Xᶜ / #X| ≤ ε * √((#U : ℝ) * #W))
    (g : V → ℝ) (hgX : ∑ v ∈ X, g v * √(deg G v) = 0)
    (hgY : ∑ v ∈ Xᶜ, g v * √(deg G v) = 0) :
    |normAdjForm G g| ≤
      (ε * (130 + 64 * Real.logb 2 ((Δ + avgDeg G X + avgDeg G Xᶜ) / ε)) / δ +
        2 * stdDev G X * stdDev G Xᶜ / (δX * δY)) * ∑ v, g v ^ 2 := by
  set K := Δ + avgDeg G X + avgDeg G Xᶜ
  set L := Real.logb 2 (K / ε)
  set t := ⌈L⌉₊
  have hK : 0 < K := hε.trans_le hεK
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) ((one_le_div hε).2 hεK)
  have ht1 : (t : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have ht2 : K / ε ≤ (2 : ℝ) ^ t := by
    calc K / ε = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
      _ = (2 : ℝ) ^ t := Real.rpow_natCast 2 t
  have h2t : 2 * K / 2 ^ t ≤ 2 * ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at ht2
    nlinarith
  have hG2 : 0 ≤ ∑ v, g v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (theorem_23_quadForm hX hXne hYne hΔ hδ hδle hδX hδXle hδY hδYle hε.le hdisc g hgX hgY
    t).trans (mul_le_mul_of_nonneg_right ?_ hG2)
  gcongr
  nlinarith

/-- **Theorem 23, spectral form.** Under the hypotheses of `theorem_23`, every eigenvalue `ν` of
the normalized Laplacian `I − D^{-1/2} A D^{-1/2}` with an eigenvector `g ≠ 0` orthogonal to
`D^{1/2} 1_X` and `D^{1/2} 1_Y` satisfies `|1 − ν| ≤ λ`, in particular `ν ≥ 1 − λ`, where
`λ = ε (130 + 64 log₂(K/ε)) / δ + 2 σ_X σ_Y / (δX δY)`. When `G` is connected these are all
eigenvalues but the trivial ones `0` and `2`, so the spectral gap is at least `1 − λ`. -/
theorem theorem_23_eigenvalue {X : Finset V} (hX : IsBipartition G X) (hXne : X.Nonempty)
    (hYne : Xᶜ.Nonempty) {Δ δ δX δY ε : ℝ} (hΔ : ∀ v, deg G v ≤ Δ) (hδ : 0 < δ)
    (hδle : ∀ v, δ ≤ deg G v) (hδX : 0 < δX) (hδXle : ∀ v ∈ X, δX ≤ deg G v) (hδY : 0 < δY)
    (hδYle : ∀ v ∈ Xᶜ, δY ≤ deg G v) (hε : 0 < ε) (hεK : ε ≤ Δ + avgDeg G X + avgDeg G Xᶜ)
    (hdisc : ∀ U ⊆ X, ∀ W ⊆ Xᶜ,
      |edges G U W - #U * #W * avgDeg G Xᶜ / #X| ≤ ε * √((#U : ℝ) * #W))
    {g : V → ℝ} (hg : g ≠ 0) (hgX : ∑ v ∈ X, g v * √(deg G v) = 0)
    (hgY : ∑ v ∈ Xᶜ, g v * √(deg G v) = 0) {ν : ℝ}
    (hν : ∀ u, g u - ∑ v, adj G u v / (√(deg G u) * √(deg G v)) * g v = ν * g u) :
    |1 - ν| ≤ ε * (130 + 64 * Real.logb 2 ((Δ + avgDeg G X + avgDeg G Xᶜ) / ε)) / δ +
        2 * stdDev G X * stdDev G Xᶜ / (δX * δY) := by
  have h := theorem_23 hX hXne hYne hΔ hδ hδle hδX hδXle hδY hδYle hε hεK hdisc g hgX hgY
  have hform : normAdjForm G g = (1 - ν) * ∑ v, g v ^ 2 := by
    have : ∀ u, ∑ v, adj G u v / (√(deg G u) * √(deg G v)) * g v = (1 - ν) * g u :=
      fun u => by linarith [hν u]
    calc normAdjForm G g = ∑ u, g u * ∑ v, adj G u v / (√(deg G u) * √(deg G v)) * g v := by
          unfold normAdjForm
          refine sum_congr rfl fun u _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun v _ => ?_
          ring
      _ = (1 - ν) * ∑ v, g v ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [this u]
          ring
  have hpos : 0 < ∑ v, g v ^ 2 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hg
    have hu' : g u ≠ 0 := hu
    exact lt_of_lt_of_le (by positivity) (single_le_sum (fun v _ => sq_nonneg (g v)) (mem_univ u))
  rw [hform, abs_mul, abs_of_pos hpos] at h
  exact le_of_mul_le_mul_right h hpos

omit [DecidableEq V] in
/-- The degree of `TopComb.Spectral` is `deg`. -/
theorem spectral_deg_eq (v : V) : TopComb.Spectral.deg G v = deg G v := by
  rw [deg_eq_sum]
  unfold TopComb.Spectral.deg adj
  refine sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj v u <;> simp [h]

omit [DecidableEq V] in
/-- The energy `∑_{uv ∈ E} (f u − f v)²` is `∑ deg · f² − ⟨A f, f⟩`. -/
theorem energy_eq (f : V → ℝ) :
    TopComb.Spectral.energy G f =
      ∑ v, deg G v * f v ^ 2 - ∑ u, ∑ v, adj G u v * f u * f v := by
  have h0 : TopComb.Spectral.energy G f = (∑ u, ∑ v, adj G u v * (f u - f v) ^ 2) / 2 := by
    unfold TopComb.Spectral.energy adj
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v <;> simp [h]
  have h1 : ∑ u, ∑ v, adj G u v * f u ^ 2 = ∑ u, deg G u * f u ^ 2 :=
    sum_congr rfl fun u _ => by rw [deg_eq_sum, sum_mul]
  have h2 : ∑ u, ∑ v, adj G u v * f v ^ 2 = ∑ v, deg G v * f v ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [deg_eq_sum, sum_mul]
    exact sum_congr rfl fun u _ => by rw [adj_comm]
  have h3 : ∑ u, ∑ v, adj G u v * (f u - f v) ^ 2 =
      ∑ u, ∑ v, adj G u v * f u ^ 2 + ∑ u, ∑ v, adj G u v * f v ^ 2 -
        2 * ∑ u, ∑ v, adj G u v * f u * f v := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [h0, h3, h1, h2]
  ring

omit [Fintype V] in
/-- In a bipartite graph adjacent vertices lie on opposite sides. -/
theorem adj_mul_sign {X : Finset V} (hX : IsBipartition G X) (u v : V) :
    adj G u v * (if v ∈ X then (1 : ℝ) else -1) =
      -(adj G u v * (if u ∈ X then (1 : ℝ) else -1)) := by
  by_cases huv : G.Adj u v
  · have h := hX u v huv
    by_cases hu : u ∈ X
    · have hv : v ∉ X := h.1 hu
      simp [hu, hv]
    · have hv : v ∈ X := by tauto
      simp [hu, hv]
  · simp [adj, huv]

/-- **Theorem 23, spectral gap.** Under the hypotheses of `theorem_23`, `G` has spectral gap at
least `1 − λ`, `λ = ε (130 + 64 log₂(K/ε)) / δ + 2 σ_X σ_Y / (δX δY)`: the direction of the
eigenvalue `2` of the normalized Laplacian (the function `1_X − 1_Y`) only increases the energy. -/
theorem theorem_23_hasGap {X : Finset V} (hX : IsBipartition G X) (hXne : X.Nonempty)
    (hYne : Xᶜ.Nonempty) {Δ δ δX δY ε : ℝ} (hΔ : ∀ v, deg G v ≤ Δ) (hδ : 0 < δ)
    (hδle : ∀ v, δ ≤ deg G v) (hδX : 0 < δX) (hδXle : ∀ v ∈ X, δX ≤ deg G v) (hδY : 0 < δY)
    (hδYle : ∀ v ∈ Xᶜ, δY ≤ deg G v) (hε : 0 < ε) (hεK : ε ≤ Δ + avgDeg G X + avgDeg G Xᶜ)
    (hdisc : ∀ U ⊆ X, ∀ W ⊆ Xᶜ,
      |edges G U W - #U * #W * avgDeg G Xᶜ / #X| ≤ ε * √((#U : ℝ) * #W)) :
    TopComb.Spectral.HasGap G
      (1 - (ε * (130 + 64 * Real.logb 2 ((Δ + avgDeg G X + avgDeg G Xᶜ) / ε)) / δ +
        2 * stdDev G X * stdDev G Xᶜ / (δX * δY))) := by
  obtain ⟨lam, hlam⟩ : ∃ l, l = ε * (130 + 64 * Real.logb 2 ((Δ + avgDeg G X + avgDeg G Xᶜ) / ε))
      / δ + 2 * stdDev G X * stdDev G Xᶜ / (δX * δY) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by
    have hL : 0 ≤ Real.logb 2 ((Δ + avgDeg G X + avgDeg G Xᶜ) / ε) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hε).2 hεK)
    have hσX : 0 ≤ stdDev G X := Real.sqrt_nonneg _
    have hσY : 0 ≤ stdDev G Xᶜ := Real.sqrt_nonneg _
    rw [hlam]
    exact add_nonneg (div_nonneg (mul_nonneg hε.le (by linarith)) hδ.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσX) hσY) (mul_pos hδX hδY).le)
  rw [← hlam]
  intro f hf
  simp only [TopComb.Spectral.degNormSq, spectral_deg_eq] at hf ⊢
  rw [energy_eq]
  have hpos : ∀ v, 0 < deg G v := fun v => hδ.trans_le (hδle v)
  have hsqpos : ∀ v, 0 < √(deg G v) := fun v => Real.sqrt_pos.2 (hpos v)
  obtain ⟨hmX, hmY⟩ := sum_deg_eq_edges hX
  obtain ⟨m, hm_def⟩ : ∃ m, m = edges G X Xᶜ := ⟨_, rfl⟩
  rw [← hm_def] at hmX hmY
  have hm : 0 < m := by
    rw [← hmX]
    obtain ⟨x, hx⟩ := hXne
    exact lt_of_lt_of_le (hpos x) (single_le_sum (fun v _ => (hpos v).le) hx)
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, s = fun v => if v ∈ X then (1 : ℝ) else -1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (∑ v ∈ X, deg G v * f v) / m := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : V → ℝ, f' = fun v => f v - a * s v := ⟨_, rfl⟩
  have hff : ∀ v, f v = f' v + a * s v := fun v => by rw [hf']; ring
  have hs2 : ∀ v, s v * s v = 1 := fun v => by rw [hs]; dsimp only; split_ifs <;> norm_num
  have hsgn : ∀ u v, adj G u v * s v = -(adj G u v * s u) := fun u v => by
    rw [hs]; exact adj_mul_sign hX u v
  -- `f'` is orthogonal to `deg · 1_X` and `deg · 1_Y`
  have hXf' : ∑ v ∈ X, deg G v * f' v = 0 := by
    have e : ∑ v ∈ X, deg G v * f' v = ∑ v ∈ X, deg G v * f v - a * ∑ v ∈ X, deg G v := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [hf', hs]
      simp only [hv, ↓reduceIte]
      ring
    rw [e, hmX, ha, div_mul_cancel₀ _ hm.ne', sub_self]
  have hYf' : ∑ v ∈ Xᶜ, deg G v * f' v = 0 := by
    have hsum := sum_add_sum_compl X (fun v => deg G v * f v)
    have e : ∑ v ∈ Xᶜ, deg G v * f' v = ∑ v ∈ Xᶜ, deg G v * f v + a * ∑ v ∈ Xᶜ, deg G v := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      rw [hf', hs]
      simp only [mem_compl.1 hv, ↓reduceIte]
      ring
    rw [e, hmY, ha, div_mul_cancel₀ _ hm.ne']
    linarith
  have hortho : ∑ u, deg G u * (f' u * s u) = 0 := by
    rw [← sum_add_sum_compl X]
    have e1 : ∑ u ∈ X, deg G u * (f' u * s u) = ∑ u ∈ X, deg G u * f' u :=
      sum_congr rfl fun u hu => by rw [hs]; simp only [hu, ↓reduceIte]; ring
    have e2 : ∑ u ∈ Xᶜ, deg G u * (f' u * s u) = -∑ u ∈ Xᶜ, deg G u * f' u := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun u hu => by rw [hs]; simp only [mem_compl.1 hu, ↓reduceIte]; ring
    rw [e1, e2, hXf', hYf']
    ring
  have htot : ∑ u, deg G u = 2 * m := by
    rw [← sum_add_sum_compl X, hmX, hmY]
    ring
  -- Theorem 23 for `g = D^{1/2} f'`
  have h23 := theorem_23 hX hXne hYne hΔ hδ hδle hδX hδXle hδY hδYle hε hεK hdisc
    (fun v => √(deg G v) * f' v)
    (by
      refine Eq.trans (sum_congr rfl fun v _ => ?_) hXf'
      rw [mul_assoc, mul_comm (f' v), ← mul_assoc, Real.mul_self_sqrt (hpos v).le])
    (by
      refine Eq.trans (sum_congr rfl fun v _ => ?_) hYf'
      rw [mul_assoc, mul_comm (f' v), ← mul_assoc, Real.mul_self_sqrt (hpos v).le])
  rw [← hlam] at h23
  have hform : normAdjForm G (fun v => √(deg G v) * f' v) =
      ∑ u, ∑ v, adj G u v * f' u * f' v := by
    unfold normAdjForm
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [mul_div_cancel_left₀ _ (hsqpos u).ne', mul_div_cancel_left₀ _ (hsqpos v).ne']
    ring
  have hnorm : ∑ v, (√(deg G v) * f' v) ^ 2 = ∑ v, deg G v * f' v ^ 2 :=
    sum_congr rfl fun v _ => by rw [mul_pow, Real.sq_sqrt (hpos v).le]
  rw [hform, hnorm] at h23
  have hF' := (le_abs_self _).trans h23
  -- the decomposition `f = f' + a (1_X − 1_Y)`
  have hA : ∑ u, ∑ v, adj G u v * (f' u * s u) = 0 :=
    Eq.trans (sum_congr rfl fun u _ => by rw [deg_eq_sum, sum_mul]) hortho
  have hB : ∑ u, ∑ v, adj G u v * (f' v * s v) = 0 := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun v _ => ?_) hortho
    rw [deg_eq_sum, sum_mul]
    exact sum_congr rfl fun u _ => by rw [adj_comm]
  have hC : ∑ u, ∑ v, adj G u v = 2 * m :=
    Eq.trans (sum_congr rfl fun u _ => (deg_eq_sum u).symm) htot
  have hF : ∑ u, ∑ v, adj G u v * f u * f v =
      ∑ u, ∑ v, adj G u v * f' u * f' v - a * ∑ u, ∑ v, adj G u v * (f' u * s u)
        - a * ∑ u, ∑ v, adj G u v * (f' v * s v) - a ^ 2 * ∑ u, ∑ v, adj G u v := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hff u, hff v]
    linear_combination (a * f' u + a * f' v + a ^ 2 * s u) * hsgn u v -
      a ^ 2 * adj G u v * hs2 u
  have hN : ∑ v, deg G v * f v ^ 2 =
      ∑ v, deg G v * f' v ^ 2 + 2 * a * ∑ v, deg G v * (f' v * s v) + a ^ 2 * ∑ v, deg G v := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [hff v]
    linear_combination a ^ 2 * deg G v * hs2 v
  rw [hF, hN, hA, hB, hC, hortho, htot]
  have h1 : 0 ≤ m * a ^ 2 := mul_nonneg hm.le (sq_nonneg a)
  have h2 : 0 ≤ lam * (m * a ^ 2) := mul_nonneg hlam0 h1
  nlinarith

end RandomInvolution.Expansion
