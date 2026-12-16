module

public import TopBounds.Attr
public import TopComb.ColoredTverberg.Main
public import TopComb.Combinatorics.Chessboard.SigmaBridge
public import TopComb.Combinatorics.Chessboard.Shelling
public import TopComb.Combinatorics.Chessboard.Connectivity
public import TopComb.Index.GroupRelations

@[expose] public section

/-!
# Chessboard complexes

The configuration space of the colored Tverberg problem of Blagojević, Matschke and Ziegler: color
the `N + 1 = (r - 1)(d + 1) + 1` vertices of `Δ_N` with `d + 1` classes of size `r - 1` and one
singleton (`TopComb.bmzCol r d`), and let `TopComb.bmzCx r d` be the rainbow subcomplex of `Δ_N`
(faces with at most one vertex of each color). Its `r`-fold deleted join is the join
`(Δ_{r,r-1})^{*(d+1)} * [r]` of chessboard complexes `Δ_{r,r-1}`, the configuration space of
Blagojević, Matschke and Ziegler; the statement below uses the `r`-fold deleted product
`TopComb.PiK (TopComb.bmzCx r d) _` (`r`-tuples of points of rainbow faces with pairwise disjoint
supports) and the test map to `W_r^{⊕d}`.

* `chessboard.sym.bmz`: for `r` prime and `d ≥ 1` there is no `𝔖_r`-map from this deleted
  product to the sphere `S(W_r^{⊕d})`; hence the optimal colored Tverberg theorem.
* `chessboard.conn`: the chessboard complex `Δ_{N+1,r}` of non-attacking rook placements on an
  `(N + 1) × r` board (`TopComb.sigmaCx r N 0`, the faces of `[r]^{*(N+1)}` that use every column at
  most once) satisfies `conn Δ_{N+1,r} ≥ min {N + 1, r, ⌊(N + r + 2)/3⌋} - 2` (Björner, Lovász,
  Vrećica, Živaljević); it is shellable of dimension `r - 1` for `2r - 1 ≤ N + 1`, hence
  `(r - 2)`-connected.
* `multiple-chessboard.conn`: the multiple chessboard complex with `n` rows of capacities `kᵢ` and
  `m` columns (`TopComb.multiChessCx m k`) is shellable of dimension `∑ kᵢ - 1` for
  `m ≥ ∑ kᵢ + n - 1`, hence `(∑ kᵢ - 2)`-connected (Theorem 3.1 of arXiv:1702.05466).
-/

namespace TopBounds.Chessboard

open TopComb Finset

/-- **No `𝔖_r`-map from the rainbow deleted product** (Blagojević–Matschke–Ziegler): for `r` prime
and `d ≥ 1` there is no `𝔖_r`-map from the `r`-fold deleted product of the rainbow complex of
`Δ_{(r-1)(d+1)}` to `S(W_r^{⊕d})`. The obstruction is a nonvanishing equivariant cohomology class
(Theorem 2.2 of P. V. M. Blagojević, B. Matschke, G. M. Ziegler, *Optimal bounds for the colored
Tverberg problem*, arXiv:0910.4987). -/
@[topbounds "chessboard.sym.bmz"]
theorem not_exists_srMap {r d : ℕ} (hr : r.Prime) (hd : 1 ≤ d) :
    ¬ ∃ g : (Fin r → Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin r → Fin d → ℝ,
      IsSrMap tupAct tupAct (PiK (bmzCx r d) (fun _ => (r - 1) * (d + 1))) (SW r d) g :=
  not_exists_srMap_bmz hr hd

/-- **The optimal colored Tverberg theorem** (Blagojević–Matschke–Ziegler): let `r` be prime,
`(r - 1)(d + 1) ≤ N`, and color the vertices of `Δ_N` with classes of size at most `r - 1`. Every
continuous map `Δ_N → ℝ^d` (continuity is needed on the rainbow faces only) maps `r` pairwise
disjoint rainbow faces to sets with a common point. Theorem 2.1 of arXiv:0910.4987. -/
@[topbounds "chessboard.sym.bmz"]
theorem optimal_colored_tverberg {r d N : ℕ} (hr : r.Prime)
    (hN : (r - 1) * (d + 1) ≤ N) {ι : Type*} [DecidableEq ι]
    (col : Fin (N + 1) → ι) (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ :=
  TopComb.optimal_colored_tverberg hr hN col hcol f hf

/-! ### Connectivity -/

/-- **Chessboard complexes are shellable**: for `2r - 1 ≤ N + 1` the chessboard complex
`Δ_{N+1,r}` is shellable of dimension `r - 1` (G. M. Ziegler, *Shellability of chessboard
complexes*, Israel J. Math. 87, 1994; here through the shelling of multiple chessboard complexes of
arXiv:1702.05466). -/
@[topbounds "chessboard.conn"]
theorem isShellable {r N : ℕ} (h : 2 * r - 1 ≤ N + 1) :
    (sigmaCx r N fun _ => 0).IsShellable (r - 1) := by
  have := isShellable_sigmaCx (r := r) (N := N) (fun _ => 0) (fun _ _ => Nat.zero_le _)
    (by simp; omega)
  simpa using this

/-- **Chessboard complexes are highly connected**: for `r ≥ 2` and `2r - 1 ≤ N + 1` the chessboard
complex `Δ_{N+1,r}` is `(r - 2)`-connected. A. Björner, L. Lovász, S. T. Vrećica, R. T. Živaljević,
*Chessboard complexes and matching complexes*, J. London Math. Soc. 49 (1994), prove
`conn Δ_{m,n} ≥ min {m, n, ⌊(m+n+1)/3⌋} - 2` for all `m, n`. -/
@[topbounds "chessboard.conn"]
theorem connGE {r N : ℕ} (hr : 2 ≤ r) (h : 2 * r - 1 ≤ N + 1) :
    ConnGE (sigmaCx r N fun _ => 0).Realization ((r : ℤ) - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hs := isShellable (r := s + 2) (N := N) h
  rw [show s + 2 - 1 = s + 1 by omega] at hs
  exact (connGE_of_isShellable _ hs).mono (by push_cast; omega)

/-- **Connectivity of chessboard complexes**: the chessboard complex `Δ_{N+1,r}` with `N + 1` rows
and `r` columns is `(μ - 2)`-connected for `μ = min {N + 1, r, ⌊(N + 1 + r + 1)/3⌋}`. A. Björner,
L. Lovász, S. T. Vrećica, R. T. Živaljević, *Chessboard complexes and matching complexes*, J. London
Math. Soc. (2) 49 (1994); Theorem 1.1 of J. Shareshian, M. L. Wachs, arXiv:math/0409054, who prove
that the bound is sharp (Theorem 3.1 there). The proof covers the board by the closed stars of the
squares of one row and applies the gluing lemma for finite covers
(`TopComb.isConnBelow_poly_biSup`) by induction. -/
@[topbounds "chessboard.conn"]
theorem connGE_general (r N : ℕ) :
    ConnGE (sigmaCx r N fun _ => 0).Realization
      (((min (N + 1) (min r ((N + 1 + r + 1) / 3)) : ℕ) : ℤ) - 2) :=
  connGE_sigmaCx_zero r N

/-- **Connectivity of chessboard complexes**, for the numerical connectivity:
`conn Δ_{N+1,r} ≥ min {N + 1, r, ⌊(N + 1 + r + 1)/3⌋} - 2`. -/
@[topbounds "chessboard.conn"]
theorem le_conn_general (r N : ℕ) :
    ((((min (N + 1) (min r ((N + 1 + r + 1) / 3)) : ℕ) : ℤ) - 2 : ℤ) : WithTop ℤ) ≤
      conn (sigmaCx r N fun _ => 0).Realization :=
  le_conn_iff.mpr (connGE_general r N)

/-- **Multiple chessboard complexes are shellable**: for `∑ kᵢ + n - 1 ≤ m` the multiple chessboard
complex with `n` rows of capacities `kᵢ` and `m` columns is shellable of dimension `∑ kᵢ - 1`.
Theorem 3.1 of F. Frick, *On affine Tverberg-type results without continuous generalization*,
arXiv:1702.05466, quoted there from D. Jojić, S. T. Vrećica, R. T. Živaljević. -/
@[topbounds "multiple-chessboard.conn"]
theorem isShellable_multi {m n : ℕ} (k : Fin n → ℕ) (h : (∑ i, k i) + n - 1 ≤ m) :
    (multiChessCx m k).IsShellable ((∑ i, k i) - 1) :=
  isShellable_multiChessCx k h

/-- **Multiple chessboard complexes are highly connected**: for `∑ kᵢ ≥ 2` and
`∑ kᵢ + n - 1 ≤ m`, the multiple chessboard complex is `(∑ kᵢ - 2)`-connected. Theorem 3.1 of
arXiv:1702.05466. -/
@[topbounds "multiple-chessboard.conn"]
theorem connGE_multi {m n : ℕ} (k : Fin n → ℕ) (hk : 2 ≤ ∑ i, k i)
    (h : (∑ i, k i) + n - 1 ≤ m) :
    ConnGE (multiChessCx m k).Realization (((∑ i, k i : ℕ) : ℤ) - 2) := by
  obtain ⟨s, hs⟩ : ∃ s, ∑ i, k i = s + 2 := ⟨(∑ i, k i) - 2, by omega⟩
  have hsh := isShellable_multi k h
  rw [hs, show s + 2 - 1 = s + 1 by omega] at hsh
  have : Nonempty {v : Fin m × Fin n // 0 < k v.2} := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < k i := by
      by_contra! h0
      simp [Nat.le_zero.mp (h0 _)] at hs
    exact ⟨⟨(⟨0, by omega⟩, i), hi⟩⟩
  exact (connGE_of_isShellable _ hsh).mono (by rw [hs]; push_cast; omega)

end TopBounds.Chessboard
