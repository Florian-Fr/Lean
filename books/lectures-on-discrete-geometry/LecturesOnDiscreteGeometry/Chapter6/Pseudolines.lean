module

public import TopComb.Pseudolines.FaceCounts
public import TopComb.Pseudolines.Homeomorphisms
public import TopComb.Pseudolines.LineArrangements
public import TopComb.Pseudolines.WiringExchanges

/-!
# Chapter 6: Arrangements of pseudolines

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, pp. 132–135.

A pseudoline is the graph of a continuous function `ℝ → ℝ`. An arrangement of `n` pseudolines is a
family `f : Fin n → ℝ → ℝ` with `IsPseudolineArrangement f`: the functions are continuous, and for
`i < j` there is an `x` such that `f i < f j` on the left of `x`, `f i x = f j x`, and `f j < f i`
on the right of `x`. So the numbering is that from bottom to top on the left. The number `x` is
`crossing f i j`. The arrangement is simple, `IsSimple f`, if no three pseudolines have a common
point.

`AffinelyIsomorphic f g` says that every pseudoline meets the others in the same order. The order on
the pseudoline `i` is `crossingOrder f i`. The isomorphism classes are represented by the families
of these orders: `simpleClasses n` consists of the classes of simple arrangements of `n`
pseudolines, `isomorphismClasses n` of those of all arrangements, and `stretchableClasses n` of
those of arrangements of `n` lines. `IsStretchable f` means that `f` is affinely isomorphic to an
arrangement of lines, and `line a b i` is the line `y = a i x + b i`.
-/

public section

open Set Filter TopComb.Pseudolines

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **Arrangements of pseudolines** (p. 132). Let `f 1, …, f n` be continuous functions, so that
their graphs meet every vertical line in one point. Suppose that the graphs of any two of them have
exactly one common point and cross there: the difference of the functions has neither a local
minimum nor a local maximum at this point. Then there is exactly one numbering with which they form
an arrangement in the sense of `IsPseudolineArrangement`, that from bottom to top on the left. -/
theorem page_132_pseudolines {f : Fin n → ℝ → ℝ} (hc : ∀ i, Continuous (f i))
    (h : ∀ i j, i ≠ j → ∃ x, (∀ y, f i y = f j y ↔ y = x) ∧
      ¬IsLocalMin (fun y => f i y - f j y) x ∧ ¬IsLocalMax (fun y => f i y - f j y) x) :
    ∃! σ : Equiv.Perm (Fin n), IsPseudolineArrangement (f ∘ σ) :=
  existsUnique_perm_isPseudolineArrangement hc h

/-- **The numbers of vertices, edges and cells** (p. 132). An arrangement of `n` pseudolines has at
most `C(n, 2)` vertices, `n ^ 2` edges and `C(n, 2) + n + 1` cells. A simple arrangement has exactly
these numbers. For every `n` there are `n` lines that form a simple arrangement, so the maximal
numbers are the same for lines and for pseudolines. -/
theorem page_132_numbers :
    (∀ f : Fin n → ℝ → ℝ, IsPseudolineArrangement f →
      (vertices f).ncard ≤ n.choose 2 ∧ (edges f).ncard ≤ n ^ 2 ∧
        (cells f).ncard ≤ n.choose 2 + n + 1 ∧
      (IsSimple f → (vertices f).ncard = n.choose 2 ∧ (edges f).ncard = n ^ 2 ∧
        (cells f).ncard = n.choose 2 + n + 1)) ∧
      ∃ a b : Fin n → ℝ, IsPseudolineArrangement (line a b) ∧ IsSimple (line a b) := by
  refine ⟨fun f hf => ⟨ncard_vertices_le hf, ?_, ncard_cells_le hf, fun hs =>
    ⟨hs.ncard_vertices hf, ?_, hs.ncard_cells hf⟩⟩, exists_isSimple_line n⟩
  · simpa using ncard_edges_le hf
  · simpa using hs.ncard_edges hf

/-- **Wiring diagrams** (p. 133). Every arrangement of `n` pseudolines is affinely isomorphic to an
arrangement `g` of polygonal lines of the following form, with some `ε > 0`. Outside the
`ε`-neighbourhoods of the abscissas of its crossings a pseudoline is horizontal, and its height is
the number of the pseudolines below it. Crossings at different points of the plane have different
abscissas, with disjoint neighbourhoods. -/
theorem page_133_wiring_diagram {f : Fin n → ℝ → ℝ} (hf : IsPseudolineArrangement f) :
    ∃ (g : Fin n → ℝ → ℝ) (ε : ℝ), 0 < ε ∧ IsPseudolineArrangement g ∧ AffinelyIsomorphic f g ∧
      (∀ i, ∃ T : Finset ℝ, ∀ u v, (∀ t ∈ T, t ∉ Ioo u v) →
        ∃ a b, ∀ x ∈ Icc u v, g i x = a * x + b) ∧
      (∀ i x, (∀ j, j ≠ i → ε ≤ |x - crossing g i j|) → g i x = {j | g j x < g i x}.ncard) ∧
      (∀ i j k l, i ≠ j → k ≠ l → crossing g i j = crossing g k l →
        g i (crossing g i j) = g k (crossing g k l)) ∧
      ∀ i j k l, i ≠ j → k ≠ l → crossing g i j ≠ crossing g k l →
        2 * ε ≤ |crossing g i j - crossing g k l| :=
  exists_wiringDiagram hf

/-- **Wiring diagrams of simple arrangements** (p. 133). A simple arrangement of `n` pseudolines is
affinely isomorphic to an arrangement `g` of polygonal lines in which the `C(n, 2)` crossings have
different abscissas, and at each crossing two neighbouring pseudolines are exchanged: near the
crossing of `i < j` there are two abscissas `x < y` such that `i` and `j` have the heights `m` and
`m + 1` at `x`, and `m + 1` and `m` at `y`, and any other two pseudolines have the same order at `x`
and at `y`. -/
theorem page_133_exchanges {f : Fin n → ℝ → ℝ} (hf : IsPseudolineArrangement f)
    (hs : IsSimple f) :
    ∃ g : Fin n → ℝ → ℝ, IsPseudolineArrangement g ∧ AffinelyIsomorphic f g ∧
      (∀ i, IsPiecewiseAffine (g i)) ∧
      (∀ i j k l, i < j → k < l → crossing g i j = crossing g k l → i = k ∧ j = l) ∧
      ∀ i j, i < j → ∃ x y, x < crossing g i j ∧ crossing g i j < y ∧
        (∃ m : ℕ, g i x = m ∧ g j x = m + 1 ∧ g i y = m + 1 ∧ g j y = m) ∧
        ∀ k l, k < l → (k, l) ≠ (i, j) → (g k x < g l x ↔ g k y < g l y) := by
  obtain ⟨g, ε, hε, hg, hfg, hp, h1, h2, h3⟩ := exists_wiringDiagram hf
  have hgs := hfg.isSimple hf hg hs
  refine ⟨g, hg, hfg, hp, fun i j k l hij hkl h => ?_, fun i j hij =>
    ⟨crossing g i j - ε, crossing g i j + ε, by linarith, by linarith,
      exchange_of_isSimple hg hgs hε h1 h2 h3 hij⟩⟩
  -- the point is on `i`, `j`, `k` and `l`
  have h4 := h2 i j k l hij.ne hkl.ne h
  have h5 : g l (crossing g i j) = g i (crossing g i j) := by
    rw [h4, h]
    exact (hg.apply_crossing hkl).symm
  have key : ∀ m, m ≠ i → g m (crossing g i j) = g i (crossing g i j) → m = j := fun m hm h6 =>
    by_contra fun hmj => hgs.crossing_ne hg hm.symm hij.ne hmj
      ((hg.eq_iff hm.symm).1 h6.symm).symm
  rcases eq_or_ne k i with rfl | hk
  · exact ⟨rfl, (key l hkl.ne' h5).symm⟩
  · have h6 := key k hk (by rw [h4, h])
    rcases eq_or_ne l i with rfl | hl
    · exact absurd (h6 ▸ hkl) hij.not_gt
    · exact absurd (h6.trans (key l hl h5).symm) hkl.ne

/-- **Affine isomorphism** (p. 133). Two arrangements are affinely isomorphic if on each pseudoline
`i` the crossings with the other ones are in the same order from left to right, coinciding crossings
included. In a simple arrangement all crossings on a pseudoline are different. For `i < j < k` the
crossing of `i` and `k` is strictly between those of `i, j` and of `j, k`, or the three crossings
coincide. It suffices to compare the crossings of `i, j` and of `i, k` for all `i < j < k`. -/
theorem page_133_isomorphism {f g : Fin n → ℝ → ℝ} (hf : IsPseudolineArrangement f)
    (hg : IsPseudolineArrangement g) :
    (AffinelyIsomorphic f g ↔ ∀ i j k, j ≠ i → k ≠ i →
      (crossing f i j ≤ crossing f i k ↔ crossing g i j ≤ crossing g i k)) ∧
    (IsSimple f → ∀ i j k, i ≠ j → i ≠ k → j ≠ k → crossing f i j ≠ crossing f i k) ∧
    (∀ i j k, i < j → j < k →
      (crossing f i j < crossing f i k ∧ crossing f i k < crossing f j k) ∨
      (crossing f i j = crossing f i k ∧ crossing f i k = crossing f j k) ∨
      (crossing f i k < crossing f i j ∧ crossing f j k < crossing f i k)) ∧
    (AffinelyIsomorphic f g ↔ ∀ i j k, i < j → j < k →
      SignType.sign (crossing f i k - crossing f i j) =
        SignType.sign (crossing g i k - crossing g i j)) :=
  ⟨affinelyIsomorphic_iff, fun hs _ _ _ => hs.crossing_ne hf, hf.isCrossingPattern,
    affinelyIsomorphic_iff_tripleSign hf hg⟩

/-- **Isomorphic arrangements and homeomorphisms** (p. 133). Two arrangements of pseudolines are
affinely isomorphic if and only if there is a homeomorphism of the plane that maps the points above,
on and below the pseudoline `f i` to the points above, on and below the pseudoline `g i`, for every
`i`. -/
theorem page_133_homeomorphism {f g : Fin n → ℝ → ℝ} (hf : IsPseudolineArrangement f)
    (hg : IsPseudolineArrangement g) :
    AffinelyIsomorphic f g ↔ ∃ φ : ℝ × ℝ ≃ₜ ℝ × ℝ, ∀ p i,
      SignType.sign ((φ p).2 - g i (φ p).1) = SignType.sign (p.2 - f i p.1) :=
  (affinelyIsomorphic_iff_topologicallyEquivalent hf hg).trans
    (exists_congr fun _ => forall_congr' fun _ => funext_iff)

/-- **The example with five pseudolines** (p. 133). The orders of the crossings on the pseudolines
`1, …, 5` are `(2, 3, 5, 4)`, `(1, 5, 4, 3)`, `(1, 5, 4, 2)`, `(5, 1, 3, 2)` and `(4, 1, 3, 2)`.
These orders are realized by the lines with the slopes `7, 4, 3, -4, -8` and the constants
`9, -20, -8, -1, -20`. The indices here are `0, …, 4`. -/
theorem page_133_example : ∃ a b : Fin 5 → ℝ, IsPseudolineArrangement (line a b) ∧
    (crossing (line a b) 0 1 < crossing (line a b) 0 2 ∧
      crossing (line a b) 0 2 < crossing (line a b) 0 4 ∧
      crossing (line a b) 0 4 < crossing (line a b) 0 3) ∧
    (crossing (line a b) 1 0 < crossing (line a b) 1 4 ∧
      crossing (line a b) 1 4 < crossing (line a b) 1 3 ∧
      crossing (line a b) 1 3 < crossing (line a b) 1 2) ∧
    (crossing (line a b) 2 0 < crossing (line a b) 2 4 ∧
      crossing (line a b) 2 4 < crossing (line a b) 2 3 ∧
      crossing (line a b) 2 3 < crossing (line a b) 2 1) ∧
    (crossing (line a b) 3 4 < crossing (line a b) 3 0 ∧
      crossing (line a b) 3 0 < crossing (line a b) 3 2 ∧
      crossing (line a b) 3 2 < crossing (line a b) 3 1) ∧
    (crossing (line a b) 4 3 < crossing (line a b) 4 0 ∧
      crossing (line a b) 4 0 < crossing (line a b) 4 2 ∧
      crossing (line a b) 4 2 < crossing (line a b) 4 1) := by
  let a : Fin 5 → ℝ := ![7, 4, 3, -4, -8]
  let b : Fin 5 → ℝ := ![9, -20, -8, -1, -20]
  have ha : StrictAnti a := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i <;> norm_num [a]
  have hc : ∀ i j : Fin 5, i < j →
      crossing (line a b) i j = (b j - b i) / (a i - a j) := fun i j h => crossing_line (ha h)
  refine ⟨a, b, isPseudolineArrangement_line_iff.2 ha, ?_⟩
  rw [crossing_comm _ 1 0, crossing_comm _ 2 0, crossing_comm _ 2 1, crossing_comm _ 3 0,
    crossing_comm _ 3 1, crossing_comm _ 3 2, crossing_comm _ 4 0, crossing_comm _ 4 1,
    crossing_comm _ 4 2, crossing_comm _ 4 3, hc 0 1 (by decide), hc 0 2 (by decide),
    hc 0 3 (by decide), hc 0 4 (by decide), hc 1 2 (by decide), hc 1 3 (by decide),
    hc 1 4 (by decide), hc 2 3 (by decide), hc 2 4 (by decide), hc 3 4 (by decide)]
  norm_num [a, b]

/-- **The number of simple arrangements** (pp. 134–135). For `n ≥ 5` there are at least
`2 ^ (n ^ 2 / 81)` affine isomorphism classes of simple arrangements of `n` pseudolines. If
`5 m ≤ n`, there are at least `2 ^ (m ^ 2)`. -/
theorem page_134_simple_arrangements :
    (∀ m, 5 * m ≤ n → 2 ^ m ^ 2 ≤ (simpleClasses n).ncard) ∧
      (5 ≤ n → (2 : ℝ) ^ ((n : ℝ) ^ 2 / 81) ≤ (simpleClasses n).ncard) :=
  ⟨fun _ => two_pow_le_ncard_simpleClasses, two_rpow_le_ncard_simpleClasses⟩

/-- **The number of arrangements of lines** (p. 135). There are at most `n ^ (18 n)` affine
isomorphism classes of arrangements of `n` lines, simple or not. The order of the crossings on the
lines is determined by the signs of `(b k - b i) (a i - a j) - (b j - b i) (a i - a k)` for
`i < j < k`. -/
theorem page_135_line_arrangements :
    (stretchableClasses n).ncard ≤ n ^ (18 * n) ∧
      ∀ a b a' b' : Fin n → ℝ, StrictAnti a → StrictAnti a' →
        (AffinelyIsomorphic (line a b) (line a' b') ↔ ∀ i j k, i < j → j < k →
          SignType.sign ((b k - b i) * (a i - a j) - (b j - b i) * (a i - a k)) =
            SignType.sign ((b' k - b' i) * (a' i - a' j) - (b' j - b' i) * (a' i - a' k))) := by
  refine ⟨ncard_stretchableClasses_le n, fun a b a' b' ha ha' => ?_⟩
  rw [affinelyIsomorphic_iff_tripleSign (isPseudolineArrangement_line_iff.2 ha)
    (isPseudolineArrangement_line_iff.2 ha')]
  refine forall₃_congr fun i j k => forall₂_congr fun hij hjk => ?_
  rw [tripleSign_line (ha hij) (ha (hij.trans hjk)), tripleSign_line (ha' hij)
    (ha' (hij.trans hjk))]
  simp only [triplePolynomial, map_sub, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]

/-- **Most arrangements are not stretchable** (p. 135). The proportion of the stretchable classes
among the affine isomorphism classes of simple arrangements of `n` pseudolines tends to `0` for
`n → ∞`, and so does the proportion among all classes. For all large `n` there are simple
arrangements of `n` pseudolines that are not stretchable. -/
theorem page_135_nonstretchable :
    Tendsto (fun n => ((simpleClasses n ∩ stretchableClasses n).ncard : ℝ) /
      (simpleClasses n).ncard) atTop (nhds 0) ∧
    Tendsto (fun n => ((stretchableClasses n).ncard : ℝ) / (isomorphismClasses n).ncard) atTop
      (nhds 0) ∧
    ∀ᶠ n : ℕ in atTop, ∃ f : Fin n → ℝ → ℝ,
      IsPseudolineArrangement f ∧ IsSimple f ∧ ¬IsStretchable f :=
  ⟨tendsto_stretchable_simple, tendsto_stretchable, exists_isSimple_not_isStretchable⟩

end LecturesOnDiscreteGeometry
