module

public import TopComb.Examples.BallComplexes
public import TopComb.LowerEnvelopes.SurfacePatches

/-!
# Chapter 7: Algebraic surface patches and minimization diagrams

J. Matoušek, *Lectures on Discrete Geometry*, Section 7.7, pp. 190–192.
-/

public section

open MvPolynomial TauCeti TopComb TopComb.LowerEnvelopes

namespace LecturesOnDiscreteGeometry

/-- **Description complexity** (p. 190). The description complexity of a set `A` in `ℝ^d` is at most
`b` if `d ≤ b` and `A` consists of the points `x` at which a Boolean formula `Φ` is true for the
truth values of `p_i(x) ≥ 0`, where `p_1, …, p_r` are `r ≤ b` polynomials of degree at most `b`. A
set has a finite description complexity if and only if it is semialgebraic. -/
theorem page_190_description_complexity {d : ℕ} (A : Set (Fin d → ℝ)) :
    (∀ b, HasDescriptionComplexityLE A b ↔ d ≤ b ∧ ∃ r ≤ b,
      ∃ (p : Fin r → MvPolynomial (Fin d) ℝ) (Φ : (Fin r → Prop) → Prop),
        (∀ i, (p i).totalDegree ≤ b) ∧ A = {x | Φ fun i => 0 ≤ eval x (p i)}) ∧
    ((∃ b, HasDescriptionComplexityLE A b) ↔ IsSemialgebraic A) :=
  ⟨fun _ => Iff.rfl, isSemialgebraic_iff_exists_hasDescriptionComplexityLE.symm⟩

/-- **Algebraic surface patches** (p. 190). An algebraic surface patch in `ℝ^d` is the intersection
of the set of zeros of a polynomial `q ≠ 0` with a closed semialgebraic set. Such sets are closed
and semialgebraic. -/
theorem page_190_patches {d : ℕ} (A : Set (Fin d → ℝ)) :
    (IsAlgebraicSurfacePatch A ↔ ∃ (q : MvPolynomial (Fin d) ℝ) (B : Set (Fin d → ℝ)),
      q ≠ 0 ∧ IsClosed B ∧ IsSemialgebraic B ∧ A = {x | eval x q = 0} ∩ B) ∧
    (IsAlgebraicSurfacePatch A → IsClosed A ∧ IsSemialgebraic A) :=
  ⟨Iff.rfl, fun h => ⟨h.isClosed, h.isSemialgebraic⟩⟩

/-- **Graphs of polynomials** (p. 190) in `d` variables are algebraic surface patches in
`ℝ^(d+1)`. -/
theorem page_190_graphs {d : ℕ} (p : MvPolynomial (Fin d) ℝ) : IsAlgebraicSurfacePatch
    {w : Fin (d + 1) → ℝ | w (Fin.last d) = eval (fun i => w i.castSucc) p} :=
  isAlgebraicSurfacePatch_graph p

/-- **The minimization diagram** (p. 191). For algebraic surface patches `γ_1, …, γ_n` in `ℝ^(d+1)`
the region `M_i` in `ℝ^d` consists of the points `x` for which the lowest point of the union of the
patches on the vertical line above `x` exists and belongs to `γ_i`. The regions `M_i` are
semialgebraic. -/
theorem page_191_minimization_diagram {d n : ℕ} (γ : Fin n → Set (Fin (d + 1) → ℝ))
    (hγ : ∀ i, IsAlgebraicSurfacePatch (γ i)) (i : Fin n) :
    IsSemialgebraic {x : Fin d → ℝ | ∃ t : ℝ, (Fin.snoc x t : Fin (d + 1) → ℝ) ∈ γ i ∧
      ∀ j u, (Fin.snoc x u : Fin (d + 1) → ℝ) ∈ γ j → t ≤ u} :=
  isSemialgebraic_minimizationRegion (fun i => (hγ i).isSemialgebraic) i

/-- **Voronoi diagrams as minimization diagrams** (p. 192). Let `s_1, …, s_n` be sets in a metric
space, and let `f_i(x)` be the distance of `x` from `s_i`. The region of the graph of `f_i` in the
minimization diagram of the graphs is the region of `s_i` in the Voronoi diagram, that is, the set
of the points `x` whose distance from `s_i` is at most the distance from `s_j` for all `j`. If the
sets are single points, then these are the usual regions of the Voronoi diagram of a set of
points. For `n ≥ 1` the regions cover the space. -/
theorem page_192_voronoi {X : Type*} [MetricSpace X] {n : ℕ} (s : Fin n → Set X) :
    (∀ i, minimizationRegion (fun i => {p : X × ℝ | p.2 = Metric.infDist p.1 (s i)}) i =
      {x | ∀ j, Metric.infDist x (s i) ≤ Metric.infDist x (s j)}) ∧
    (∀ c : Fin n → X, (∀ i, s i = {c i}) → ∀ i,
      minimizationRegion (fun i => {p : X × ℝ | p.2 = Metric.infDist p.1 (s i)}) i =
        voronoiRegion c i) ∧
    (1 ≤ n → ⋃ i, minimizationRegion
      (fun i => {p : X × ℝ | p.2 = Metric.infDist p.1 (s i)}) i = Set.univ) := by
  refine ⟨minimizationRegion_infDist s, fun c hc i => ?_, fun hn => ?_⟩
  · rw [minimizationRegion_infDist]
    ext x
    simp [hc, voronoiRegion]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact iUnion_minimizationRegion_graph fun i x => Metric.infDist x (s i)

end LecturesOnDiscreteGeometry
