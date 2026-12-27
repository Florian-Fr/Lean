module

public import TopComb.Convex.DivisiblePoints
public import TopComb.Convex.FiniteCenterpoints
public import TopComb.Convex.HalfspaceDepth
public import TopComb.Convex.OddBisection

/-!
# Chapter 1: Centerpoints and center transversals of finite sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.4, pp. 14–15.

Closed halfspaces are the sets `{y | ⟨a, y⟩ ≥ b}` with `a ≠ 0`. A point `x` is an `α`-centerpoint of
the finite set `X` (`TopComb.IsAlphaCenterpoint`) if every closed halfspace that contains `x`
contains at least `α |X|` points of `X`; a centerpoint is a `1/(d + 1)`-centerpoint. Inequalities
with the factor `1/(d + 1)` are written without division.
-/

public section

open Finset MeasureTheory Module
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Definition 1.4.1** (p. 14), centerpoints, with the equivalent form from the proof of 1.4.2. A
point `x` is a centerpoint of the finite set `X ⊆ ℝ^d` if every closed halfspace that contains `x`
contains at least `|X|/(d + 1)` points of `X`; equivalently, if `x` belongs to every open halfspace
that contains more than `d |X|/(d + 1)` points of `X`. -/
theorem definition_1_4_1 (X : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (TopComb.IsAlphaCenterpoint (1 / (d + 1)) X x ↔ ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 →
      ∀ b : ℝ, b ≤ ⟪a, x⟫ → #X ≤ (d + 1) * #{y ∈ X | b ≤ ⟪a, y⟫}) ∧
    (TopComb.IsAlphaCenterpoint (1 / (d + 1)) X x ↔ ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 →
      ∀ b : ℝ, d * #X < (d + 1) * #{y ∈ X | b < ⟪a, y⟫} → b < ⟪a, x⟫) := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  constructor
  · refine forall₄_congr fun a _ b _ => ?_
    rw [one_div, inv_mul_le_iff₀ hd]
    exact_mod_cast Iff.rfl
  · rw [TopComb.isAlphaCenterpoint_iff_forall_open]
    refine forall₃_congr fun a _ b => imp_congr_left ?_
    have h : (1 - 1 / (d + 1 : ℝ)) * #X = d * #X / (d + 1) := by
      field_simp
      ring
    rw [h, div_lt_iff₀' hd]
    exact_mod_cast Iff.rfl

/-- **The part `1/(d + 1)` is best possible** (p. 14). For `d ≥ 1` and `α > 1/(d + 1)` a set of
`d + 1` affinely independent points in `ℝ^d` has no `α`-centerpoint. -/
theorem page_14_sharp (hd : 1 ≤ d) {α : ℝ} (hα : 1 / (d + 1 : ℝ) < α)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hcard : #X = d + 1)
    (hX : AffineIndependent ℝ ((↑) : X → EuclideanSpace ℝ (Fin d))) :
    ¬ ∃ x, TopComb.IsAlphaCenterpoint α X x := by
  rintro ⟨x, hx⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact TopComb.not_isAlphaCenterpoint_of_affineIndependent hX (by simpa using hcard)
    (by simpa using hα) x hx

/-- **Theorem 1.4.2** (p. 14), the centerpoint theorem. Every finite set in `ℝ^d` has a
centerpoint. -/
theorem theorem_1_4_2 (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ x, TopComb.IsAlphaCenterpoint (1 / (d + 1)) X x := by
  obtain ⟨x, hx, -⟩ := TopComb.exists_isAlphaCenterpoint X
  exact ⟨x, by simpa using hx⟩

/-- **The centerpoint theorem for measures** (p. 15). For every Borel probability measure `μ` on
`ℝ^d` there is a point `x` such that every closed halfspace that contains `x` has measure at least
`1/(d + 1)`. -/
theorem page_15_centerpoint_measures (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    ∃ x, ∀ a : EuclideanSpace ℝ (Fin d), a ≠ 0 → ∀ b : ℝ, b ≤ ⟪a, x⟫ →
      1 / (d + 1 : ℝ) ≤ μ.real {y | b ≤ ⟪a, y⟫} := by
  obtain ⟨x, hx⟩ := TopComb.depthRegion_nonempty μ
  exact ⟨x, fun a _ b hb => by simpa using hx (innerSL ℝ a) b (by simpa using hb)⟩

/-- **Sets of odd size** (p. 15). Let `A_1, …, A_d ⊆ ℝ^d` be disjoint sets of odd size whose union
is in general position. Every hyperplane that bisects all of them contains exactly one point of each
`A_i` and is the affine hull of these `d` points. Hence there are only finitely many such
hyperplanes. A hyperplane bisects `A` if each of its open sides contains at most `⌊|A|/2⌋` points of
`A`. -/
theorem page_15_odd_sizes (A : Fin d → Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) (hodd : ∀ i, Odd #(A i))
    (hgp : TopComb.Transversal.InGeneralPosition (univ.biUnion A)) :
    (∀ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 →
      (∀ i, #{x ∈ A i | c < ⟪u, x⟫} ≤ #(A i) / 2 ∧ #{x ∈ A i | ⟪u, x⟫ < c} ≤ #(A i) / 2) →
        (∀ i, ∃! x, x ∈ A i ∧ ⟪u, x⟫ = c) ∧
          {x | ⟪u, x⟫ = c} = (affineSpan ℝ {x | (∃ i, x ∈ A i) ∧ ⟪u, x⟫ = c} :
            Set (EuclideanSpace ℝ (Fin d)))) ∧
      {H : Set (EuclideanSpace ℝ (Fin d)) | ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧
        H = {x | ⟪u, x⟫ = c} ∧ ∀ i, #{x ∈ A i | c < ⟪u, x⟫} ≤ #(A i) / 2 ∧
          #{x ∈ A i | ⟪u, x⟫ < c} ≤ #(A i) / 2}.Finite := by
  have hiff : ∀ a b : ℕ, a ≤ b / 2 ↔ 2 * a ≤ b := by omega
  simp only [hiff]
  refine ⟨fun u c hu hb => ⟨TopComb.Transversal.existsUnique_mem_of_bisecting hdisj hodd hgp hu hb,
    ?_⟩, TopComb.Transversal.finite_bisecting_hyperplanes hdisj hodd hgp⟩
  rw [TopComb.Transversal.hyperplane_eq_affineSpan_of_bisecting hdisj hodd hgp hu hb]
  congr 2
  ext x
  simp

/-- **Theorem 1.4.4** (p. 15), the center transversal theorem. Let `1 ≤ k ≤ d`, and let
`A_1, …, A_k` be finite sets in `ℝ^d`. There is a `(k-1)`-flat `f` such that for every hyperplane
`⟨a, x⟩ = b` that contains `f` both closed halfspaces contain at least `|A_i|/(d - k + 2)` points of
`A_i`, for all `i`. -/
theorem theorem_1_4_4 {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (f : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ finrank ℝ f.direction = k - 1 ∧
        ∀ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 → (∀ x ∈ f, ⟪a, x⟫ = b) →
          ∀ i, (#(A i) : ℝ) / (d - k + 2) ≤ #{y ∈ A i | b ≤ ⟪a, y⟫} ∧
            (#(A i) : ℝ) / (d - k + 2) ≤ #{y ∈ A i | ⟪a, y⟫ ≤ b} := by
  obtain ⟨f, h1, h2, h3⟩ := TopComb.exists_affineSubspace_forall_card_le
    (E := EuclideanSpace ℝ (Fin d)) (r := k - 1) (m := d - k + 1)
    (by rw [finrank_euclideanSpace_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (ι := fun i => A i) fun i => ((↑) : A i → EuclideanSpace ℝ (Fin d))
  have hpos : (0 : ℝ) < d - k + 2 := by
    have : (k : ℝ) ≤ d := by exact_mod_cast hkd
    linarith
  have key : ∀ (i : Fin k) (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ f, c ≤ φ x) →
      (#(A i) : ℝ) / (d - k + 2) ≤ #{y ∈ A i | c ≤ φ y} := by
    intro i φ c hc
    have h4 := h3 i φ c hc
    have h5 : #{y : A i | c ≤ φ y} = #{y ∈ A i | c ≤ φ y} := by
      rw [← card_map (Function.Embedding.subtype (· ∈ A i))]
      congr 1
      ext y
      simp [and_comm]
    rw [Fintype.card_coe, h5] at h4
    rw [div_le_iff₀' hpos]
    have h6 : (#(A i) : ℝ) ≤ ((d - k + 1 : ℕ) + 1 : ℝ) * #{y ∈ A i | c ≤ φ y} := by
      exact_mod_cast h4
    refine h6.trans_eq ?_
    push_cast [Nat.cast_sub hkd]
    ring
  refine ⟨f, h1, h2, fun a b _ hab i => ⟨?_, ?_⟩⟩
  · exact key i (innerₗ _ a) b fun x hx => (hab x hx).ge
  · have h4 := key i (-innerₗ _ a) (-b) fun x hx => (neg_le_neg (hab x hx).le)
    simpa only [LinearMap.neg_apply, innerₗ_apply_apply, neg_le_neg_iff] using h4

end LecturesOnDiscreteGeometry
