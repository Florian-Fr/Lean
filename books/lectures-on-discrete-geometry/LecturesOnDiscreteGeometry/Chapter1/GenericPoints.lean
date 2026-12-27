module

public import TopComb.Convex.GenericConfigurations

/-!
# Chapter 1: General position by perturbation

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.1, p. 4.

A family of points of `ℝ^d` is in general position (`EuclideanSpace.InGeneralPosition`) if any at
most `d + 1` of the points are affinely independent. For families of at least `d + 1` points this
means that no `d + 1` points lie in a hyperplane.
-/

public section

open Finset MeasureTheory MvPolynomial

namespace LecturesOnDiscreteGeometry

/-- **Conditions by polynomials** (p. 4). For finitely or countably many nonzero polynomials
`p_1, p_2, …` in `m` real variables almost all `t ∈ ℝ^m` satisfy `p_i(t) ≠ 0` for all `i`; in
particular, such `t` exist arbitrarily close to every point. -/
theorem page_4_generic {m : ℕ} {κ : Type*} [Countable κ] (p : κ → MvPolynomial (Fin m) ℝ)
    (hp : ∀ i, p i ≠ 0) :
    (∀ᵐ t : Fin m → ℝ, ∀ i, eval t (p i) ≠ 0) ∧ Dense {t : Fin m → ℝ | ∀ i, eval t (p i) ≠ 0} :=
  ⟨TopComb.ae_forall_eval_ne_zero hp, TopComb.dense_forall_eval_ne_zero hp⟩

/-- **Almost all configurations are in general position** (p. 4). For almost all sequences of `n`
points in `ℝ^d` any at most `d + 1` of the points are affinely independent, so that no `d + 1` of
them lie in a hyperplane, and for every `j ≤ d` the `j`-th coordinates of the points are distinct.
-/
theorem page_4_almost_all (d n : ℕ) :
    ∀ᵐ p : Fin n → EuclideanSpace ℝ (Fin d), EuclideanSpace.InGeneralPosition p ∧
      ∀ j, Function.Injective fun i => p i j :=
  (TopComb.ae_inGeneralPosition _ d).and (ae_all_iff.2 fun j => TopComb.ae_injective_coord _ j)

/-- **Perturbation into general position** (p. 4). For every sequence `X` of `n` points in `ℝ^d` and
every `ε > 0` there is a sequence `X'` in general position, in which all points have distinct `j`-th
coordinates for every `j`, such that corresponding points of `X` and `X'` have distance less than
`ε`. -/
theorem page_4_perturbation {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ X' : Fin n → EuclideanSpace ℝ (Fin d), EuclideanSpace.InGeneralPosition X' ∧
      (∀ j, Function.Injective fun i => X' i j) ∧ ∀ i, dist (X' i) (X i) < ε := by
  obtain ⟨X', h, hd⟩ := TopComb.exists_dist_lt_of_ae (page_4_almost_all d n) X hε
  exact ⟨X', h.1, h.2, hd⟩

/-- **General position by determinants** (p. 4). At least `d + 1` points of `ℝ^d` are in general
position if and only if for any `d + 1` of them, `a_1, …, a_{d+1}`, the matrix with the columns
`a_i - a_{d+1}` has a nonzero determinant. -/
theorem page_4_determinants {d n : ℕ} (hn : d + 1 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.InGeneralPosition p ↔ ∀ e : Fin (d + 1) ↪ Fin n,
      (Matrix.of fun i j => p (e (Fin.castSucc j)) i - p (e (Fin.last d)) i).det ≠ 0 := by
  have hdet : ∀ e : Fin (d + 1) ↪ Fin n, AffineIndependent ℝ (p ∘ e) ↔
      (Matrix.of fun i j => p (e (Fin.castSucc j)) i - p (e (Fin.last d)) i).det ≠ 0 := by
    intro e
    let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
    rw [← TopComb.affineIndependent_iff_det_ne_zero (fun k => WithLp.ofLp (p (e k)))]
    exact (L.toAffineEquiv.affineIndependent_iff (p := p ∘ e)).symm
  rw [TopComb.inGeneralPosition_iff_of_card (by simpa using hn)]
  constructor
  · intro h e
    rw [← hdet]
    have h1 := h (univ.map e) (by simp)
    let f : Fin (d + 1) ↪ (univ.map e : Finset (Fin n)) :=
      ⟨fun k => ⟨e k, mem_map_of_mem e (mem_univ k)⟩, fun k l hkl => by
        have h' := congrArg Subtype.val hkl
        exact e.injective h'⟩
    exact h1.comp_embedding f
  · intro h s hs
    let e := (s.orderEmbOfFin hs).toEmbedding
    have h1 := (hdet e).2 (h e)
    let g := s.orderIsoOfFin hs
    have h2 := h1.comp_embedding g.symm.toEquiv.toEmbedding
    have h3 : (p ∘ e) ∘ g.symm.toEquiv.toEmbedding = fun i : s => p i := by
      funext i
      have : (g (g.symm i) : Fin n) = i := congrArg Subtype.val (g.apply_symm_apply i)
      exact congrArg p this
    rwa [h3] at h2

end LecturesOnDiscreteGeometry
