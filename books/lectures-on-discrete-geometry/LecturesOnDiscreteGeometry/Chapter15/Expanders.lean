module

public import TopComb.Expanders.RegularGraphs

/-!
# Chapter 15: Expanders and the second eigenvalue of the Laplace matrix

J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5, pp. 373–375. The edge expansion of a
graph is `Φ(G)`, and `μ₂(G)` is the second smallest eigenvalue of its Laplace matrix.
-/

public section

open Finset Filter Matrix TopComb.Expansion TopComb.Expanders
open scoped Topology

namespace LecturesOnDiscreteGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The edge expansion** (p. 373) of a graph with at least two vertices is the minimum of
`e(A, V ∖ A) / |A|` over the sets `A` of vertices with `1 ≤ |A| ≤ |V| / 2`. -/
theorem page_373_edge_expansion (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsLeast {t : ℝ | ∃ A : Finset V, 1 ≤ #A ∧ (#A : ℝ) ≤ Fintype.card V / 2 ∧
      t = #(G.interedges A Aᶜ) / #A} (edgeExpansion G) := by
  convert isLeast_edgeExpansion hV G using 7 with t A
  · exact Finset.one_le_card
  · rw [le_div_iff₀ two_pos, mul_comm]
    exact_mod_cast Iff.rfl
  · congr!

/-- **Families of expanders** (p. 373): the graphs `G_i` are a family of `r`-regular expanders if
all of them are `r`-regular, the numbers of vertices tend to infinity, and the edge expansions are
bounded from below by a positive constant. -/
theorem page_373_expander_family {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (r : ℕ) :
    IsExpanderFamily G r ↔ (∀ i v, ((G i).neighborSet v).ncard = r) ∧ Tendsto n atTop atTop ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ edgeExpansion (G i) := by
  simp only [IsExpanderFamily, Fintype.card_fin]

/-- **The square grid is not an expander** (p. 373): the edge expansion of the `n × n` grid is at
most `3 / n` for `n ≥ 2`, and so it tends to `0`. -/
theorem page_373_grid :
    (∀ n, 2 ≤ n → edgeExpansion ((SimpleGraph.pathGraph n).boxProd (SimpleGraph.pathGraph n)) ≤
      3 / n) ∧
      Tendsto (fun n => edgeExpansion ((SimpleGraph.pathGraph n).boxProd (SimpleGraph.pathGraph n)))
        atTop (𝓝 0) :=
  ⟨fun _ hn => edgeExpansion_grid_le hn, tendsto_edgeExpansion_grid⟩

/-- **Existence of expanders** (p. 373): for some `r ≥ 3` there is a family of `r`-regular
expanders. -/
theorem page_373_existence : ∃ (r : ℕ) (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
    3 ≤ r ∧ IsExpanderFamily G r :=
  exists_isExpanderFamily

/-- **The second eigenvalue** (pp. 374–375). Let `G` be a graph with `n ≥ 2` vertices and with the
Laplace matrix `L`. The number `μ₂(G)` is the entry with the index `n - 2` in the decreasing list
`μ_0 ≥ … ≥ μ_(n-1)` of the eigenvalues of `L` with multiplicities. It is the minimum of `xᵀ L x`
over the unit vectors `x` with `∑ x_v = 0`, and it is attained at an eigenvector. It is positive if
and only if `G` is connected. -/
theorem page_374_second_eigenvalue (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    secondEigenvalue G = (isHermitian_lapMatrix G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ∧
      IsLeast {t : ℝ | ∃ x : V → ℝ, ∑ v, x v = 0 ∧ ∑ v, x v ^ 2 = 1 ∧
        t = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)} (secondEigenvalue G) ∧
      (∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧ G.lapMatrix ℝ *ᵥ x = secondEigenvalue G • x) ∧
      (0 < secondEigenvalue G ↔ G.Connected) := by
  obtain ⟨x, hx, hsum, hL⟩ := exists_secondEigenvalue_eigenvector G hV
  refine ⟨secondEigenvalue_eq G hV, ⟨?_, ?_⟩, ⟨x, hx, hsum, hL⟩, secondEigenvalue_pos_iff hV⟩
  · have h0 : 0 < ∑ v, x v ^ 2 := by
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun v _ => sq_nonneg _) ⟨v, Finset.mem_univ v, by
        have : x v ≠ 0 := hv
        positivity⟩
    have h1 := Real.sq_sqrt h0.le
    set s := √(∑ v, x v ^ 2) with hs
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h2 : ∑ v, (s⁻¹ • x) v ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [← h1]
      field_simp
    refine ⟨s⁻¹ • x, ?_, h2, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
    · rw [Matrix.mulVec_smul, hL, smul_comm, dotProduct_smul, smul_eq_mul, dotProduct]
      simp only [← sq, h2, mul_one]
  · rintro _ ⟨y, hy, hy1, rfl⟩
    rw [dotProduct_lapMatrix_eq_energy]
    simpa only [hy1, mul_one] using lapGap_secondEigenvalue G y hy

/-- **Inequality (15.3)** (p. 375): `xᵀ L x ≥ μ₂(G) ‖x‖²` for every real vector `x` with
`∑ x_v = 0`. -/
theorem page_375_eigenvalue_inequality (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : ∑ v, x v = 0) : secondEigenvalue G * ∑ v, x v ^ 2 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [dotProduct_lapMatrix_eq_energy]
  exact lapGap_secondEigenvalue G x hx

/-- **The second eigenvalue and the edge expansion** (p. 374): `μ₂(G) ≤ 2 Φ(G)` for every graph with
at least two vertices. -/
theorem page_374_expansion_bound (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    secondEigenvalue G ≤ 2 * edgeExpansion G :=
  secondEigenvalue_le_two_mul_edgeExpansion hV G

/-- **Existence of expanders, by the second eigenvalue** (pp. 374–375): there are `r ≥ 3` and
`β > 0` such that for every large `k` there is an `r`-regular graph `G` with `n` vertices,
`10^k ≤ n < 10^(k+1)`, and with `μ₂(G) ≥ β`. -/
theorem page_374_existence : ∃ (r : ℕ) (β : ℝ) (k₀ : ℕ), 3 ≤ r ∧ 0 < β ∧ ∀ k, k₀ ≤ k →
    ∃ n, 10 ^ k ≤ n ∧ n < 10 ^ (k + 1) ∧ ∃ G : SimpleGraph (Fin n),
      (∀ v, (G.neighborSet v).ncard = r) ∧ β ≤ secondEigenvalue G :=
  exists_regular_lapGap_decade

end LecturesOnDiscreteGeometry
