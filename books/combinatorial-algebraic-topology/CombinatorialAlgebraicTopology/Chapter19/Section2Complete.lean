module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TopComb.Hom.Complete
public import TopComb.Polytope.SimplexDifference

/-!
# Chapter 19, Section 2: complexes of complete multipartite subgraphs of complete graphs

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 19.2.1, pp. 329–333.

The complete graph `K_n` is `SimpleGraph.completeGraph (Fin n)`. The poset of the cells of
`Bip(G)` is `bipCells G.Adj`, and `HomSp r s` is the space of the complex `Hom(r, s)`. A wedge of
`k` spheres of dimension `d` is `TopCat.sphereBouquet k d`; for `k = 0` it is a point. The number
`f(m, n)` of the spheres is `homCompleteCount m n`, defined by its recurrence; `theorem_19_10` and
`theorem_19_10_count` show that this is the number of spheres.
-/

@[expose] public section

open TopComb hiding X
open TopComb.HomComplex TopComb.Polytope PaperLib PowerSeries Finset
open scoped ContinuousMap Pointwise Nat

namespace CombinatorialAlgebraicTopology

/-! ### Proposition 19.8 -/

/-- **Proposition 19.8** (p. 329), for the posets of faces. Let `Δⁿ` be the standard simplex with
the vertices `e_0, …, e_n`. The poset of the cells of `Bip(K_{n+1})` is isomorphic to the poset of
the nonempty proper faces of the Minkowski sum `Δⁿ + (-Δⁿ)`: the cell `(A, B)` corresponds to the
face `conv {e_a | a ∈ A} + conv {-e_b | b ∈ B}`. The flip `(A, B) ↦ (B, A)` corresponds to the
central symmetry `F ↦ -F`. -/
theorem proposition_19_8 (n : ℕ) :
    ∃ e : bipCells (SimpleGraph.completeGraph (Fin (n + 1))).Adj ≃o
        polytopeProperFaces (simplexDifference (Fin (n + 1))),
      (∀ p, (e p).1 = convexHull ℝ ((fun a => Pi.single a (1 : ℝ)) '' (p.1.1.1 : Set _)) +
        convexHull ℝ ((fun b => -Pi.single b (1 : ℝ)) '' (p.1.2.1 : Set _))) ∧
      ∀ p, (e (bipFlip _ p)).1 = -(e p).1 :=
  ⟨bipCompleteIso (Fin (n + 1)), fun _ => simplexDifferenceFace_eq_convexHull _ _,
    bipCompleteIso_flip⟩

/-- **Proposition 19.8** (p. 329), for the spaces. The map `(x, y) ↦ x - y` is a homeomorphism of
`Hom(K₂, K_{n+1})` onto the relative boundary of the Minkowski sum `Δⁿ + (-Δⁿ)`. It maps the closed
cell `(A, B)` onto the face `conv {e_a | a ∈ A} + conv {-e_b | b ∈ B}`, and it carries the action
of the flip of `K₂` to the central symmetry. -/
theorem proposition_19_8_homeomorph (n : ℕ) :
    ∃ Φ : HomSp (SimpleGraph.completeGraph (Fin 2)).Adj
        (SimpleGraph.completeGraph (Fin (n + 1))).Adj ≃ₜ
        intrinsicFrontier ℝ (simplexDifference (Fin (n + 1))),
      (∀ x, (Φ x : Fin (n + 1) → ℝ) = x.pt 0 - x.pt 1) ∧
      (∀ η : HomCell (SimpleGraph.completeGraph (Fin 2)).Adj
          (SimpleGraph.completeGraph (Fin (n + 1))).Adj,
        (fun x => (Φ x : Fin (n + 1) → ℝ)) '' HomSp.closedCell η.1 =
          convexHull ℝ ((fun a => Pi.single a (1 : ℝ)) '' ((η.1 0).1 : Set _)) +
            convexHull ℝ ((fun b => -Pi.single b (1 : ℝ)) '' ((η.1 1).1 : Set _))) ∧
      ∀ x, (Φ (HomSp.comap HomCell.edgeFlip x) : Fin (n + 1) → ℝ) = -Φ x :=
  ⟨homEdgeHomeomorph (Fin (n + 1)), fun _ => rfl,
    fun η => (image_homEdgeHomeomorph_closedCell η).trans
      (simplexDifferenceFace_eq_convexHull _ _), homEdgeHomeomorph_flip⟩

/-- **Proposition 19.8**, the numbers of vertices and facets: `Bip(K_{n+1})` has `(n + 1) n` minimal
cells and `2 ^ (n + 1) - 2` maximal cells. -/
theorem proposition_19_8_card (n : ℕ) :
    Nat.card {p : bipCells (SimpleGraph.completeGraph (Fin (n + 1))).Adj // IsMin p} =
        (n + 1) * n ∧
      Nat.card {p : bipCells (SimpleGraph.completeGraph (Fin (n + 1))).Adj // IsMax p} =
        2 ^ (n + 1) - 2 := by
  have h₁ := card_isMin_bipCells (ι := Fin (n + 1))
  have h₂ := card_isMax_bipCells (ι := Fin (n + 1))
  rw [Fintype.card_fin] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Proposition 19.8**, the direction of the isomorphism: for `n = 3` the poset of the cells of
`Bip(K₄)`, with `12` minimal and `14` maximal elements, is not isomorphic to its dual. -/
theorem proposition_19_8_not_selfDual :
    IsEmpty (bipCells (SimpleGraph.completeGraph (Fin 4)).Adj ≃o
      (bipCells (SimpleGraph.completeGraph (Fin 4)).Adj)ᵒᵈ) :=
  isEmpty_bipCells_orderIso_dual (ι := Fin 4) (Fintype.card_fin 4)

/-! ### Definition 19.9 -/

/-- **Definition 19.9** (p. 331). The **deleted product** of simplicial complexes `X_1, …, X_t` with
the same set `W` of vertices: the cells `τ_1 × ⋯ × τ_t` of the product, with a nonempty simplex
`τ_i` of `X_i` for every `i`, such that `τ_i ∩ τ_j = ∅` for `i ≠ j`. -/
abbrev definition_19_9 {t : ℕ} {W : Type*} (X : Fin t → PreAbstractSimplicialComplex W) :
    ProductComplex (Fin t) W := deletedProductCells X

/-- The cells of the deleted product. -/
theorem definition_19_9_mem {t : ℕ} {W : Type*} {X : Fin t → PreAbstractSimplicialComplex W}
    {τ : Fin t → NonemptyFinset W} : τ ∈ definition_19_9 X ↔
      (∀ i, (τ i).1 ∈ X i) ∧ ∀ i j, i ≠ j → Disjoint (τ i).1 (τ j).1 := Iff.rfl

/-- The statement after **Definition 19.9** (p. 331): `Hom(K_m, K_n)` is the deleted product of `m`
copies of the simplex with `n` vertices. -/
theorem definition_19_9_complete (m n : ℕ) :
    definition_19_9 (fun _ : Fin m => (⊤ : PreAbstractSimplicialComplex (Fin n))) =
      homCells (SimpleGraph.completeGraph (Fin m)).Adj (SimpleGraph.completeGraph (Fin n)).Adj :=
  deletedProductCells_top

/-! ### Theorem 19.10 -/

/-- **Theorem 19.10** (p. 331). For `n ≥ m` the complex `Hom(K_m, K_n)` is homotopy equivalent to
a wedge of `f(m, n)` spheres of dimension `n - m`. The case `m = 0`, where the complex is a point,
is included. -/
theorem theorem_19_10 {m n : ℕ} (h : m ≤ n) :
    Nonempty (HomSp (SimpleGraph.completeGraph (Fin m)).Adj
      (SimpleGraph.completeGraph (Fin n)).Adj ≃ₕ
        TopCat.sphereBouquet (homCompleteCount m n) (n - m)) := by
  have h' := HomSp.nonempty_homotopyEquiv_sphereBouquet_complete (V := Fin m) (W := Fin n)
    (by simpa using h)
  rwa [Fintype.card_fin, Fintype.card_fin] at h'

/-- **The number of spheres in Theorem 19.10** is determined by the homotopy type: if
`Hom(K_m, K_n)` is homotopy equivalent to a wedge of `k` spheres of dimension `n - m`, then
`k = f(m, n)`. -/
theorem theorem_19_10_count {m n k : ℕ} (h : m ≤ n)
    (e : HomSp (SimpleGraph.completeGraph (Fin m)).Adj (SimpleGraph.completeGraph (Fin n)).Adj ≃ₕ
      TopCat.sphereBouquet k (n - m)) : k = homCompleteCount m n := by
  have h' := HomSp.eq_homCompleteCount (V := Fin m) (W := Fin n) (k := k) (by simpa using h)
    (by rw [Fintype.card_fin, Fintype.card_fin]; exact e)
  rwa [Fintype.card_fin, Fintype.card_fin] at h'

/-- The base `m = 1` in the proof of **Theorem 19.10** (p. 331): `Hom(K_1, K_n)` is contractible
for `n ≥ 1`. -/
theorem theorem_19_10_one {n : ℕ} (hn : 1 ≤ n) :
    ContractibleSpace (HomSp (SimpleGraph.completeGraph (Fin 1)).Adj
      (SimpleGraph.completeGraph (Fin n)).Adj) := by
  have h (a b : Fin 1) : ¬ (SimpleGraph.completeGraph (Fin 1)).Adj a b :=
    fun h => h (Subsingleton.elim a b)
  obtain ⟨x⟩ : Nonempty (HomSp (SimpleGraph.completeGraph (Fin 1)).Adj
      (SimpleGraph.completeGraph (Fin n)).Adj) :=
    HomSp.nonempty_iff.2 ⟨⟨fun _ => ⟨0, hn⟩, fun {a b} h' => (h a b h').elim⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2
    ⟨x, HomSp.homotopic_of_joined _ _ fun _ a b h' => (h a b h').elim⟩

/-- The base `n = m` in the proof of **Theorem 19.10** (p. 332): `Hom(K_n, K_n)` consists of `n!`
cells, and all of them are vertices. -/
theorem theorem_19_10_self (n : ℕ) :
    Nat.card (HomCell (SimpleGraph.completeGraph (Fin n)).Adj
      (SimpleGraph.completeGraph (Fin n)).Adj) = n ! ∧
      ∀ η : HomCell (SimpleGraph.completeGraph (Fin n)).Adj
        (SimpleGraph.completeGraph (Fin n)).Adj, ProductComplex.dim η.1 = 0 := by
  refine ⟨?_, HomCell.dim_eq_zero_of_card_eq rfl⟩
  have h := HomCell.card_of_card_eq (V := Fin n) (W := Fin n) rfl
  rwa [Fintype.card_fin] at h

/-! ### Proposition 19.11 -/

/-- Display **(19.7)** in the proof of Proposition 19.11 (p. 333): the Euler characteristics
`χ(m, n)` of the complexes `Hom(K_m, K_n)` satisfy
`χ(m, n) = m χ(m - 1, n - 1) - (m - 1) χ(m, n - 1)` for `m, n ≥ 1`. -/
theorem display_19_7 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    TauCeti.eulerChar (HomSp (SimpleGraph.completeGraph (Fin m)).Adj
        (SimpleGraph.completeGraph (Fin n)).Adj) =
      m * TauCeti.eulerChar (HomSp (SimpleGraph.completeGraph (Fin (m - 1))).Adj
          (SimpleGraph.completeGraph (Fin (n - 1))).Adj) -
        (m - 1) * TauCeti.eulerChar (HomSp (SimpleGraph.completeGraph (Fin m)).Adj
          (SimpleGraph.completeGraph (Fin (n - 1))).Adj) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h (a b : ℕ) := HomSp.eulerChar_complete (V := Fin a) (W := Fin b)
  simp only [Fintype.card_fin] at h
  refine (h _ _).trans ((homCompleteEuler_succ_succ m n).trans ?_)
  refine congrArg₂ _ (congrArg₂ _ (by push_cast; rfl) (h m n).symm)
    (congrArg₂ _ (by push_cast; ring) (h (m + 1) n).symm)

/-- The relation between `χ(m, n)` and `f(m, n)` in the proof of **Proposition 19.11** (p. 333):
`χ(m, n) = 1 + (-1) ^ (n - m) f(m, n)` for `m ≤ n`. -/
theorem proposition_19_11_eulerChar {m n : ℕ} (h : m ≤ n) :
    TauCeti.eulerChar (HomSp (SimpleGraph.completeGraph (Fin m)).Adj
        (SimpleGraph.completeGraph (Fin n)).Adj) =
      1 + (-1) ^ (n - m) * homCompleteCount m n := by
  have h' := HomSp.eulerChar_complete (V := Fin m) (W := Fin n)
  rw [Fintype.card_fin, Fintype.card_fin, homCompleteEuler_eq h] at h'
  exact h'

/-- **Proposition 19.11** (p. 332), display (19.3): for `n > m ≥ 2`,
`f(m, n) = m f(m - 1, n - 1) + (m - 1) f(m, n - 1)`. -/
theorem display_19_3 {m n : ℕ} (hm : 2 ≤ m) (h : m < n) : homCompleteCount m n =
    m * homCompleteCount (m - 1) (n - 1) + (m - 1) * homCompleteCount m (n - 1) :=
  homCompleteCount_rec (by omega) h

/-- **Proposition 19.11** (p. 333), the boundary values: `f(n, n) = n! - 1`, `f(1, n) = 0` for
`n ≥ 1`, and `f(m, n) = 0` for `m > n`. -/
theorem proposition_19_11_boundary :
    (∀ n, homCompleteCount n n = (n)! - 1) ∧ (∀ n, 1 ≤ n → homCompleteCount 1 n = 0) ∧
      ∀ m n, n < m → homCompleteCount m n = 0 :=
  ⟨homCompleteCount_self, fun n _ => homCompleteCount_one_left n,
    fun _ _ => homCompleteCount_of_lt⟩

/-- The generating function `SF_k(x) = ∑ S(n, k) xⁿ` of the Stirling numbers of the second kind
(p. 332), with rational coefficients. -/
noncomputable def stirlingGenerating (k : ℕ) : ℚ⟦X⟧ := mk fun n => (Nat.stirlingSecond n k : ℚ)

/-- The generating function `F_m(x) = ∑ f(m, n) xⁿ` of the numbers of spheres (p. 332), with
rational coefficients. -/
noncomputable def sphereGenerating (m : ℕ) : ℚ⟦X⟧ := mk fun n => (homCompleteCount m n : ℚ)

/-- The rational generating function `SF_k` is the image of the one with integral coefficients. -/
theorem map_stirlingSeries (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (stirlingSeries k) = stirlingGenerating k := by
  ext n
  simp [stirlingGenerating]

/-- The rational generating function `F_m` is the image of the one with integral coefficients. -/
theorem map_homCompleteSeries (m : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (homCompleteSeries m) = sphereGenerating m := by
  ext n
  simp [sphereGenerating]

/-- The formula for the generating function of the Stirling numbers (p. 332):
`SF_k(x) = x^k / ((1 - x)(1 - 2x) ⋯ (1 - kx))`. -/
theorem stirlingGenerating_eq (k : ℕ) :
    stirlingGenerating k = X ^ k * (∏ i ∈ range k, (1 - (i + 1 : ℚ⟦X⟧) * X))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq]
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (stirlingSeries_mul_prod k)
    simpa [map_stirlingSeries, map_prod] using h
  · simp [map_prod]

/-- The functions `F_1(x) = 0` and `F_2(x) = x² / (1 - x)` (p. 332). -/
theorem sphereGenerating_one_two :
    sphereGenerating 1 = 0 ∧ sphereGenerating 2 = X ^ 2 * (1 - X)⁻¹ := by
  constructor
  · rw [← map_homCompleteSeries, homCompleteSeries_one, map_zero]
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) homCompleteSeries_two
    simpa [map_homCompleteSeries] using h

/-- **Proposition 19.11** (p. 333), display (19.4):
`F_m(x) = (m! · x · SF_{m-1}(x) - x^m) / (1 + x)` for `m ≥ 1`. -/
theorem display_19_4 {m : ℕ} (hm : 1 ≤ m) : sphereGenerating m =
    ((m ! : ℚ⟦X⟧) * X * stirlingGenerating (m - 1) - X ^ m) * (1 + X)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (homCompleteSeries_eq hm)
  simpa [map_homCompleteSeries, map_stirlingSeries] using h

/-- **Proposition 19.11** (p. 333), display (19.5): for `n ≥ m ≥ 1`,
`f(m, n) = (-1)^(m+n+1) + m! (-1)^n ∑_{k=m}^{n} (-1)^k S(k - 1, m - 1)`. -/
theorem display_19_5 {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    (homCompleteCount m n : ℤ) = (-1) ^ (m + n + 1) +
      m ! * (-1) ^ n * ∑ k ∈ Icc m n, (-1) ^ k * (Nat.stirlingSecond (k - 1) (m - 1) : ℤ) :=
  homCompleteCount_eq_sum_stirling hm h

/-- **Proposition 19.11** (p. 333), display (19.6): for `n ≥ m ≥ 1`,
`f(m, n) = ∑_{k=1}^{m-1} (-1)^(m+k+1) (m choose k + 1) k^n`. -/
theorem display_19_6 {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    (homCompleteCount m n : ℤ) =
      ∑ k ∈ Icc 1 (m - 1), (-1) ^ (m + k + 1) * (m.choose (k + 1) : ℤ) * k ^ n :=
  homCompleteCount_eq_sum_choose hm h

end CombinatorialAlgebraicTopology
