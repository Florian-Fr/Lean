module

public import TopComb.Polytope.Surjective
public import TopComb.Polytopes.SimplexFaces

/-!
# Chapter 5: A simplex as an intersection of half-spaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.2, p. 84, and Exercise 5.2.1, p. 86.
-/

public section

open Module Set Convex TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A simplex by inequalities** (p. 84, Exercise 5.2.1). Let `v_0, …, v_d` be affinely independent
points in a space of dimension `d`. Their convex hull is the intersection of `d + 1` closed
half-spaces, and the `i`-th half-space can be chosen such that its bounding hyperplane contains all
points except `v_i`. For `d ≥ 1` the linear forms are different from `0`. -/
theorem page_84_simplex_half_spaces {d : ℕ} (hd : finrank ℝ E = d) {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) :
    ∃ (a : Fin (d + 1) → StrongDual ℝ E) (b : Fin (d + 1) → ℝ),
      convexHull ℝ (range v) = ⋂ i, {x | a i x ≤ b i} ∧
        (∀ i j, j ≠ i → a i (v j) = b i) ∧ (∀ i, a i (v i) < b i) ∧ (1 ≤ d → ∀ i, a i ≠ 0) := by
  have htop : affineSpan ℝ (range v) = ⊤ := by
    rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin, hd]
  let B : AffineBasis (Fin (d + 1)) ℝ E := ⟨v, hv, htop⟩
  have hB : ∀ i x, B.coord i x = (B.coord i).linear x + B.coord i 0 := fun i x =>
    congrFun (B.coord i).decomp x
  have h1 : ∀ i j, j ≠ i → -(B.coord i).linear (v j) = B.coord i 0 := fun i j hij => by
    have h2 : B.coord i (v j) = 0 := B.coord_apply_ne hij.symm
    rw [hB] at h2
    linarith
  have h2 : ∀ i, -(B.coord i).linear (v i) < B.coord i 0 := fun i => by
    have h2 : B.coord i (v i) = 1 := B.coord_apply_eq i
    rw [hB] at h2
    linarith
  refine ⟨fun i => -(B.coord i).linear.toContinuousLinearMap, fun i => B.coord i 0, ?_, h1, h2,
    fun h i h0 => ?_⟩
  · refine B.convexHull_eq_nonneg_coord.trans ?_
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun i => ?_
    rw [hB]
    change _ ↔ -(B.coord i).linear x ≤ _
    constructor <;> intro h <;> linarith
  · have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have h3 := h1 i j hj
    have h4 := h2 i
    have h5 : ∀ x, -(B.coord i).linear x = 0 := fun x => DFunLike.congr_fun h0 x
    rw [h5] at h3 h4
    exact h4.ne h3

/-- **Every simplex of dimension `d` in `ℝ^d` is the intersection of `d + 1` closed half-spaces**
(p. 84, Exercise 5.2.1). -/
theorem exercise_5_2_1 {P : Set E} (hP : IsSimplex P) (hne : P.Nonempty)
    (hd : affineDim P = finrank ℝ E) :
    ∃ (a : Fin (finrank ℝ E + 1) → StrongDual ℝ E) (b : Fin (finrank ℝ E + 1) → ℝ),
      P = ⋂ i, {x | a i x ≤ b i} := by
  obtain ⟨S, hS, rfl⟩ := isSimplex_iff_exists.1 hP
  have hS0 : S.Nonempty := by
    rw [convexHull_nonempty_iff] at hne
    exact_mod_cast hne
  have hcard : S.card = finrank ℝ E + 1 := by
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := hS0.card_pos; omega⟩
    have h1 : affineDim (convexHull ℝ (S : Set E)) = m :=
      TopComb.Polytope.finrank_vectorSpan_convexHull hS hm
    omega
  let e := (S.equivFinOfCardEq hcard).symm
  have hv : AffineIndependent ℝ fun i => (e i : E) := hS.comp_embedding e.toEmbedding
  obtain ⟨a, b, h, -⟩ := page_84_simplex_half_spaces rfl hv
  refine ⟨a, b, ?_⟩
  rw [← h]
  congr 1
  ext x
  constructor
  · exact fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (e i).2

end LecturesOnDiscreteGeometry
